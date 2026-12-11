module

public import FIFN.Proofs.Deformation.SkeletonDimension
public import FIFN.Proofs.Currents.CellLocalization
public import FIFN.Proofs.Deformation.FedererDeformation
public import FIFN.Proofs.Deformation.FixedMesh

/-! # Assembly of the real coefficients of the open faces -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical NNReal ENNReal Topology
open Set Metric MeasureTheory
namespace FIFN.Euclidean

/-- An ambient open neighbourhood of the relative interior of a face. It misses all
other closed faces of the same dimension. -/
def faceTube {d p} (h : ℝ) (Q : Cube d p) : Set (E d) :=
  ⋃ u : Margin, Function.support (cellCut u h Q)

theorem isOpen_faceTube {d p} (h : ℝ) (Q : Cube d p) : IsOpen (faceTube h Q) :=
  isOpen_iUnion fun u => (cellCut_smooth u h Q).continuous.isOpen_support

theorem chart_in_faceTube_unique {d p} {h : ℝ} (hh : 0<h) (Q Z : Cube d p)
    {t : Coordinates p} (ht : t ∈ coordBox p) (hx : chart h Z t ∈ faceTube h Q) : Z = Q := by
  obtain ⟨u,hu⟩ := mem_iUnion.mp hx
  exact cellCut_on_chart hh Z Q ht hu

theorem stratum_covered_by_faceTubes {d k} {h : ℝ} (hh : 0<h) {x : E d}
    (hx : x ∈ meshSkeleton h (k+1)) (hl : x ∉ meshSkeleton h k) :
    ∃ Q : Cube d (k+1), x ∈ faceTube h Q := by
  let s := Finset.univ.filter fun i : Fin d => ¬onMesh h (x i)
  have hs : s.card = k+1 := by
    change s.card ≤ k+1 at hx
    change ¬s.card ≤ k at hl
    omega
  let Q : Cube d (k+1) := ⟨fun i => ⌊x i/h⌋,s.orderEmbOfFin hs⟩
  have haxes : activeAxes Q = s := Finset.image_orderEmbOfFin_univ _ _
  let t (i : Fin (k+1)) := x (Q.dir i)/h - ⌊x (Q.dir i)/h⌋
  have ht (i) : 0 < t i ∧ t i < 1 := by
    have hi : Q.dir i ∈ s := s.orderEmbOfFin_mem hs i
    have hne : ¬onMesh h (x (Q.dir i)) := (Finset.mem_filter.mp hi).2
    constructor
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (Int.floor_le _) (fun he => hne ⟨_,by
        have e := (div_eq_iff hh.ne').mp he.symm
        simpa only [mul_comm] using e⟩)
    · exact Int.fract_lt_one _
  have he : chart h Q t = x := by
    ext i
    by_cases hi : i ∈ activeAxes Q
    · obtain ⟨j,rfl⟩ := axis_index Q hi
      rw [chart_on_axis]; change h*(↑⌊x (Q.dir j)/h⌋+(x (Q.dir j)/h-↑⌊x (Q.dir j)/h⌋)) = _
      rw [add_sub_cancel, mul_div_cancel₀ _ hh.ne']
    · have hg : onMesh h (x i) := by simpa [haxes,s] using hi
      obtain ⟨z,hz⟩ := hg
      rw [chart_off_axis _ _ _ _ hi]; change h*(⌊x i/h⌋:ℤ) = x i
      simp [hz,hh.ne']
  let a := insert (1/4:ℝ) (Finset.univ.image fun i => min (t i) (1-t i))
  let δ := a.min' ⟨_,Finset.mem_insert_self ..⟩
  have hp : 0 < δ := by
    have hm : δ ∈ a := Finset.min'_mem ..
    rcases Finset.mem_insert.mp hm with hm|hm
    · rw [hm]; norm_num
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
      rw [←hi]; exact lt_min (ht i).1 (sub_pos.mpr (ht i).2)
  have hb : δ ≤ 1/4 := Finset.min'_le _ _ (Finset.mem_insert_self ..)
  let u : Margin := ⟨δ,hp,by linarith⟩
  refine ⟨Q,mem_iUnion.mpr ⟨u,?_⟩⟩
  rw [←he]; apply one_ne_zero ∘ Eq.trans (cellCut_one u hh Q ?_).symm
  have hmin i : δ ≤ min (t i) (1-t i) := Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  exact ⟨fun i => (hmin i).trans (min_le_left ..),fun i => by
    change t i ≤ 1-δ; linarith [(hmin i).trans (min_le_right ..)]⟩

theorem chainCurrent_on_faceTube {d p} {h : ℝ} (hh : 0<h) (P : Chain d p ℝ) (Q : Cube d p)
    (ω : Test d p) (hω : tsupport ω.val ⊆ faceTube h Q) : chainCurrent h P ω = P Q * cubeEval h Q ω := by
  rw [chainCurrent_represents]
  unfold Finsupp.sum
  apply Finset.sum_eq_single Q
  · intro Z _ hZ
    change P Z * cubeEval h Z ω = 0
    rw [cubeEval_coords]
    suffices (∫ t in coordBox p, ω.val (chart h Z t) (cubeFrame Z)) = 0 by simp [this]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have hz : chart h Z t ∉ tsupport ω.val := fun hm => hZ (chart_in_faceTube_unique hh Q Z ht (hω hm))
    rw [image_eq_zero_of_notMem_tsupport hz]; rfl
  · intro hQ; simp [Finsupp.notMem_support_iff.mp hQ]

/-- A compact set meets the tubes of only finitely many faces at fixed mesh. -/
theorem finite_faceTubes {d p} {h : ℝ} (hh : 0<h) {K : Set (E d)} (hc : IsCompact K) :
    ∃ t : Finset (Cube d p), ∀ Q, (K ∩ faceTube h Q).Nonempty → Q ∈ t := by
  obtain ⟨r,hr⟩ := hc.isBounded.subset_ball (0:E d)
  let bases := Fintype.piFinset fun _ : Fin d => Finset.Icc ⌊-r/h-1⌋ ⌈r/h+1⌉
  let dirs := (meshDirections d p).toFinset
  let cells := (bases ×ˢ dirs).image fun b => (⟨b.1,b.2.dir⟩ : Cube d p)
  refine ⟨cells,?_⟩
  intro Q ⟨x,hx,hxt⟩
  obtain ⟨u,hux⟩ := mem_iUnion.mp hxt
  have hbase : Q.base ∈ bases := by
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨hl,hu,_⟩ := cellCut_bounds hux i
    have ha : |x i| ≤ r := (PiLp.norm_apply_le (p := 2) x i).trans (mem_ball_zero_iff.mp (hr hx)).le
    have lo := div_le_div_of_nonneg_right (abs_le.mp ha).1 hh.le
    have hi := div_le_div_of_nonneg_right (abs_le.mp ha).2 hh.le
    refine Finset.mem_Icc.mpr ⟨?_,?_⟩
    · exact (Int.floor_le_floor (show -r/h-1 ≤ (Q.base i:ℝ) by linarith [u.property.1])).trans_eq (Int.floor_intCast _)
    · exact (Int.ceil_intCast (R := ℝ) (Q.base i)).symm.le.trans (Int.ceil_mono (by linarith [u.property.2] : (Q.base i:ℝ) ≤ r/h+1))
  obtain ⟨Z,hZ,he⟩ := mem_meshDirections (card_activeAxes Q)
  apply Finset.mem_image.mpr
  exact ⟨(Q.base,Z),Finset.mem_product.mpr ⟨hbase,List.mem_toFinset.mpr hZ⟩,Cube.ext rfl (Cube.dir_eq_of_axes he)⟩

theorem chainCurrent_support_skeleton {d p} (h : ℝ) (P : Chain d p ℝ) :
    support (chainCurrent h P) ⊆ meshSkeleton h p := by
  induction P using Finsupp.induction_linear with
  | zero => simp [support_zero]
  | add A B ha hb => rw [chainCurrent_add]; exact (support_add_subset ..).trans (union_subset ha hb)
  | single Q a =>
    let K := chart h Q '' coordBox p
    have hK : IsClosed K := (isCompact_Icc.image (continuous_iff_continuousAt.mpr fun t => (chart_hasFDerivAt h Q t).continuousAt)).isClosed
    have hsub : K ⊆ meshSkeleton h p := by
      rintro _ ⟨t,_,rfl⟩
      apply le_trans (Finset.card_le_card _) (card_activeAxes Q).le
      intro i hi
      by_contra ho
      exact (Finset.mem_filter.mp hi).2 ⟨Q.base i,chart_off_axis h Q t i ho⟩
    intro x hx
    apply hsub
    by_contra ho
    apply (notMem_support_iff _ x).mpr ⟨Kᶜ,hK.isOpen_compl,ho,?_⟩ hx
    intro ω hω
    rw [chainCurrent_single]
    change a*cubeEval h Q ω = 0
    rw [cubeEval_coords]
    suffices (∫ t in coordBox p, ω.val (chart h Q t) (cubeFrame Q)) = 0 by simp [this]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    rw [image_eq_zero_of_notMem_tsupport (fun hc => (hω hc) ⟨t,ht,rfl⟩)]; rfl

/-- Local constancy on each open face gives a finite cubical representation.
The lower skeleton carries no residual normal current of degree k+1. -/
theorem represents_of_face_coefficients {d k} {h : ℝ} (hh : 0<h) (T : Functional d (k+1))
    (hn : normal T) (hs : support T ⊆ meshSkeleton h (k+1))
    (hc : ∀ Q : Cube d (k+1), ∃ c : ℝ, ∀ ω : Test d (k+1), tsupport ω.val ⊆ faceTube h Q →
      T ω = c*cubeEval h Q ω) : ∃ P : Chain d (k+1) ℝ, represents h P T := by
  choose c he using hc
  obtain ⟨s,hmem⟩ := finite_faceTubes (p := k+1) hh (support_compact hn)
  let P := Finsupp.onFinset s (fun Q => if Q ∈ s then c Q else 0) (by intro Q; contrapose!; simp_all)
  have hP := chainCurrent_normal hh.le P
  have eq : T-chainCurrent h P = 0 := by
    apply eq_zero_of_support_meshSkeleton hh (Nat.lt_succ_self k)
    · rw [sub_eq_add_neg]; exact normal_add hn (normal_neg hP)
    · intro x hx
      by_contra hl
      have hx' : x ∈ meshSkeleton h (k+1) := by
        rw [sub_eq_add_neg] at hx
        exact (union_subset hs (by rw [support_neg]; exact chainCurrent_support_skeleton h P)) (support_add_subset _ _ hx)
      obtain ⟨Q,hQ⟩ := stratum_covered_by_faceTubes hh hx' hl
      apply (notMem_support_iff _ x).mpr ⟨_,isOpen_faceTube h Q,hQ,?_⟩ hx
      intro ω hω
      change T ω - chainCurrent h P ω = 0
      rw [chainCurrent_on_faceTube hh P Q ω hω]
      by_cases hq : Q ∈ s
      · simp [P,hq,he Q ω hω]
      · have e : T ω = 0 := eval_zero_off_support T ω (disjoint_left.mpr fun y hy hyT =>
          hq (hmem Q ⟨y,hyT,hω hy⟩))
        simp [P,hq,e]
  exact ⟨P,sub_eq_zero.mp eq ▸ chainCurrent_represents h P⟩

theorem top_grid_filling_real {k} {h : ℝ} (hh : 0<h) (R : Functional (k+1) (k+1))
    (hn : normal R) (B : Chain (k+1) k ℝ) (hb : bdry R = chainCurrent h B) :
    ∃ A : Chain (k+1) (k+1) ℝ, R = chainCurrent h A := by
  cases k with
  | zero => exact line_grid_filling_real hh.le hn B hb
  | succ k =>
    have hz := congrArg bdry hb
    rw [bdry_bdry,chainCurrent_stokes] at hz
    obtain ⟨A,hA⟩ := cubical_cycle_bounds ((chainCurrent_eq_zero_iff hh _).mp hz.symm)
    exact ⟨A,topFilling_unique hn (chainCurrent_normal hh.le _) (by rw [hb,chainCurrent_stokes,hA])⟩

end FIFN.Euclidean
