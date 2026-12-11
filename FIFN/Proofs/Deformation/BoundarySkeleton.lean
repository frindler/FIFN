module
public import FIFN.Proofs.Deformation.BoundaryProjection
public import FIFN.Proofs.Deformation.MeshSkeleton

/-! # Moving the integral boundary down one further skeleton -/
@[expose] public section
noncomputable section
open scoped BigOperators NNReal ENNReal Topology Classical
open Set Filter Metric
namespace FIFN.Euclidean

private theorem segment_preserves_skeleton {d m} (Q : Cube d m) {h : ℝ} (hh : 0<h) (s : Finset (Fin m → ℤ))
    {x : E d} {v : E m} (hv : IsPatchEndpoint (latticeBoxFamily hh s) ((axisSection Q).proj x) v)
    {j : ℕ} (hx : x ∈ meshSkeleton h j) (t : ℝ) :
    x+t • ((axisSection Q).replace x v-x) ∈ meshSkeleton h j := by
  apply le_trans (Finset.card_le_card _) hx
  intro i hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hg
  apply (Finset.mem_filter.mp hi).2
  have hE := patch_preserves_lattice_coordinate Q hh s hv hg
  change onMesh h (x i+t*((axisSection Q).replace x v i-x i))
  simpa only [hE,sub_self,mul_zero,add_zero] using hg

structure BoundaryAdjustment {d k} (T : Functional d (k+1)) (h C : ℝ≥0) (K Z : Set (E d)) where
  Q : Functional d (k+1)
  integral_Q : integral Q
  mass_Q : mass Q ≤ (C:ℝ≥0∞)*h*mass (bdry T)
  mass_bdry : mass (bdry (T-Q)) ≤ C*mass (bdry T)
  support_Q : support Q ⊆ K
  support_bdry : support (bdry (T-Q)) ⊆ Z

private theorem adjust_boundary_axes {d k} (q : Cube d (k+1)) :
    ∃ C : ℝ≥0, 0<C ∧ ∀ (qs : List (Cube d (k+1))) (ε : ℝ≥0) (hε : 0<ε) (c : Finset (Fin d → ℤ))
    (T : Functional d (k+1)), normal T → integral (bdry T) →
    support T ⊆ meshSkeleton ε (k+1) ∩ meshCarrier ε hε c → support (bdry T) ⊆ wallConditions ε qs →
    Nonempty (BoundaryAdjustment T ε C (meshSkeleton ε (k+1) ∩ meshCarrier ε hε c) (wallConditions ε (q::qs))) := by
  let S := axisSection q
  obtain ⟨A,hA,h⟩ := integral_boundary_projection S (Nat.lt_succ_self k)
  let C : ℝ≥0 := (1+2*(k+1))*A
  have hAC : A ≤ C := by dsimp [C]; rw [add_mul,one_mul]; exact le_self_add
  refine ⟨C,hA.trans_le hAC,?_⟩
  intro qs ε hε c T hT hi hs hsb
  let r : ℝ≥0 := 2*(k+1)*ε
  obtain ⟨s,hcover⟩ := finite_latticeBox_cover (h := (ε:ℝ)) hε ((support_compact (normal_bdry hT)).image S.proj.continuous)
  let B (i : s) := latticeBox (ε:ℝ) hε i.val
  have hd : Pairwise (fun i j : s => Disjoint (interior (B i).carrier) (interior (B j).carrier)) :=
    fun _ _ hij => (latticeBox_disjoint hε (Subtype.val_injective.ne hij)).mono_left interior_subset
  have hr (i : s) : 4*((k+1:ℕ):ℝ)*(B i).radius ≤ r := by
    change 4*((k+1:ℕ):ℝ)*(ε/2) ≤ ↑(2*(k+1:ℝ≥0)*ε); push_cast; linarith
  obtain ⟨U,H,iU,iH,eq,mU,mH,sU,sH⟩ := h B hd r hr T hT hi _ (isClosed_wallConditions hε (q::qs)) (by
    intro x hx v hv
    rw [wallConditions_cons]
    constructor
    · have hl : ∃ l, onMesh ε (v l) := by
        rcases hv with ⟨hout,rfl⟩ | ⟨i,_,hv⟩
        · by_contra hn
          obtain ⟨z,hz,hh⟩ := hcover _ (mem_image_of_mem _ hx) hn
          exact hout ⟨z,hz⟩ hh
        · exact latticeBox_frontier_on hε i.val hv
      obtain ⟨l,hl⟩ := hl
      refine ⟨q.dir l,Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩,?_⟩
      change onMesh (ε:ℝ) ((axisSection q).replace x v (q.dir l))
      rwa [axisSection_replace_active]
    · apply mem_iInter.mpr; intro q'; apply mem_iInter.mpr; intro hq'
      obtain ⟨i,hi,hg⟩ := mem_iInter.mp (mem_iInter.mp (hsb hx) q') hq'
      refine ⟨i,hi,?_⟩
      change onMesh (ε:ℝ) ((axisSection q).replace x v i)
      rwa [patch_preserves_lattice_coordinate q hε s hv hg])
  have e : bdry (T- -H) = U := by rw [sub_neg_eq_add,bdry_add,eq]; abel
  have ht : (r:ℝ≥0∞)*A ≤ (C:ℝ≥0∞)*ε := by
    rw [←ENNReal.coe_mul,←ENNReal.coe_mul,ENNReal.coe_le_coe]
    calc
      _ = (2*(k+1)*A)*ε := by dsimp [r]; ring
      _ ≤ C*ε := by unfold C; gcongr; exact le_add_self
  refine ⟨⟨-H,integral_neg iH,?_,?_,?_,e ▸ sU⟩⟩
  · rw [mass_neg]; exact mH.trans (by rw [←mul_assoc]; exact mul_le_mul_left ht _)
  · rw [e]; exact mU.trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr hAC) _)
  · rw [support_neg]
    apply sH _ ((isClosed_meshSkeleton hε _).inter (isClosed_meshCarrier hε _))
    intro x hx v hv t ht
    obtain ⟨hx₁,hx₂⟩ := hs (support_bdry_subset T hx)
    exact ⟨segment_preserves_skeleton q hε s hv hx₁ t,patch_segment_in_carrier q hε s hv ht hx₂⟩

theorem boundary_deform_axis_list {d k} (qs : List (Cube d (k+1))) :
    ∃ C : ℝ≥0, 0<C ∧ ∀ (ε : ℝ≥0) (hε : 0<ε) (c : Finset (Fin d → ℤ)) (T : Functional d (k+1)),
    normal T → integral (bdry T) → support T ⊆ meshSkeleton ε (k+1) ∩ meshCarrier ε hε c →
    Nonempty (BoundaryAdjustment T ε C (meshSkeleton ε (k+1) ∩ meshCarrier ε hε c) (wallConditions ε qs)) := by
  induction qs with
  | nil =>
    refine ⟨1,zero_lt_one,?_⟩
    intro ε hε c T hT hi hs
    exact ⟨⟨0,integral_zero,by simp,by simp,by simp [support_zero],by simp [wallConditions]⟩⟩
  | cons q qs ih =>
    obtain ⟨A,hA,h⟩ := ih
    obtain ⟨B,hB,hq⟩ := adjust_boundary_axes q
    let C := (1+B)*A
    refine ⟨C,mul_pos (by positivity) hA,?_⟩
    intro ε hε c T hT hi hs
    obtain ⟨u⟩ := h ε hε c T hT hi hs
    have hnew : normal (T-u.Q) := by rw [sub_eq_add_neg]; exact normal_add hT (normal_neg (normal_of_integral u.integral_Q))
    have hsnew : support (T-u.Q) ⊆ meshSkeleton ε (k+1) ∩ meshCarrier ε hε c := by
      rw [sub_eq_add_neg]; exact (support_add_subset ..).trans (union_subset hs (by rw [support_neg]; exact u.support_Q))
    obtain ⟨v⟩ := hq qs ε hε c (T-u.Q) hnew (by rw [bdry_sub]; exact integral_sub hi (integral_bdry u.integral_Q))
      hsnew u.support_bdry
    have e : T-(u.Q+v.Q) = T-u.Q-v.Q := by abel
    refine ⟨⟨u.Q+v.Q,integral_add u.integral_Q v.integral_Q,?_,?_,
      (support_add_subset ..).trans (union_subset u.support_Q v.support_Q),e ▸ v.support_bdry⟩⟩
    · apply (mass_add ..).trans
      apply (add_le_add u.mass_Q (v.mass_Q.trans (mul_le_mul_right u.mass_bdry _))).trans_eq
      simp only [C,ENNReal.coe_mul,ENNReal.coe_add,ENNReal.coe_one]; ring
    · rw [e]
      apply v.mass_bdry.trans ((mul_le_mul_right u.mass_bdry _).trans _)
      rw [←mul_assoc,←ENNReal.coe_mul]
      apply mul_le_mul_left
      apply ENNReal.coe_le_coe.mpr
      dsimp [C]; rw [add_mul,one_mul]; exact le_add_self

end FIFN.Euclidean
