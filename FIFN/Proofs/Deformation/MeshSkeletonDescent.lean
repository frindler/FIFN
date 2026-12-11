module
public import FIFN.Proofs.Deformation.CubeFamilyDeformation
public import FIFN.Proofs.Deformation.MeshCarrier

/-! # Deformation onto a prescribed cubical skeleton

Each set of active axes is treated once. A radial map on the corresponding
coordinate subspace lifts by the identity in the other variables. Lattice
coordinates already present in a point are preserved. All swept segments
stay in each closed mesh cube containing that point.
-/
@[expose] public section
noncomputable section
open scoped BigOperators NNReal ENNReal Topology Classical
open Set Filter Metric
namespace FIFN.Euclidean

def wallConditions {d m} (ε : ℝ) (qs : List (Cube d m)) : Set (E d) :=
  ⋂ Q ∈ qs, meshWallsOn ε (activeAxes Q)

theorem isClosed_wallConditions {d m} {ε : ℝ} (he : 0<ε) (qs : List (Cube d m)) :
    IsClosed (wallConditions ε qs) := isClosed_iInter fun Q => isClosed_iInter fun _ => isClosed_meshWallsOn he (activeAxes Q)

theorem wallConditions_cons {d m} (ε : ℝ) (Q : Cube d m) (qs : List (Cube d m)) :
    wallConditions ε (Q::qs) = meshWallsOn ε (activeAxes Q) ∩ wallConditions ε qs := by
  ext x; simp [wallConditions,Set.mem_iInter]

/-- The estimates are kept relative to the original current during composition. -/
structure MeshDecomposition {d k} (T : Functional d (k+1)) (ε C : ℝ≥0) (K Z : Set (E d)) where
  P : Functional d (k+1)
  Q : Functional d (k+1)
  X : Functional d (k+2)
  eqn : T = P+Q+bdry X
  normal_P : normal P
  integral_bdry : integral (bdry P)
  integral_Q : integral Q
  normal_X : normal X
  mass_P : mass P ≤ C*mass T
  mass_bdry : mass (bdry P) ≤ C*mass (bdry T)
  mass_Q : mass Q ≤ (C:ℝ≥0∞)*ε*mass (bdry T)
  mass_X : mass X ≤ (C:ℝ≥0∞)*ε*mass T
  support_P : support P ⊆ Z ∩ K
  support_Q : support Q ⊆ K
  support_X : support X ⊆ K

private theorem mesh_deform_axes {d m k} (hk : k+1<m) (Q : Cube d m) :
    ∃ C : ℝ≥0, 0<C ∧ ∀ (qs : List (Cube d m)) (ε : ℝ≥0) (hε : 0<ε) (c : Finset (Fin d → ℤ))
    (T : Functional d (k+1)), normal T → integral (bdry T) →
    support T ⊆ wallConditions ε qs ∩ meshCarrier ε hε c →
    Nonempty (MeshDecomposition T ε C (meshCarrier ε hε c) (wallConditions ε (Q::qs))) := by
  let S := axisSection Q
  obtain ⟨A,hA,H⟩ := exists_section_cube_deformation S hk
  let C : ℝ≥0 := (1+2*m)*A
  have hAC : A ≤ C := by dsimp [C]; rw [add_mul,one_mul]; exact le_self_add
  refine ⟨C,hA.trans_le hAC,?_⟩
  intro qs ε hε c T hT hi hs
  let r : ℝ≥0 := 2*m*ε
  obtain ⟨s,hcover⟩ := finite_latticeBox_cover (h := (ε:ℝ)) hε ((support_compact hT).image S.proj.continuous)
  let B (i : s) := latticeBox (ε:ℝ) hε i.val
  have hd : Pairwise (fun i j : s => Disjoint (B i).carrier (interior (B j).carrier)) :=
    fun _ _ hij => latticeBox_disjoint hε (Subtype.val_injective.ne hij)
  have hr (i : s) : 4*m*(B i).radius ≤ r := by change 4*(m:ℝ)*(ε/2) ≤ ↑(2*(m:ℝ≥0)*ε); push_cast; linarith
  let K := meshCarrier ε hε c
  let Z := wallConditions ε (Q::qs) ∩ K
  have hz : IsClosed Z := (isClosed_wallConditions hε _).inter (isClosed_meshCarrier hε _)
  have hcell x (hx : x ∈ support T) v (hv : IsPatchEndpoint B (S.proj x) v) t (ht : t ∈ Icc (0:ℝ) 1) :
      x+t • (S.replace x v-x) ∈ K := patch_segment_in_carrier Q hε s hv ht (hs hx).2
  obtain ⟨P,U,X,dec,nP,iP,iU,nX,mP,mB,mU,mX,sP,_,_,hV⟩ := H B hd r hr T hT hi Z hz (by
    intro x hx v hv
    refine ⟨?_,by simpa using hcell x hx v hv 1 ⟨zero_le_one,le_rfl⟩⟩
    rw [wallConditions_cons]
    constructor
    · have hvl : ∃ l, onMesh ε (v l) := by
        rcases hv with ⟨hout,rfl⟩ | ⟨i,_,hwall⟩
        · by_contra hn
          obtain ⟨z,hz,hh⟩ := hcover (S.proj x) (mem_image_of_mem _ hx) hn
          exact hout ⟨z,hz⟩ hh
        · exact latticeBox_frontier_on hε i.val hwall
      obtain ⟨l,hl⟩ := hvl
      exact ⟨Q.dir l,Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩,by simpa only [S,axisSection_replace_active] using hl⟩
    · apply mem_iInter.mpr; intro q; apply mem_iInter.mpr; intro hq
      obtain ⟨i,hi,hi'⟩ := mem_iInter.mp (mem_iInter.mp (hs hx).1 q) hq
      exact ⟨i,hi,by simpa only [S,patch_preserves_lattice_coordinate Q hε s hv hi'] using hi'⟩)
  obtain ⟨su,sx⟩ := hV K (isClosed_meshCarrier hε _) hcell
  have ha : (A:ℝ≥0∞) ≤ C := ENNReal.coe_le_coe.mpr hAC
  have ht : (r:ℝ≥0∞)*A ≤ (C:ℝ≥0∞)*ε := by
    rw [←ENNReal.coe_mul,←ENNReal.coe_mul,ENNReal.coe_le_coe]
    calc
      _ = (2*m*A)*ε := by dsimp [r]; ring
      _ ≤ C*ε := by unfold C; gcongr; exact le_add_self
  exact ⟨⟨P,U,X,dec,nP,iP,iU,nX,mP.trans (mul_le_mul_left ha _),mB.trans (mul_le_mul_left ha _),
    mU.trans (by rw [←mul_assoc]; exact mul_le_mul_left ht _),mX.trans (by rw [←mul_assoc]; exact mul_le_mul_left ht _),
    sP.trans inter_subset_left,su,sx⟩⟩

theorem mesh_deform_axis_list {d m k} (hk : k+1<m) (qs : List (Cube d m)) :
    ∃ C : ℝ≥0, 0<C ∧ ∀ (ε : ℝ≥0) (hε : 0<ε) (c : Finset (Fin d → ℤ)) (T : Functional d (k+1)),
      normal T → integral (bdry T) → support T ⊆ meshCarrier ε hε c →
      Nonempty (MeshDecomposition T ε C (meshCarrier ε hε c) (wallConditions ε qs)) := by
  induction qs with
  | nil =>
    refine ⟨1,zero_lt_one,?_⟩
    intro ε hε c T hT hi hs
    exact ⟨⟨T,0,0,by simp,hT,hi,integral_zero,normal_zero,by simp,by simp,by simp,by simp,
      fun x hx => ⟨by simp [wallConditions],hs hx⟩,by simp [support_zero],by simp [support_zero]⟩⟩
  | cons q qs ih =>
    obtain ⟨A,hA,h⟩ := ih
    obtain ⟨B,hB,hq⟩ := mesh_deform_axes hk q
    let C := (1+B)*A
    have hBA : B*A ≤ C := by dsimp [C]; rw [add_mul,one_mul]; exact le_add_self
    refine ⟨C,mul_pos (by positivity) hA,?_⟩
    intro ε hε c T hT hi hs
    obtain ⟨u⟩ := h ε hε c T hT hi hs
    obtain ⟨v⟩ := hq qs ε hε c u.P u.normal_P u.integral_bdry u.support_P
    have bound {a b t : ℝ≥0∞} (h₁ : a ≤ A*t) (h₂ : b ≤ B*a) : b ≤ C*t :=
      h₂.trans ((mul_le_mul_right h₁ _).trans (by rw [←mul_assoc,←ENNReal.coe_mul]; exact mul_le_mul_left (ENNReal.coe_le_coe.mpr hBA) _))
    have add_bound {a b l t : ℝ≥0∞} (hl : l ≤ A*t) (ha : a ≤ (A:ℝ≥0∞)*ε*t) (hb : b ≤ (B:ℝ≥0∞)*ε*l) :
        a+b ≤ (C:ℝ≥0∞)*ε*t := by
      apply (add_le_add ha (hb.trans (mul_le_mul_right hl _))).trans_eq
      simp only [C,ENNReal.coe_mul,ENNReal.coe_add,ENNReal.coe_one]
      ring
    refine ⟨⟨v.P,u.Q+v.Q,u.X+v.X,?_,v.normal_P,v.integral_bdry,integral_add u.integral_Q v.integral_Q,
      normal_add u.normal_X v.normal_X,bound u.mass_P v.mass_P,bound u.mass_bdry v.mass_bdry,
      (mass_add ..).trans (add_bound u.mass_bdry u.mass_Q v.mass_Q),(mass_add ..).trans (add_bound u.mass_P u.mass_X v.mass_X),
      v.support_P,(support_add_subset ..).trans (union_subset u.support_Q v.support_Q),
      (support_add_subset ..).trans (union_subset u.support_X v.support_X)⟩⟩
    calc
      T = u.P+u.Q+bdry u.X := u.eqn
      _ = (v.P+v.Q+bdry v.X)+u.Q+bdry u.X := congrArg (fun W => W+u.Q+bdry u.X) v.eqn
      _ = _ := by rw [bdry_add]; abel

end FIFN.Euclidean
