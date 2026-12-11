module

public import FIFN.Proofs.Deformation.VertexDeformation

/-! # Fixed-grid deformation of one-currents on the real line -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal NNReal
open Set
namespace FIFN.Euclidean

private def lineVertex (n : ℤ) := gridVertex (fun _ : Fin 1 => n)

private def lineEdge (n : ℤ) : Cube 1 1 := ⟨fun _ => n,(OrderIso.refl _).toOrderEmbedding⟩

private theorem edge_boundary {G : Type*} [AddCommGroup G] (n : ℤ) (c : G) :
    boundary (Finsupp.single (lineEdge n) c) =
      Finsupp.single (lineVertex (n+1)) c - Finsupp.single (lineVertex n) c := by
  have face (u : Bool) : (lineEdge n).face 0 u = lineVertex (n + if u then 1 else 0) := by
    apply Cube.ext
    · funext i; fin_cases i; cases u <;> rfl
    · ext j; exact j.elim0
  simp [boundary_single,cellBoundary,Fintype.sum_prod_type,
    face,signed,sub_eq_add_neg,add_comm]

private theorem interval_boundary {G : Type*} [AddCommGroup G] (n : ℤ) (c : G) : ∃ A : Chain 1 1 G,
    boundary A = Finsupp.single (lineVertex n) c - Finsupp.single (lineVertex 0) c := by
  induction n using Int.induction_on with
  | zero => exact ⟨0,by simp [boundary]⟩
  | succ n ih =>
    obtain ⟨A,hA⟩ := ih
    refine ⟨A + Finsupp.single (lineEdge n) c,?_⟩
    rw [boundary_add,hA,edge_boundary]; abel
  | pred n ih =>
    obtain ⟨A,hA⟩ := ih
    refine ⟨A - Finsupp.single (lineEdge (-(n:ℤ)-1)) c,?_⟩
    rw [boundary_sub,hA,edge_boundary,sub_add_cancel]; abel

/-- A finitely supported zero-chain on the line differs from a cubical boundary
by its total charge at the origin. -/
private theorem line_augmentation {G : Type*} [AddCommGroup G] (B : Chain 1 0 G) : ∃ (A : Chain 1 1 G) (c : G),
    B = boundary A + Finsupp.single (lineVertex 0) c := by
  induction B using Finsupp.induction_linear with
  | zero => exact ⟨0,0,by simp [boundary]⟩
  | add B D hb hd =>
    obtain ⟨A,c,ha⟩ := hb
    obtain ⟨A',c',ha'⟩ := hd
    exact ⟨A+A',c+c',by rw [ha,ha',boundary_add,Finsupp.single_add]; abel⟩
  | single v c =>
    have hv : v = lineVertex (v.base 0) := by
      apply Cube.ext
      · funext i; fin_cases i; rfl
      · ext j; exact j.elim0
    obtain ⟨A,hA⟩ := interval_boundary (v.base 0) c
    exact ⟨A,c,by rw [hA,sub_add_cancel,←hv]⟩

/-- A compact normal current on the line whose boundary is supported on
grid vertices with integer weights is an integer grid chain. -/
theorem line_grid_filling {h : ℝ} (hh : 0 ≤ h) {R : Functional 1 1} (hR : normal R)
    (B : Chain 1 0 ℤ) (hb : bdry R = chainCurrent h (castInt B)) :
    ∃ A : Chain 1 1 ℤ, R = chainCurrent h (castInt A) := by
  obtain ⟨A,c,ha⟩ := line_augmentation B
  let S := chainCurrent h (castInt A)
  have hS : normal S := chainCurrent_normal hh _
  let x := gridPoint h (fun _ : Fin 1 => (0:ℤ))
  have he : bdry (R-S) = (c:ℝ) • pointCurrent x := by
    rw [bdry_sub,hb,ha,map_add,chainCurrent_add]
    have e : chainCurrent h (castInt (boundary A)) = bdry S := by
      rw [show S = chainCurrent h (castInt A) from rfl,chainCurrent_stokes]
      simp only [castInt,boundary_mapCoeff]
    rw [e,castInt,mapCoeff_single]
    change bdry S + chainCurrent h (Finsupp.single (gridVertex _) (c:ℝ)) - bdry S = _
    rw [vertex_current]; abel
  have hn : normal (R-S) := sub_eq_add_neg R S ▸ normal_add hR (normal_neg hS)
  have hc := atom_boundary_augmentation _ hn (Finsupp.single x c) (he.trans (atomCurrent_single x c).symm)
  have hzero : c = 0 := by
    by_contra hne
    simp [hne] at hc
  refine ⟨A,topFilling_unique hR hS ?_⟩
  simpa [hzero,sub_eq_zero] using he

/-- Real coefficients on the line, including nonintegral endpoint charges. -/
theorem line_grid_filling_real {h : ℝ} (hh : 0 ≤ h) {R : Functional 1 1} (hR : normal R)
    (B : Chain 1 0 ℝ) (hb : bdry R = chainCurrent h B) :
    ∃ A : Chain 1 1 ℝ, R = chainCurrent h A := by
  obtain ⟨A,c,ha⟩ := line_augmentation B
  let S := chainCurrent h A
  let x := gridPoint h (fun _ : Fin 1 => (0:ℤ))
  have hS : normal S := chainCurrent_normal hh _
  have he : bdry (R-S) = c • pointCurrent x := by
    rw [bdry_sub,hb,ha,chainCurrent_add,←chainCurrent_stokes]
    change bdry S + chainCurrent h (Finsupp.single (gridVertex _) c) - bdry S = _
    rw [vertex_current]; abel
  have hc : c = 0 := by
    by_contra h
    have hn := normal_smul c⁻¹ (normal_add hR (normal_neg hS))
    rw [←sub_eq_add_neg] at hn
    have e : bdry (c⁻¹ • (R-S)) = atomCurrent (Finsupp.single x 1) := by
      rw [bdry_smul,he,smul_smul,inv_mul_cancel₀ h,one_smul,atomCurrent_single]; simp
    have hh := atom_boundary_augmentation _ hn _ e
    simp at hh
  exact ⟨A,topFilling_unique hR hS (by simpa [bdry_sub,hc,sub_eq_zero] using he)⟩

/-- Proposition 4.1 for arbitrary compact normal one-currents on the line,
with constant one. The two-dimensional error vanishes, and even the
approximating grid chain has integer coefficients. -/
theorem deformation_line (R : Functional 1 1) (ε : ℝ≥0) (hε : 0 < ε)
    (hR : normal R) (hT : integral (bdry R)) :
    ∃ (A : Chain 1 1 ℤ) (Q : Functional 1 1),
      integral Q ∧ R = chainCurrent ε (castInt A) + Q ∧
      mass (chainCurrent ε (castInt A)) ≤ mass R + ε * mass (bdry R) ∧
      mass Q ≤ ε * mass (bdry R) ∧
      mass (bdry (chainCurrent ε (castInt A))) ≤ mass (bdry R) ∧
      support (chainCurrent ε (castInt A)) ∪ support Q ⊆
        Metric.cthickening (ε : ℝ) (support R) := by
  obtain ⟨B,Q,hQ,he,hmB,hmQ,hsQ⟩ := deform_zeroCurrent hT.2 (h := (ε:ℝ)) hε
  simp only [Nat.cast_one,one_mul,ENNReal.ofReal_coe_nnreal] at hmQ hsQ
  have hs : normal (R-Q) := sub_eq_add_neg R Q ▸ normal_add hR (normal_neg (normal_of_integral hQ))
  have hb : bdry (R-Q) = chainCurrent ε (castInt B) := by rw [bdry_sub,he,add_sub_cancel_right]
  obtain ⟨A,hA⟩ := line_grid_filling ε.2 hs B hb
  refine ⟨A,Q,?_⟩
  erw [←hA]
  have hQK := hsQ.trans (Metric.cthickening_subset_of_subset _ (support_bdry_subset R))
  refine ⟨hQ,(sub_add_cancel ..).symm,?_,hmQ,hb ▸ hmB,?_⟩
  · exact (show mass (R-Q) ≤ mass R + mass Q by simpa [sub_eq_add_neg] using mass_add R (-Q)).trans
      (add_le_add le_rfl hmQ)
  · apply union_subset _ hQK
    rw [sub_eq_add_neg]
    exact (support_add_subset ..).trans (union_subset (Metric.self_subset_cthickening _) (support_neg Q ▸ hQK))

end FIFN.Euclidean
