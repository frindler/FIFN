module

public import FIFN.Proofs.Cubical.CellularLifts
public import FIFN.Proofs.Cubical.FaceLoad

/-! # Signed incidences and sharp mod-two lifting in codimension one

A facet of a top-dimensional chain sees the difference of the two adjacent
coefficients, up to orientation. Lifting the coefficients of a binary filling
to zero or one therefore gives a boundary with coefficients in {-1,0,1}.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d k : ℕ} {G : Type*} [AddCommGroup G]

private theorem cell_at_face (Q : Cube d (k+1)) (u : Fin (k+1) × Bool) (x : G) :
    cellBoundary Q x (Q.face u.1 u.2) = signed u.1 u.2 x := by
  rw [cellBoundary, Finsupp.finsetSum_apply, Finset.sum_eq_single u]
  · simp
  · intro v _ hv
    exact Finsupp.single_eq_of_ne' (fun e => hv (Q.face_injective e))
  · simp

private theorem cell_at_parent (F : Cube d k) (a : Fin d) (ha : a ∉ activeAxes F)
    (b : Bool) (x : G) :
    cellBoundary (parentCell F a ha b) x F =
      if b then paritySign (coordRank (activeAxes F) a) x
      else -paritySign (coordRank (activeAxes F) a) x := by
  let Q := parentCell F a ha b
  have h : a ∈ activeAxes Q := by simp [Q]
  let i := axisSlot Q a h
  have hf : Q.face i b = F := parent_face F a ha b
  have hi : coordRank (activeAxes F) a = i.val := by
    have e := coordRank_dir Q i
    have hdir : Q.dir i = a := dir_axisSlot Q a h
    rw [hdir, show activeAxes Q = insert a (activeAxes F) from parent_axes F a ha b,
      coordRank_insert ha, ite_eq_right (lt_irrefl _), add_zero] at e
    exact e
  calc
    _ = cellBoundary Q x (Q.face i b) := congrArg (cellBoundary Q x) hf.symm
    _ = signed i b x := cell_at_face Q (i,b) x
    _ = _ := by cases b <;> simp [signed_lower, signed_upper, hi]

/-- Evaluate a boundary by summing the signed jumps across all transverse axes.
This works even when the coefficient group has no norm. -/
theorem boundary_parents (R : Chain d (k+1) G) (F : Cube d k) :
    boundary R F = ∑ a : {a : Fin d // a ∉ activeAxes F},
      paritySign (coordRank (activeAxes F) a)
        (R (parentCell F a a.property true) - R (parentCell F a a.property false)) := by
  let f := fun u : {a : Fin d // a ∉ activeAxes F} × Bool =>
    parentCell F u.1.1 u.1.2 u.2
  have hs : incident R F ⊆ Finset.univ.image f := by
    intro Q hQ
    obtain ⟨u,hu⟩ := (face_iff_parent F Q).mp (Finset.mem_filter.mp hQ).2
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩
  have hz (Q) (hQ : Q ∈ Finset.univ.image f) (hn : Q ∉ incident R F) :
      cellBoundary Q (R Q) F = 0 := by
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hQ
    have h := (face_iff_parent F Q).mpr ⟨u,hu⟩
    have h' : Q ∉ R.support := fun hr => hn (Finset.mem_filter.mpr ⟨hr,h⟩)
    simp [Finsupp.notMem_support_iff.mp h']
  calc
    _ = ∑ Q ∈ incident R F, cellBoundary Q (R Q) F := by
      rw [boundary, Finsupp.sum_apply, Finsupp.sum, incident, Finset.sum_filter]
      refine Finset.sum_congr rfl fun Q _ => ?_
      split_ifs with h
      · rfl
      · rw [cellBoundary, Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun u _ => Finsupp.single_eq_of_ne' (fun e =>
          h (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, e⟩))
    _ = _ := by
      rw [Finset.sum_subset hs hz, Finset.sum_image (Set.injOn_of_injective (parent_injective F)),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : coordRank (activeAxes F) a % 2 = 0 <;>
        simp [cell_at_parent, paritySign, h, sub_eq_add_neg, add_comm]

/-- In characteristic two, every incidence contributes with the same sign. -/
theorem boundary_parents_two (R : Chain d (k+1) (ZMod 2)) (F : Cube d k) :
    boundary R F = ∑ a : {a : Fin d // a ∉ activeAxes F},
      (R (parentCell F a a.property true) + R (parentCell F a a.property false)) := by
  have neg (x : ZMod 2) : -x = x := by revert x; decide
  rw [boundary_parents]
  simp [paritySign, sub_eq_add_neg, neg]

/-- A facet of a top-dimensional chain has exactly one transverse axis. -/
theorem top_boundary_jump (R : Chain (k+1) (k+1) G) (F : Cube (k+1) k) :
    ∃ a : {a : Fin (k+1) // a ∉ activeAxes F},
      boundary R F = paritySign (coordRank (activeAxes F) a)
        (R (parentCell F a a.property true) - R (parentCell F a a.property false)) := by
  have hc : ((activeAxes F)ᶜ).card = 1 := by simp [Finset.card_compl, card_activeAxes]
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hc
  have hn : a ∉ activeAxes F := Finset.mem_compl.mp (by rw [ha]; simp)
  refine ⟨⟨a,hn⟩, ?_⟩
  rw [boundary_parents, Finset.sum_eq_single (⟨a,hn⟩ : {a : Fin (k+1) // a ∉ activeAxes F})]
  · intro b _ hb
    have hm := Finset.mem_compl.mpr b.property
    rw [ha] at hm
    exact (hb (Subtype.ext (Finset.mem_singleton.mp hm))).elim
  · simp

/-- The boundary of a zero-one top chain has coefficients in {-1,0,1}. -/
theorem unit_top_boundary (R : Chain (k+1) (k+1) ℤ)
    (h : ∀ Q, R Q = 0 ∨ R Q = 1) (F : Cube (k+1) k) :
    boundary R F = 0 ∨ boundary R F = 1 ∨ boundary R F = -1 := by
  obtain ⟨a,ha⟩ := top_boundary_jump R F
  rw [ha]
  have ht := h (parentCell F a a.property true)
  have hf := h (parentCell F a a.property false)
  unfold paritySign
  split <;> omega

/-- The mass of any integral lift is at least the support size of its reduction. -/
theorem reduction_card_le_mass (Z : Chain d k ℤ) :
    ((mapCoeff (Int.castAddHom (ZMod 2)) Z).support.card : ℝ) ≤ mass 1 Z := by
  have hs : (mapCoeff (Int.castAddHom (ZMod 2)) Z).support ⊆ Z.support := by
    intro F hF
    rw [Finsupp.mem_support_iff, mapCoeff_apply] at hF
    exact Finsupp.mem_support_iff.mpr fun e => hF (by simp [e])
  rw [mass_eq, one_pow, one_mul, l1, Finsupp.sum]
  calc
    _ ≤ (Z.support.card : ℝ) := by exact_mod_cast Finset.card_le_card hs
    _ = ∑ _F ∈ Z.support, (1 : ℝ) := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun F hF => ?_
      have h : 0 < |Z F| := abs_pos.mpr (Finsupp.mem_support_iff.mp hF)
      rw [Int.norm_eq_abs]
      exact_mod_cast (show 1 ≤ |Z F| by omega)

/-- Reduction modulo two keeps all faces with unit coefficients. -/
theorem support_unit_coeff (Z : Chain d k ℤ) (h : ∀ F, Z F = 0 ∨ Z F = 1 ∨ Z F = -1) :
    (mapCoeff (Int.castAddHom (ZMod 2)) Z).support = Z.support := by
  ext F
  simp only [Finsupp.mem_support_iff, mapCoeff_apply]
  rcases h F with e | e | e <;> simp [e]

/-- Unit coefficients make reduction modulo two preserve the exact mass. -/
theorem mass_unit_coeff (Z : Chain d k ℤ) (h : ∀ F, Z F = 0 ∨ Z F = 1 ∨ Z F = -1) :
    mass 1 Z = ((mapCoeff (Int.castAddHom (ZMod 2)) Z).support.card : ℝ) := by
  rw [support_unit_coeff Z h, mass_eq, one_pow, one_mul, l1, Finsupp.sum]
  calc
    _ = ∑ _F ∈ Z.support, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun F hF => ?_
      rcases (h F).resolve_left (Finsupp.mem_support_iff.mp hF) with e | e <;> simp [e]
    _ = _ := by simp

/-- Young's estimate in codimension one, with constant one and the same support. -/
theorem lift_codimension_one_support (A : Chain (k+2) (k+1) (ZMod 2)) (hA : boundary A = 0) :
    ∃ Z : Chain (k+2) (k+1) ℤ, boundary Z = 0 ∧
      mapCoeff (Int.castAddHom (ZMod 2)) Z = A ∧
      Z.support = A.support ∧ mass 1 Z = A.support.card := by
  obtain ⟨B,hB⟩ := cubical_cycle_bounds hA
  let R := B.mapRange (fun x : ZMod 2 => (x.val : ℤ)) (by simp)
  have hR : mapCoeff (Int.castAddHom (ZMod 2)) R = B := by
    ext Q
    change (((B Q).val : ℤ) : ZMod 2) = B Q
    simp
  have hu (Q) : R Q = 0 ∨ R Q = 1 := by
    change ((B Q).val : ℤ) = 0 ∨ ((B Q).val : ℤ) = 1
    have h := (B Q).val_lt
    omega
  have he : mapCoeff (Int.castAddHom (ZMod 2)) (boundary R) = A := by
    rw [← boundary_mapCoeff, hR, hB]
  refine ⟨boundary R, boundary_boundary _, he, ?_, ?_⟩
  · rw [← he, support_unit_coeff _ (unit_top_boundary R hu)]
  · rw [mass_unit_coeff _ (unit_top_boundary R hu), he]

/-- The sharp mass estimate in the form used by the dimensional reduction. -/
theorem lift_codimension_one (A : Chain (k+2) (k+1) (ZMod 2)) (hA : boundary A = 0) :
    ∃ Z : Chain (k+2) (k+1) ℤ, boundary Z = 0 ∧
      mapCoeff (Int.castAddHom (ZMod 2)) Z = A ∧ mass 1 Z = A.support.card := by
  obtain ⟨Z,hZ,he,_,hm⟩ := lift_codimension_one_support A hA
  exact ⟨Z,hZ,he,hm⟩

end FIFN.Young
