module

public import FIFN.Proofs.Cubical.Cubical

/-!
# Slicing cubical cycles by lattice boxes

An occupied boundary facet of a truncated cycle must see a cube on each
side of the truncation. Their entry radii differ by at most one. Thus the
included cube belongs to the current shell, and we pay for it only once
when summing over the radii.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN.Young

variable {d p : ℕ} {G : Type*} [AddCommGroup G]

/-- Least integer sup radius about `x` containing the whole closed cube. -/
def entryRadius (x : Fin d → ℤ) (Q : Cube d p) : ℕ :=
  max (Finset.univ.sup fun a =>
    max (x a - Q.base a).toNat (Q.base a - x a).toNat)
    (Finset.univ.sup fun i => (Q.base (Q.dir i) + 1 - x (Q.dir i)).toNat)

theorem entryRadius_le_iff (x : Fin d → ℤ) (Q : Cube d p) (t : ℕ) :
    entryRadius x Q ≤ t ↔
      (∀ a, x a - Q.base a ≤ t ∧ Q.base a - x a ≤ t) ∧
      (∀ i, Q.base (Q.dir i) + 1 - x (Q.dir i) ≤ t) := by
  simp only [entryRadius, max_le_iff, Finset.sup_le_iff, Finset.mem_univ,
    true_implies, Int.toNat_le]

theorem entryRadius_face (x : Fin d → ℤ) (Q : Cube d (p+1))
    (F : Cube d p) (hF : F ∈ Q.faces) :
    entryRadius x F ≤ entryRadius x Q ∧ entryRadius x Q ≤ entryRadius x F + 1 := by
  obtain ⟨⟨i,b⟩, _, rfl⟩ := Finset.mem_image.mp hF
  change entryRadius x (Q.face i b) ≤ entryRadius x Q ∧
    entryRadius x Q ≤ entryRadius x (Q.face i b) + 1
  have hQ := (entryRadius_le_iff x Q _).mp le_rfl
  have hf := (entryRadius_le_iff x (Q.face i b) _).mp le_rfl
  have base (a : Fin d) : (Q.face i b).base a =
      Q.base a + if b = true ∧ a = Q.dir i then 1 else 0 := rfl
  constructor
  · apply (entryRadius_le_iff _ _ _).mpr
    constructor
    · intro a
      have h := hQ.1 a
      rw [base]
      split
      next ha =>
        rw [ha.2] at h ⊢
        have := hQ.2 i
        omega
      · omega
    · intro j
      have hne : Q.dir (i.succAbove j) ≠ Q.dir i :=
        fun e => Fin.succAbove_ne i j (Q.dir.injective e)
      change (Q.face i b).base (Q.dir (i.succAbove j)) + 1 - x (Q.dir (i.succAbove j)) ≤ _
      rw [base, ite_eq_right (fun h => hne h.2), add_zero]
      exact hQ.2 _
  · apply (entryRadius_le_iff _ _ _).mpr
    constructor
    · intro a
      have h := hf.1 a
      rw [base] at h
      split at h <;> omega
    · intro j
      have h := hf.1 (Q.dir j)
      rw [base] at h
      split at h <;> omega

/-- A nonzero boundary coefficient comes from an occupied incident cube. -/
theorem exists_incident_of_boundary (A : Chain d (p+1) G) {F : Cube d p}
    (hF : boundary A F ≠ 0) : ∃ Q ∈ A.support, F ∈ Q.faces := by
  rw [boundary, Finsupp.sum_apply, Finsupp.sum] at hF
  obtain ⟨Q,hQ,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hF
  rw [cellBoundary, Finsupp.finsetSum_apply] at h
  obtain ⟨u,hu,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨Q,hQ,Finset.mem_image.mpr ⟨u,hu,?_⟩⟩
  by_contra hn
  exact h (Finsupp.single_eq_of_ne' hn)

/-- Keep the cubes wholly contained in the closed box of radius `t`. -/
def inBall (x : Fin d → ℤ) (t : ℕ) (A : Chain d p G) : Chain d p G :=
  A.filter (fun Q => entryRadius x Q ≤ t)

theorem boundary_inBall_subset (x : Fin d → ℤ) (t : ℕ)
    (A : Chain d (p+1) G) (hA : boundary A = 0) :
    (boundary (inBall x t A)).support ⊆
      (A.support.filter (fun Q => entryRadius x Q = t)).biUnion Cube.faces := by
  intro F hF
  have hi := Finsupp.mem_support_iff.mp hF
  have ho : boundary (A - inBall x t A) F ≠ 0 := by
    simpa [hA] using hi
  obtain ⟨Q,hQ,hQF⟩ := exists_incident_of_boundary _ hi
  obtain ⟨P,hP,hPF⟩ := exists_incident_of_boundary _ ho
  have hp : ¬entryRadius x P ≤ t := by
    intro he
    exact Finsupp.mem_support_iff.mp hP (by simp [inBall, he])
  rw [inBall, Finsupp.support_filter, Finset.mem_filter] at hQ
  have h₁ := (entryRadius_face x Q F hQF).1
  have h₂ := (entryRadius_face x P F hPF).2
  exact Finset.mem_biUnion.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQ.1, by omega⟩, hQF⟩

theorem boundary_inBall_card (x : Fin d → ℤ) (t : ℕ)
    (A : Chain d (p+1) G) (hA : boundary A = 0) :
    (boundary (inBall x t A)).support.card ≤
      2 * (p+1) * (A.support.filter (fun Q => entryRadius x Q = t)).card := by
  rw [Nat.mul_comm (2 * (p+1))]
  exact (Finset.card_le_card (boundary_inBall_subset x t A hA)).trans
    (Finset.card_biUnion_le_card_mul _ _ _ (fun Q _ => (Cube.card_faces Q).le))

/-- Sum over any interval of integer radii. The bound uses only the mass
inside the largest box and is valid for all abelian coefficient groups. -/
theorem sum_boundary_inBall (x : Fin d → ℤ) (r R : ℕ)
    (A : Chain d (p+1) G) (hA : boundary A = 0) :
    (∑ t ∈ Finset.Icc r R, (boundary (inBall x t A)).support.card) ≤
      2 * (p+1) * (inBall x R A).support.card := by
  apply (Finset.sum_le_sum (s := Finset.Icc r R)
    (fun t _ => boundary_inBall_card x t A hA)).trans
  rw [← Finset.mul_sum, Finset.sum_card_fiberwise_eq_card_filter, inBall,
    Finsupp.support_filter]
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro Q hQ
  obtain ⟨hQ,h⟩ := Finset.mem_filter.mp hQ
  exact Finset.mem_filter.mpr ⟨hQ,(Finset.mem_Icc.mp h).2⟩

/-- Some slice between `r` and `R` costs at most the average bound.
Taking `R = 2*r` gives the factor `r+1` on the left. -/
theorem exists_slice (x : Fin d → ℤ) {r R : ℕ} (hr : r ≤ R)
    (A : Chain d (p+1) G) (hA : boundary A = 0) :
    ∃ t ∈ Finset.Icc r R, (R + 1 - r) * (boundary (inBall x t A)).support.card ≤
      2 * (p+1) * (inBall x R A).support.card := by
  obtain ⟨t,ht,hmin⟩ := (Finset.Icc r R).exists_min_image
    (fun t => (boundary (inBall x t A)).support.card) ⟨r,Finset.mem_Icc.mpr ⟨le_rfl,hr⟩⟩
  refine ⟨t,ht,?_⟩
  have h := Finset.sum_le_sum hmin
  rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc] at h
  exact h.trans (sum_boundary_inBall x r R A hA)

end FIFN.Young
