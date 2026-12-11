module

public import FIFN.Statements

/-! # Cubical faces, change of coefficients, and the mass estimate -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace FIFN

theorem Cube.face_injective {d p : ℕ} (Q : Cube d (p+1)) :
    Function.Injective (fun u : Fin (p+1) × Bool => Q.face u.1 u.2) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have hij : i = j := Fin.succAbove_left_injective (funext fun t =>
    Q.dir.injective (congrArg (fun F : Cube d p => F.dir t) h))
  subst j
  have hc := congrArg (fun F : Cube d p => F.base (Q.dir i)) h
  cases b <;> cases c <;> first | rfl | exfalso; simp [Cube.face] at hc

@[simp] theorem Cube.card_faces {d p : ℕ} (Q : Cube d (p+1)) :
    Q.faces.card = 2 * (p+1) := by
  classical
  rw [Cube.faces, Finset.card_image_of_injective _ Q.face_injective]
  simp [Nat.mul_comm]

@[simp] theorem signed_zero {G : Type*} [AddCommGroup G] {p : ℕ} (i : Fin p) (b : Bool) :
    signed i b (0:G) = 0 := by simp [signed]

@[simp] theorem norm_signed {G : Type*} [NormedAddCommGroup G] {p : ℕ} (i : Fin p) (b : Bool) (a : G) :
    ‖signed i b a‖ = ‖a‖ := by simp [signed, apply_ite norm]

theorem signed_add {G : Type*} [AddCommGroup G] {p : ℕ} (i : Fin p) (b : Bool) (a c : G) :
    signed i b (a+c) = signed i b a + signed i b c := by
  unfold signed
  split <;> simp_all [add_comm]

theorem map_signed {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    {p : ℕ} (i : Fin p) (b : Bool) (a : G) : f (signed i b a) = signed i b (f a) := by
  unfold signed
  split <;> simp

@[simp] theorem cellBoundary_zero {d p : ℕ} {G : Type*} [AddCommGroup G] (Q : Cube d (p+1)) :
    cellBoundary Q (0 : G) = 0 := by simp [cellBoundary]

def cellBoundaryHom {d p : ℕ} {G : Type*} [AddCommGroup G] (Q : Cube d (p+1)) :
    G →+ Chain d p G where
  toFun := cellBoundary Q
  map_zero' := cellBoundary_zero Q
  map_add' a b := by simp [cellBoundary, signed_add, Finsupp.single_add, Finset.sum_add_distrib]

def boundaryHom {d p : ℕ} {G : Type*} [AddCommGroup G] : Chain d (p+1) G →+ Chain d p G :=
  Finsupp.liftAddHom cellBoundaryHom

theorem boundaryHom_apply {d p : ℕ} {G : Type*} [AddCommGroup G] (R : Chain d (p+1) G) :
    boundaryHom R = boundary R := rfl

@[simp] theorem boundary_add {d p : ℕ} {G : Type*} [AddCommGroup G] (R S : Chain d (p+1) G) :
    boundary (R+S) = boundary R + boundary S := map_add boundaryHom R S

@[simp] theorem boundary_sub {d p : ℕ} {G : Type*} [AddCommGroup G] (R S : Chain d (p+1) G) :
    boundary (R-S) = boundary R - boundary S := map_sub boundaryHom R S

@[simp] theorem boundary_single {d p : ℕ} {G : Type*} [AddCommGroup G] (Q : Cube d (p+1)) (a : G) :
    boundary (Finsupp.single Q a) = cellBoundary Q a :=
  Finsupp.sum_single_index (cellBoundary_zero Q)

@[simp] theorem mapCoeff_single {d p : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (Q : Cube d p) (a : G) : mapCoeff f (Finsupp.single Q a) = Finsupp.single Q (f a) :=
  Finsupp.mapRange_single (hf := map_zero f)

@[simp] theorem mapCoeff_apply {d p : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (R : Chain d p G) (Q : Cube d p) : mapCoeff f R Q = f (R Q) := rfl

theorem boundary_mapCoeff {d p : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (R : Chain d (p+1) G) : boundary (mapCoeff f R) = mapCoeff f (boundary R) := by
  induction R using Finsupp.induction_linear with
  | zero => simp [boundary]
  | single Q a => simp [cellBoundary, map_sum, map_signed]
  | add R S hR hS => simp [hR, hS]

/-- The sum of the coefficient norms before multiplying by the volume of a cube. -/
def l1 {α G : Type*} [NormedAddCommGroup G] (R : α →₀ G) := R.sum (fun _ a => ‖a‖)

@[simp] theorem l1_zero {α G : Type*} [NormedAddCommGroup G] : l1 (0 : α →₀ G) = 0 := by
  simp [l1]

@[simp] theorem l1_single {α G : Type*} [NormedAddCommGroup G] (i : α) (a : G) :
    l1 (Finsupp.single i a) = ‖a‖ := Finsupp.sum_single_index (norm_zero)

theorem l1_add_le {α G : Type*} [NormedAddCommGroup G] (R S : α →₀ G) :
    l1 (R+S) ≤ l1 R + l1 S := by
  classical
  let U := R.support ∪ S.support
  have hx (X : α →₀ G) (h : X.support ⊆ U) : l1 X = ∑ i ∈ U, ‖X i‖ :=
    X.sum_of_support_subset h _ (by simp)
  rw [hx _ Finsupp.support_add, hx _ Finset.subset_union_left, hx _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => norm_add_le _ _

@[simp] theorem l1_neg {α G : Type*} [NormedAddCommGroup G] (R : α →₀ G) : l1 (-R) = l1 R := by
  simp [l1, Finsupp.sum]

theorem l1_sum_le {α G ι : Type*} [NormedAddCommGroup G] (s : Finset ι) (f : ι → α →₀ G) :
    l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (l1_add_le _ _).trans (add_le_add le_rfl ih)

theorem mass_eq {d p : ℕ} {G : Type*} [NormedAddCommGroup G] (h : ℝ) (R : Chain d p G) :
    mass h R = h ^ p * l1 R := rfl

theorem l1_cellBoundary_le {d p : ℕ} {G : Type*} [NormedAddCommGroup G] (Q : Cube d (p+1)) (a : G) :
    l1 (cellBoundary Q a) ≤ 2 * (p+1 : ℝ) * ‖a‖ := by
  apply (l1_sum_le _ _).trans
  simp [Nat.cast_add, mul_comm]

theorem l1_boundary_le {d p : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (p+1) G) :
    l1 (boundary R) ≤ 2 * (p+1 : ℝ) * l1 R := by
  apply (l1_sum_le R.support _).trans
  unfold l1 Finsupp.sum
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun Q _ => l1_cellBoundary_le Q (R Q)

/-- Lemma 2.1. -/
theorem lemma2_1 : Challenge.lemma2_1.{u} := by
  intro d k G inst mesh hm R
  rw [mass_eq, mass_eq, pow_succ]
  calc
    _ = (mesh ^ k * mesh) * l1 (boundary R) := by ring
    _ ≤ (mesh ^ k * mesh) * (2 * (k+1 : ℝ) * l1 R) :=
      mul_le_mul_of_nonneg_left (l1_boundary_le R) (by positivity)
    _ = _ := by ring

end FIFN
