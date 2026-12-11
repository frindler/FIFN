module

public import FIFN.Proofs.Cubical.History

/-! # Subdivision of a coarse cube into the unit grid -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

def tile {d p : ℕ} (m : ℕ) (Q : Cube d p) (t : Fin p → Fin m) : Cube d p where
  base a := (m : ℤ) * Q.base a + ∑ i : Fin p, if Q.dir i = a then (t i : ℤ) else 0
  dir := Q.dir

def subdivideHom {d p : ℕ} {G : Type*} [AddCommGroup G] (m : ℕ) : Chain d p G →+ Chain d p G :=
  Finsupp.liftAddHom (fun Q => ∑ t : Fin p → Fin m, Finsupp.singleAddHom (tile m Q t))

def subdivide {d p : ℕ} {G : Type*} [AddCommGroup G] (m : ℕ) (R : Chain d p G) : Chain d p G :=
  subdivideHom m R

@[simp] theorem subdivide_single {d p : ℕ} {G : Type*} [AddCommGroup G] (m : ℕ) (Q : Cube d p) (a : G) :
    subdivide m (Finsupp.single Q a) = ∑ t : Fin p → Fin m, Finsupp.single (tile m Q t) a := by
  simp [subdivide,subdivideHom,AddMonoidHom.finsetSum_apply]

@[simp] theorem subdivide_zero {d p : ℕ} {G : Type*} [AddCommGroup G] (m : ℕ) :
    subdivide m (0 : Chain d p G) = 0 := map_zero _

@[simp] theorem subdivide_add {d p : ℕ} {G : Type*} [AddCommGroup G] (m : ℕ) (R S : Chain d p G) :
    subdivide m (R+S) = subdivide m R + subdivide m S := map_add _ _ _

@[simp] theorem subdivide_sub {d p : ℕ} {G : Type*} [AddCommGroup G] (m : ℕ) (R S : Chain d p G) :
    subdivide m (R-S) = subdivide m R - subdivide m S := map_sub _ _ _

@[simp] theorem subdivide_one {d p : ℕ} {G : Type*} [AddCommGroup G] (R : Chain d p G) :
    subdivide 1 R = R := by
  induction R using Finsupp.induction_linear with
  | zero => simp
  | add X Y hx hy => simp [hx,hy]
  | single Q a =>
    have ht (t : Fin p → Fin 1) : tile 1 Q t = Q := by
      apply Cube.ext
      · funext i; simp [tile,Fin.fin_one_eq_zero]
      · rfl
    simp [ht]

theorem subdivide_mapCoeff {d p : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (m : ℕ) (R : Chain d p G) : subdivide m (mapCoeff f R) = mapCoeff f (subdivide m R) := by
  induction R using Finsupp.induction_linear with
  | zero => simp
  | add X Y hx hy => simp [hx,hy]
  | single Q a => simp [map_sum]

theorem mass_subdivide_le {d p : ℕ} {G : Type*} [NormedAddCommGroup G] (m : ℕ) (R : Chain d p G) :
    mass 1 (subdivide m R) ≤ mass m R := by
  simp only [mass_eq,one_pow,one_mul]
  have he : subdivide m R = ∑ Q ∈ R.support, ∑ t : Fin p → Fin m, Finsupp.single (tile m Q t) (R Q) := by
    unfold subdivide subdivideHom
    change R.sum _ = _
    apply Finset.sum_congr rfl
    intro Q _; simp [AddMonoidHom.finsetSum_apply]
  rw [he]
  change _ ≤ (m:ℝ)^p * ∑ Q ∈ R.support, ‖R Q‖
  rw [Finset.mul_sum]
  apply (l1_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro Q _
  apply (l1_sum_le _ _).trans_eq
  simp

/-- Coarse fillings and the bridging homotopy are both represented on the unit grid. -/
def Intermediate.subdivisionBoundary : Prop := ∀ (d k m : ℕ), 0 < m → ∀ (R : Chain d (k+1) ℝ),
  boundary (subdivide m R) = subdivide m (boundary R)

/-- The prism used to construct the lift in Proposition 3.1. Only closed half-integral chains are swept.
The order of the two end chains fixes the sign convention for this homotopy. -/
def Intermediate.coarseningPrism : Prop :=
  ∀ d k : ℕ, k+1 ≤ d → ∃ H : ℝ, 0 < H ∧ ∀ (j : ℕ) (δ : Shift d) (B : Chain d k ℝ),
    (∃ T : Chain d k ℤ, B+B = castInt T) →
    (∀ l : ℕ, ∀ e : k = l+1, boundary (e ▸ B : Chain d (l+1) ℝ) = 0) →
    ∃ P : Chain d (k+1) ℝ, boundary P = subdivide (2^(j+1)) (coarsen δ B) - subdivide (2^j) B ∧
      (∃ Z : Chain d (k+1) ℤ, P+P = castInt Z) ∧ mass 1 P ≤ H*2^j*mass (2^j) B

end FIFN
