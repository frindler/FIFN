module

public import FIFN.Proofs.Young.Selection

/-! # Integer Lipschitz extension on the full base lattice

Take the finite minimum separately in each transverse coordinate. The
same integer bound works in every coordinate, hence in the sup norm.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {p : ℕ} {ι : Type} {U : Finset (Fin p → ℤ)} {L : ℕ}
  {f : (Fin p → ℤ) → ι → ℤ}

/-- A global sup-norm Lipschitz bound, in the units of the original grid. -/
def GridLipschitz (L : ℕ) (g : (Fin p → ℤ) → ι → ℤ) : Prop :=
  ∀ x y a, |g x a - g y a| ≤ ((L * gridDist x y : ℕ) : ℤ)

/-- In finitely many coordinates this also bounds the integer sup distance
used for heights throughout the grid argument. -/
theorem GridLipschitz.dist_le [Fintype ι] (hf : GridLipschitz L f) (x y : Fin p → ℤ) :
    rectEntry (f x) (f x) (f y) ≤ L * gridDist x y := by
  apply (rectEntry_le_iff ..).mpr
  intro a
  have := abs_le.mp (hf x y a)
  omega

/-- Integer McShane extension. With no prescribed values take the zero map. -/
def extendHeight (U : Finset (Fin p → ℤ)) (L : ℕ) (f : (Fin p → ℤ) → ι → ℤ)
    (x : Fin p → ℤ) (a : ι) : ℤ :=
  if h : U.Nonempty then U.inf' h (fun y => f y a + ((L * gridDist x y : ℕ) : ℤ)) else 0

/-- A prescribed value attains the minimum at its own site. -/
theorem extendHeight_eq
    (hf : ∀ x ∈ U, ∀ y ∈ U, ∀ a, |f x a - f y a| ≤ ((L * gridDist x y : ℕ) : ℤ))
    {x : Fin p → ℤ} (hx : x ∈ U) : extendHeight U L f x = f x := by
  funext a
  have h : U.Nonempty := ⟨x,hx⟩
  rw [extendHeight, dite_eq_left h]
  apply le_antisymm
  · exact (Finset.inf'_le _ hx).trans_eq (by simp [gridDist_eq_zero.mpr (rfl : x = x)])
  · exact Finset.le_inf' _ _ fun y hy =>
      sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hf x hx y hy a)).1

/-- Even for incompatible data the minimum is globally L-Lipschitz.
Compare both minima against the same site using the triangle inequality. -/
theorem extendHeight_lipschitz (U : Finset (Fin p → ℤ)) (L : ℕ)
    (f : (Fin p → ℤ) → ι → ℤ) : GridLipschitz L (extendHeight U L f) := by
  have step (x y : Fin p → ℤ) (a : ι) :
      extendHeight U L f x a - extendHeight U L f y a ≤ ((L * gridDist x y : ℕ) : ℤ) := by
    by_cases h : U.Nonempty
    · rw [extendHeight, extendHeight, dite_eq_left h, dite_eq_left h, sub_le_comm]
      apply Finset.le_inf'
      intro z hz
      have hx := Finset.inf'_le (fun t => f t a + ((L * gridDist x t : ℕ) : ℤ)) hz
      have hd := Nat.mul_le_mul_left L (gridDist_triangle x y z)
      rw [Nat.mul_add] at hd
      omega
    · simp [extendHeight,h]
      positivity
  intro x y a
  exact abs_sub_le_iff.mpr ⟨step x y a, by rw [gridDist_comm]; exact step y x a⟩

variable {d : ℕ} {J : Fin p ↪o Fin d} {V : Chain d p (ZMod 2)}
  {g : (Fin p → ℤ) → Height J}

theorem LipschitzSelection.extend_eq (hg : LipschitzSelection J V U L g) {x} (hx : x ∈ U) :
    extendHeight U L g x = g x :=
  extendHeight_eq hg.bound hx

/-- Keep exactly the selected heights on U. The global bound is
`extendHeight_lipschitz`, with the very same L. -/
theorem LipschitzSelection.extend (hg : LipschitzSelection J V U L g) :
    LipschitzSelection J V U L (extendHeight U L g) :=
  ⟨fun x hx => by rw [hg.extend_eq hx]; exact hg.occupied x hx,
    fun x _ y _ => extendHeight_lipschitz U L g x y⟩

/-- The dimensional Lipschitz constant of the selected faces. -/
def graphLip (d k : ℕ) : ℕ :=
  selectionLip d (heightLimit d k (patchUpper d k)) (scoreLimit d k (patchUpper d k))

/-- A graph over the entire base lattice, retaining the density, the
parallel faces and their common source in the stopping ball. -/
theorem Stop.extended_selection {k : ℕ} {A Z : Chain d (k+1) (ZMod 2)} {ε : ℝ}
    {a b : Fin d → ℤ} {R u : ℕ} (hs : Stop A ε b R Z) (ha : boundary A = 0)
    (he : ε ≤ patchThreshold d k) (hx : a ∈ cornerSet A Z) (hu : 5 ≤ u) (hle : u ≤ R) :
    ∃ (J : Fin (k+1) ↪o Fin d) (U : Finset (Fin (k+1) → ℤ))
      (g : (Fin (k+1) → ℤ) → Height J),
      GridLipschitz (graphLip d k) g ∧
      selectionLower d k * (u:ℝ)^(k+1) ≤ (U.card : ℝ) ∧
      (LipschitzSelection J (inBall a u A) U (graphLip d k) g ∨
       LipschitzSelection J (inBall a u Z) U (graphLip d k) g) := by
  obtain ⟨J,U,f,hc,hf⟩ := hs.lipschitz_selection ha he hx hu hle
  exact ⟨J,U,extendHeight U (graphLip d k) f,extendHeight_lipschitz _ _ _,hc,
    hf.imp LipschitzSelection.extend LipschitzSelection.extend⟩

end FIFN.Young
