module

public import FIFN.Definitions.Cubical
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
namespace FIFN

/-- Young, Theorem 1.2, specialized to positive-dimensional cycles and modulus two.
Every nonzero coefficient in a mod-two chain has mass one. -/
def Challenge.youngCellularTwo : Prop :=
  ∀ d k : ℕ, k+1 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ A : Chain d (k+1) (ZMod 2),
    boundary A = 0 → ∃ Z : Chain d (k+1) ℤ, boundary Z = 0 ∧
      mapCoeff (Int.castAddHom (ZMod 2)) Z = A ∧ mass 1 Z ≤ C * A.support.card

end FIFN
