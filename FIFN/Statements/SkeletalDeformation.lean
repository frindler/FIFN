module

public import FIFN.Definitions.Mesh

/-! # The fixed-mesh skeletal deformation challenge -/
@[expose] public section
noncomputable section
open scoped NNReal ENNReal Classical
open Set Metric
namespace FIFN
open Euclidean

/-- The current and its boundary lie on consecutive skeleta of the prescribed grid. -/
def Challenge.skeletalDeformation : Prop :=
  ∀ d k : ℕ,
    ∃ γ : ℝ≥0, 0 < γ ∧ ∀ (R : Functional d (k+1)) (ε : ℝ≥0), 0 < ε →
    normal R → integral (bdry R) →
    ∃ (P Q : Functional d (k+1)) (X : Functional d (k+2)),
      normal P ∧ integral (bdry P) ∧ integral Q ∧ normal X ∧ R = P + Q + bdry X ∧
      support P ⊆ meshSkeleton ε (k+1) ∧ support (bdry P) ⊆ meshSkeleton ε k ∧
      Euclidean.mass P ≤ γ*(Euclidean.mass R + ε*Euclidean.mass (bdry R)) ∧ Euclidean.mass Q ≤ (γ:ℝ≥0∞)*ε*Euclidean.mass (bdry R) ∧
      Euclidean.mass (bdry P) ≤ γ*Euclidean.mass (bdry R) ∧ Euclidean.mass X ≤ (γ:ℝ≥0∞)*ε*Euclidean.mass R ∧
      support P ∪ support Q ∪ support X ⊆ cthickening (d*(ε:ℝ)) (support R)

end FIFN
