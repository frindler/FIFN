module

public import FIFN.Definitions.Currents

/-! # Special cases of Proposition 4.1 and projection estimates -/
@[expose] public section
noncomputable section
open scoped ENNReal NNReal
namespace FIFN
open FIFN.Euclidean

/-- The conclusions of Proposition 4.1 with support control for a specified current and mesh. -/
def Challenge.deformationAt {d k : ℕ} (γ ε : ℝ≥0) (R : Functional d (k+1)) : Prop :=
  ∃ (P : Chain d (k+1) ℝ) (P' Q : Functional d (k+1)) (X : Functional d (k+2)),
    represents ε P P' ∧ integral Q ∧ normal X ∧ R = P' + Q + bdry X ∧
    Euclidean.mass P' ≤ γ * (Euclidean.mass R + ε * Euclidean.mass (bdry R)) ∧
    Euclidean.mass Q ≤ (γ : ℝ≥0∞) * ε * Euclidean.mass (bdry R) ∧
    Euclidean.mass (bdry P') ≤ γ * Euclidean.mass (bdry R) ∧
    Euclidean.mass X ≤ (γ : ℝ≥0∞) * ε * Euclidean.mass R ∧
    support P' ∪ support Q ∪ support X ⊆ Metric.cthickening (2*d*(ε:ℝ)) (support R)

/-- The fixed-grid deformation with the additional support estimate. -/
def Challenge.deformationWithSupport : Prop :=
  ∀ d k : ℕ, k ≤ d → ∃ γ : ℝ≥0, 0 < γ ∧ ∀ (R : Functional d (k+1)) (ε : ℝ≥0),
    0 < ε → normal R → integral (bdry R) → Challenge.deformationAt γ ε R

/-- The fixed-grid conclusion on the real line, with constant one. -/
def Challenge.deformationOnLine : Prop :=
  ∀ (k : ℕ) (R : Functional 1 (k+1)) (ε : ℝ≥0), 0 < ε → normal R →
    integral (bdry R) → Challenge.deformationAt 1 ε R

/-- The fixed-grid conclusion for a current supported in a ball of mesh radius. -/
def Challenge.deformationInBall : Prop :=
  ∀ (d k : ℕ) (ε : ℝ≥0), 0 < ε → ∀ R : Functional d (k+1), normal R →
    integral (bdry R) → ∀ a : E d, support R ⊆ Metric.closedBall a ε →
    Challenge.deformationAt 2 ε R

open MeasureTheory in
/-- In a face of side two, one center in the ball of radius one half controls
both singular integrals, even for measures that charge points. -/
def Challenge.projectionCenterEstimate : Prop :=
  ∀ d q p : ℕ, q < d → p < d → ∃ C : ℝ≥0,
    ∀ (μ ν : Measure (E d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      let F : Set (E d) := {x | ∀ i, |x i| ≤ 1}
      ∃ a ∈ Metric.ball (0 : E d) (1/2),
        (∫⁻ x in F, (‖a-x‖ₑ ^ q)⁻¹ ∂μ) ≤ (C : ℝ≥0∞) * μ F ∧
        (∫⁻ x in F, (‖a-x‖ₑ ^ p)⁻¹ ∂ν) ≤ (C : ℝ≥0∞) * ν F

/-- A relative cycle of positive degree strictly below the dimension of the
cube can be moved to its frontier, with its prescribed boundary unchanged. -/
def Challenge.relativeFaceDeformation : Prop :=
  ∀ d k : ℕ, k+1 < d → ∃ C : ℝ≥0, ∀ T : Functional d (k+1),
    let F : Set (E d) := {x | ∀ i, |x i| ≤ 1}
    normal T → support T ⊆ F → support (bdry T) ⊆ frontier F →
    ∃ (U : Functional d (k+1)) (X : Functional d (k+2)), normal U ∧ normal X ∧
      support U ⊆ frontier F ∧ support X ⊆ F ∧ bdry U = bdry T ∧ T = U + bdry X ∧
      Euclidean.mass U ≤ C*Euclidean.mass T ∧ Euclidean.mass X ≤ C*Euclidean.mass T

/-- A one-dimensional normal current with integral endpoints admits a
deformation to the frontier with an integral error inside the same cube. -/
def Challenge.faceDeformationIntegralEndpoints : Prop :=
  ∀ d : ℕ, 1 < d → ∃ C : ℝ≥0, ∀ T : Functional d 1,
    let F : Set (E d) := {x | ∀ i, |x i| ≤ 1}
    normal T → integral (bdry T) → support T ⊆ F →
    ∃ (U Q : Functional d 1) (X : Functional d 2), normal U ∧ integral (bdry U) ∧ integral Q ∧ normal X ∧
      support U ⊆ frontier F ∧ support Q ⊆ F ∧ support X ⊆ F ∧ T = U + Q + bdry X ∧
      Euclidean.mass U ≤ C*Euclidean.mass T ∧ Euclidean.mass (bdry U) ≤ C*Euclidean.mass (bdry T) ∧
      Euclidean.mass Q ≤ C*Euclidean.mass (bdry T) ∧ Euclidean.mass X ≤ C*Euclidean.mass T

end FIFN
