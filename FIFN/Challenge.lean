module

public import FIFN.Definitions.Currents

open scoped NNReal ENNReal
open FIFN.Euclidean

/-- Theorem 1.1. For integral boundaries in Euclidean space, the integral filling norm
is bounded by a dimensional constant times the normal filling norm. Both infima use
compactly supported currents. -/
public theorem FIFN.Unconditional.theorem1_1 :
    ∀ d k : ℕ, k ≤ d →
      ∃ C : ℝ≥0, 0 < C ∧
        ∀ T : Functional d k, integralBoundary T →
          fillingNorm integral T ≤ (C : ℝ≥0∞) * fillingNorm normal T := by
  sorry
