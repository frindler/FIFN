module

public import FIFN.Definitions.CoarseningHomotopy
public import FIFN.Definitions.FlatChains
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Numbered results of Normal and Integral Filling Norms

L. Gennaioli, L. Marinucci, F. Rindler and H. Turnbull, [arXiv:2612.18885v1](https://arxiv.org/abs/2612.18885v1).
The numbering follows the preprint and omits the applications (Corollaries 1.6–1.8).
Constants are quantified before the chains and scales. -/

@[expose] public section
noncomputable section
open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open MeasureTheory

namespace FIFN.Challenge

open FIFN.Euclidean

/-- Theorem 1.1. Integral and normal filling norms of integral boundaries. -/
def theorem1_1 : Prop :=
  ∀ d k : ℕ, k ≤ d → ∃ C : ℝ≥0, 0 < C ∧ ∀ T : Functional d k, integralBoundary T →
    fillingNorm integral T ≤ (C : ℝ≥0∞) * fillingNorm normal T

/-- Corollary 1.2. Inhomogeneous flat norms on integral currents. -/
def corollary1_2 : Prop :=
  ∀ d k : ℕ, k ≤ d → ∃ C : ℝ≥0, 0 < C ∧ ∀ T : Functional d k, integral T →
    flatNorm integral T ≤ (C : ℝ≥0∞) * flatNorm normal T

/-- Corollary 1.3. Integral flat chains form a closed subset of the normal flat completion. -/
def corollary1_3 : Prop :=
  ∀ d k : ℕ, k ≤ d → IsClosed (Set.range (flatChainInclusion d k))

/-- Theorem 1.4. A uniformly mass-controlled integral cubical filling. -/
def theorem1_4 : Prop :=
  ∀ d k : ℕ, k ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ (T : Chain d k ℤ) (R : Chain d (k+1) ℝ),
    boundary R = castInt T → ∃ S : Chain d (k+1) ℤ,
      boundary S = T ∧ FIFN.mass 1 S ≤ C * FIFN.mass 1 R

/-- Theorem 1.5. Real cycle lifts of circle-valued cycles. -/
def theorem1_5 : Prop :=
  ∀ d k : ℕ, k ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ R : Chain d (k+1) Circle, boundary R = 0 → closedLift C R

/-- Lemma 2.1. Scaled cubical boundary mass estimate, for any normed abelian group. -/
def lemma2_1.{u} : Prop :=
  ∀ (d k : ℕ) (G : Type u) [NormedAddCommGroup G] (h : ℝ), 0 < h →
    ∀ R : Chain d (k+1) G, h * FIFN.mass h (boundary R) ≤ 2 * (k+1 : ℝ) * FIFN.mass h R

/-- Proposition 2.2. The non-branching lifting theorem, including two-torsion. -/
def proposition2_2 : Prop :=
  ∀ d k : ℕ, k ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ R : Chain d (k+1) Circle,
    boundary R = 0 → nonBranching R → closedLift C R

/-- Lemma 2.3. Vanishing of the branching defect characterizes non-branching. -/
def lemma2_3 : Prop :=
  ∀ (d k : ℕ) (R : Chain d (k+1) Circle), boundary R = 0 →
    (∀ F, 0 ≤ beta R F ∧ (beta R F = 0 ↔ (incident R F).card = 0 ∨ (incident R F).card = 2)) ∧
    (branching 1 R = 0 ↔ nonBranching R)

/-- Lemma 2.4. Bound on total branching by the V-mass. -/
def lemma2_4 : Prop :=
  ∀ (d k : ℕ) (h : ℝ), 0 < h → ∀ R : Chain d (k+1) Circle, boundary R = 0 →
    h * branching h R ≤ (k+1 : ℝ) * weightedMass (fun x => V ‖x‖) h R

/-- Proposition 3.1. Closed lifting up to the subgroup of order two. -/
def proposition3_1 : Prop :=
  ∀ d k : ℕ, k ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ R : Chain d (k+1) Circle, boundary R = 0 →
    ∃ Z : Chain d (k+1) ℝ, halfResidue (R - modOne Z) ∧ boundary Z = 0 ∧
      FIFN.mass 1 Z ≤ C * FIFN.mass 1 R

/-- Lemma 3.2. Averaged additive defect of the half-integral rounding. -/
def lemma3_2 : Prop :=
  ∀ (m : ℕ) (x : Fin m → Circle),
    4 * (∫ s in (1/8 : ℝ)..(3/8), |(∑ i, roundAt s (x i)) - roundAt s (∑ i, x i)|) ≤
      8 * ((∑ i, V ‖x i‖) - V ‖∑ i, x i‖)

/-- Lemma 3.3. Facewise and summed estimates for the boundary of the rounding. -/
def lemma3_3 : Prop :=
  ∀ (d k : ℕ) (h : ℝ), 0 < h → ∀ R : Chain d (k+1) Circle, boundary R = 0 →
    (∀ F, 4 * (∫ s in (1/8 : ℝ)..(3/8), |boundary (rounded s R) F|) ≤ 16 * beta R F) ∧
    4 * (∫ s in (1/8 : ℝ)..(3/8), FIFN.mass h (boundary (rounded s R))) ≤ 16 * branching h R

/-- Lemma 3.4. The mean volume of the image of a single cube equals its volume. -/
def lemma3_4 : Prop :=
  ∀ (d k j : ℕ) (Q : Cube d (k+1)),
    average (fun δ : Shift d =>
      FIFN.mass (2^(j+1)) (coarsen δ (Finsupp.single Q (1 : ℝ)))) = (2^j : ℝ)^(k+1)

/-- Lemma 3.5. Mass of the coordinate homotopy at mesh `2^j`. -/
def lemma3_5 : Prop :=
  ∀ (d k j : ℕ) (δ : Shift d) (T : Chain d k ℝ),
    FIFN.mass (2^j) (coarseningHomotopy δ T) ≤
      (d : ℝ) * 2^k * 2^j * FIFN.mass (2^j) T

/-- Proposition 3.6. The factor in front of branching on both sides is the fine mesh. -/
def proposition3_6 : Prop :=
  ∀ (d k j : ℕ) (R : Chain d (k+1) Circle), boundary R = 0 →
    (2^j : ℝ) * branching (2^j) R ≤
      average (fun δ : Shift d => (2^j : ℝ) * branching (2^(j+1)) (coarsen δ R)) +
      (k+1 : ℝ) * (weightedMass (fun x => V ‖x‖) (2^j) R -
        average (fun δ : Shift d => weightedMass (fun x => V ‖x‖) (2^(j+1)) (coarsen δ R)))

/-- Proposition 4.1. Deformation on the standard mesh with integral error and four mass bounds.
Integral and normal currents here have compact support, as in Federer's deformation
theorem for finite polyhedral chains. The grid is held fixed. -/
def proposition4_1 : Prop :=
  ∀ d k : ℕ, k ≤ d → ∃ γ : ℝ≥0, 0 < γ ∧ ∀ (R : Functional d (k+1)) (ε : ℝ≥0),
    0 < ε → normal R → integral (bdry R) →
    ∃ (P : Chain d (k+1) ℝ) (P' Q : Functional d (k+1)) (X : Functional d (k+2)),
      represents ε P P' ∧ integral Q ∧ normal X ∧ R = P' + Q + bdry X ∧
      Euclidean.mass P' ≤ γ * (Euclidean.mass R + ε * Euclidean.mass (bdry R)) ∧
      Euclidean.mass Q ≤ (γ : ℝ≥0∞) * ε * Euclidean.mass (bdry R) ∧
      Euclidean.mass (bdry P') ≤ γ * Euclidean.mass (bdry R) ∧
      Euclidean.mass X ≤ (γ : ℝ≥0∞) * ε * Euclidean.mass R

end FIFN.Challenge
