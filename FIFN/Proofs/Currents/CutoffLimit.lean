module

public import FIFN.Proofs.Currents.IntegerDensity
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # Localization of integrals and absolutely summable series using powers of a cutoff -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical Topology
open MeasureTheory Set Filter
namespace FIFN.Euclidean

theorem integral_cutoff_pow_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F p : X → ℝ} (hF : Integrable F μ) (hp : Measurable p) (hr : ∀ x, p x ∈ Icc 0 1) :
    Tendsto (fun n : ℕ => ∫ x, F x * p x^(n+1) ∂μ) atTop
      (𝓝 (∫ x, (if p x = 1 then F x else 0) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => |F x|)
    (fun n => hF.1.mul (hp.pow_const _).aestronglyMeasurable) hF.abs
  · intro n
    apply Eventually.of_forall
    intro x
    change ‖F x * p x^(n+1)‖ ≤ |F x|
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (hr x).1 _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (hr x).1 (hr x).2)
  · apply Eventually.of_forall
    intro x
    by_cases hx : p x=1
    · simp [hx]
    · have H := (tendsto_pow_atTop_nhds_zero_of_lt_one (hr x).1 (lt_of_le_of_ne (hr x).2 hx)).mul_const (p x)
      simpa [hx,pow_succ] using H.const_mul (F x)

theorem series_cutoff_pow_limit {ι X : Type*} [Countable ι] [MeasurableSpace X] {μ : Measure X}
    {F p : ι → X → ℝ} (hF : ∀ i, Integrable (F i) μ)
    (hs : Summable (fun i => ∫ x, |F i x| ∂μ))
    (hp : ∀ i, Measurable (p i)) (hr : ∀ i x, p i x ∈ Icc 0 1) :
    Tendsto (fun n : ℕ => ∑' i, ∫ x, F i x * p i x^(n+1) ∂μ) atTop
      (𝓝 (∑' i, ∫ x, (if p i x = 1 then F i x else 0) ∂μ)) := by
  apply tendsto_tsum_of_dominated_convergence hs (fun i => integral_cutoff_pow_limit (hF i) (hp i) (hr i))
  apply Eventually.of_forall
  intro n i
  apply (norm_integral_le_integral_norm _).trans
  have H := (integral_mul_bounded (hF i) ((hp i).pow_const (n+1)).aestronglyMeasurable
    (C := 1) (fun x => by
      rw [abs_of_nonneg (pow_nonneg (hr i x).1 _)]
      exact pow_le_one₀ (hr i x).1 (hr i x).2)).2
  simpa only [one_mul,Real.norm_eq_abs] using H

end FIFN.Euclidean
