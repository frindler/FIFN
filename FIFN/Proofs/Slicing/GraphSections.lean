module

public import FIFN.Proofs.Slicing.GraphDecomposition

/-! # Integer-rectifiable currents obtained by taking sections of the graph patches -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open MeasureTheory Set Filter
namespace FIFN.Euclidean

theorem ae_summable_of_summable_integral_norm {F : ℕ → ℝ → ℝ} (hi : ∀ i, Integrable (F i))
    (hs : Summable fun i => ∫ t, ‖F i t‖) : ∀ᵐ t ∂volume, Summable fun i => F i t := by
  let v (i) := (hi i).toL1 (F i)
  have hn (i) : ‖v i‖ = ∫ t, ‖F i t‖ := by
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae ((hi i).coeFn_toL1.fun_comp norm)
  have hsn : Summable (fun i => ‖v i‖) := by simpa only [hn] using hs
  filter_upwards [Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hsn),
    ae_all_iff.mpr (fun i => (hi i).coeFn_toL1)] with t ht he
  exact (ht.congr_fun fun i => (he i).symm).summable

theorem integrable_in_timeCoordinates {k} {F : E (k+1) → ℝ} (h : Integrable F) :
    Integrable (fun p : ℝ × E k => F (spaceTime p.1 p.2)) (volume.prod volume) := by
  have H := (timeSplit_volume k).symm.integrable_comp_of_integrable h
  simpa only [Function.comp_def,timeSplit_symm_apply,Measure.volume_eq_prod] using H

theorem integral_in_timeCoordinates {k} (F : E (k+1) → ℝ) :
    (∫ p : ℝ × E k, F (spaceTime p.1 p.2) ∂volume.prod volume) = ∫ z, F z := by
  simpa only [Function.comp_def,timeSplit_symm_apply,Measure.volume_eq_prod] using (timeSplit_volume k).symm.integral_comp' F

namespace GraphPresentation
variable {d k : ℕ} {S : Functional (d+1) (k+1)}
def sectionWeight (p : GraphPresentation S) (t : ℝ) (i : ℕ) (y : E k) : ℤ := p.charts.weight i (spaceTime t y)
def sectionChart (p : GraphPresentation S) (t : ℝ) (i : ℕ) := graphSection (p.space i) t
def goodTime (p : GraphPresentation S) (t : ℝ) : Prop :=
  (∀ i, Integrable (fun y => (p.sectionWeight t i y : ℝ))) ∧
  (∀ i, Integrable (paramArea (p.sectionChart t i) (p.sectionWeight t i))) ∧
  Summable (fun i => ∫ y, paramArea (p.sectionChart t i) (p.sectionWeight t i) y)

theorem ae_goodTime (p : GraphPresentation S) : ∀ᵐ t ∂volume, p.goodTime t := by
  let a (i : ℕ) (z : ℝ × E k) := paramArea (p.charts.chart i) (p.charts.weight i) (spaceTime z.1 z.2)
  have ha i : Integrable (a i) (volume.prod volume) := integrable_in_timeCoordinates (p.charts.area_integrable i)
  have hp i z : 0 ≤ a i z := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hw i := (integrable_in_timeCoordinates (p.charts.weight_integrable i)).prod_right_ae
  let b (i : ℕ) (t : ℝ) := ∫ y, a i (t,y)
  have hb i : Integrable (b i) := (ha i).integral_prod_left
  have hbp i t : 0 ≤ b i t := integral_nonneg (fun y => hp i (t,y))
  have hsum : Summable fun i => ∫ t, ‖b i t‖ := by
    apply p.charts.area_summable.congr
    intro i
    simp only [Real.norm_of_nonneg (hbp _ _),b,←integral_prod _ (ha i)]
    exact (integral_in_timeCoordinates _).symm
  have hder i : ∀ᵐ t ∂volume, ∀ᵐ y ∂volume, DifferentiableAt ℝ (p.space i) (spaceTime t y) := by
    have H := (timeSplit_volume k).symm.quasiMeasurePreserving.ae (p.lipschitz i).choose_spec.ae_differentiableAt
    rw [Measure.volume_eq_prod] at H
    simpa only [timeSplit_symm_apply] using Measure.ae_ae_of_ae_prod H
  filter_upwards [ae_all_iff.mpr hw,ae_all_iff.mpr (fun i => (ha i).prod_right_ae),
    ae_all_iff.mpr hder,ae_summable_of_summable_integral_norm hb hsum] with t hwt hat hdt hst
  have hle i : ∀ᵐ y ∂volume, paramArea (p.sectionChart t i) (p.sectionWeight t i) y ≤ a i (t,y) := by
    filter_upwards [hdt i] with y hy
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa [sectionChart,p.isGraph] using graphSection_area_le hy
  have hi i : Integrable (paramArea (p.sectionChart t i) (p.sectionWeight t i)) := by
    apply (hat i).mono' ((hwt i).1.norm.mul (measurable_jacobian _).aestronglyMeasurable)
    filter_upwards [hle i] with y hy
    exact (Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).le.trans hy
  exact ⟨hwt,hi,hst.of_nonneg_of_le (fun i => integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    (fun i => integral_mono_ae (hi i) (hat i) (hle i))⟩

def sectionFamily (p : GraphPresentation S) (t : ℝ) (h : p.goodTime t) : ChartFamily d k :=
  ⟨p.sectionChart t,p.sectionWeight t,fun i => ⟨_,graphSection_lipschitz (p.lipschitz i).choose_spec t⟩,h.1,h.2.1,h.2.2⟩

def sectionCurrent (p : GraphPresentation S) (t : ℝ) : Functional d k :=
  if h : p.goodTime t then (p.sectionFamily t h).current else 0

theorem sectionCurrent_rectifiable (p : GraphPresentation S) (t : ℝ) : integerRectifiable (p.sectionCurrent t) := by
  unfold sectionCurrent
  split
  · exact ChartFamily.rectifiable_current _
  · exact rectifiable_of_integral integral_zero

end GraphPresentation
end FIFN.Euclidean
