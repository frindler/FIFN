module
public import FIFN.Proofs.Deformation.UnitBoxRegularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Averaging the radial Jacobian against chart area

In degree strictly below the ambient dimension the inverse-distance kernel
is locally integrable. Averaging in the centre controls the sum over all
charts, even when a single parametrization has unbounded multiplicity.
-/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal NNReal Topology
open Set Filter MeasureTheory
namespace FIFN.Euclidean

def radialMoment {d} (k : ℕ) (K : ℝ≥0) (z : E d) : ℝ := (1+(K:ℝ)/‖z‖)^k

private theorem radialMoment_pos {d} (k) (K) (z : E d) : 0 ≤ radialMoment k K z := by
  unfold radialMoment; positivity

theorem integrated_radialMoment {d k} (hk : k < d) (K : ℝ≥0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ y : E d,
      ∫⁻ a in Metric.ball (0:E d) (1/2), ENNReal.ofReal (radialMoment k K (y-a)) ≤ C := by
  let ρ := radialMoment (d := d) k K
  have hm : Measurable ρ := by unfold ρ radialMoment; fun_prop
  let B := (1+(K:ℝ))^k
  let S := Metric.ball (0:E d) 1
  let U := Metric.ball (0:E d) (1/2)
  have hsmall : IntegrableOn ρ S := by
    apply integrableOn_ball_of_norm_le_rpow (C := B) (α := (k:ℝ))
      (by rw [finrank_euclideanSpace_fin]; omega) (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hk) _ hm.aestronglyMeasurable
    let : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
    have hn : ∀ᵐ z ∂(volume : Measure (E d)), z ≠ 0 := by
      apply ae_iff.mpr; simp
    filter_upwards [ae_restrict_of_ae hn,ae_restrict_mem (μ := volume) Metric.isOpen_ball.measurableSet] with z hz hS
    have hpos := norm_pos_iff.mpr hz
    have hlt : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hS
    rw [Real.norm_of_nonneg (radialMoment_pos ..),Real.rpow_neg (norm_nonneg _),Real.rpow_natCast]
    change (1+(K:ℝ)/‖z‖)^k ≤ _ * _
    rw [←div_eq_mul_inv,←div_pow]
    exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hpos).mpr (by field_simp; linarith)) _
  let W (z : E d) := ENNReal.ofReal (S.indicator ρ z)
  have hw : Measurable W := ENNReal.measurable_ofReal.comp (hm.indicator Metric.isOpen_ball.measurableSet)
  have hW : (∫⁻ z, W z) ≠ ⊤ := by
    have h := hsmall.integrable_indicator Metric.isOpen_ball.measurableSet
    exact ne_top_of_le_ne_top h.2.ne (lintegral_mono fun x => by rw [←ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _))
  refine ⟨(∫⁻ z, W z) + ENNReal.ofReal B * volume U,ENNReal.add_ne_top.mpr
    ⟨hW,ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ball_lt_top.ne)⟩,?_⟩
  intro y
  have htr : Measurable (fun a : E d => W (y-a)) := hw.comp (measurable_const.sub measurable_id)
  calc
    _ ≤ ∫⁻ a in U, W (y-a) + ENNReal.ofReal B := by
      apply lintegral_mono
      intro a
      by_cases h : y-a ∈ S
      · simp [W,h,ρ]
      · have hd : 1 ≤ ‖y-a‖ := by simpa [S,Metric.mem_ball] using h
        apply le_add_of_le_right
        apply ENNReal.ofReal_le_ofReal
        exact pow_le_pow_left₀ (by positivity) (add_le_add_right (div_le_self K.coe_nonneg hd) _) _
    _ = (∫⁻ a in U, W (y-a)) + ENNReal.ofReal B * volume U := by
      rw [lintegral_add_left htr,lintegral_const,Measure.restrict_apply_univ]
    _ ≤ (∫⁻ a, W (y-a)) + ENNReal.ofReal B * volume U := add_le_add (setLIntegral_le_lintegral _ _) le_rfl
    _ = _ := by rw [(volume.measurePreserving_sub_left y).lintegral_comp hw]

namespace ChartFamily

/-- Integrated chart areas after multiplication by the radial distortion form a
summable sequence for almost every centre. -/
theorem ae_radial_chart_moment_map {d a k} (hk : k < d) (p : ChartFamily a k) (K : ℝ≥0)
    (g : ℕ → E k → E d) (hg : ∀ i, Measurable (g i)) :
    ∀ᵐ a ∂volume.restrict (Metric.ball (0:E d) (1/2)),
      (∀ i, Integrable (fun x => radialMoment k K (g i x-a)*paramArea (p.chart i) (p.weight i) x)) ∧
      Summable (fun i => ∫ x, radialMoment k K (g i x-a)*paramArea (p.chart i) (p.weight i) x) := by
  let μ := volume.restrict (Metric.ball (0:E d) (1/2))
  obtain ⟨C,hC,hbound⟩ := integrated_radialMoment hk K
  let w i := paramArea (p.chart i) (p.weight i)
  have hw i x : 0 ≤ w i x := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  let v i := (p.area_integrable i).1.mk (w i)
  have hv i : w i =ᵐ[volume] v i := (p.area_integrable i).1.ae_eq_mk
  let F (i : ℕ) (a : E d) (x : E k) := ENNReal.ofReal (radialMoment k K (g i x-a)) * ENNReal.ofReal (v i x)
  have hF i : Measurable (Function.uncurry (F i)) := by
    have hρ : Measurable (radialMoment (d := d) k K) := by unfold radialMoment; fun_prop
    exact (ENNReal.measurable_ofReal.comp (hρ.comp (((hg i).comp measurable_snd).sub measurable_fst))).mul
      (ENNReal.measurable_ofReal.comp (((p.area_integrable i).1.measurable_mk).comp measurable_snd))
  have he i : ∫⁻ x, ENNReal.ofReal (v i x) = ENNReal.ofReal (∫ x, w i x) := by
    rw [ofReal_integral_eq_lintegral_ofReal (p.area_integrable i) (Eventually.of_forall (hw i))]
    apply lintegral_congr_ae
    filter_upwards [hv i] with x hx; exact congrArg ENNReal.ofReal hx.symm
  have hI i : (∫⁻ a, ∫⁻ x, F i a x ∂volume ∂μ) ≤ C*ENNReal.ofReal (∫ x, w i x) := by
    have hmv : Measurable (fun x => ENNReal.ofReal (v i x)) := ENNReal.measurable_ofReal.comp (p.area_integrable i).1.measurable_mk
    rw [lintegral_lintegral_swap (hF i).aemeasurable,←he,←lintegral_const_mul C hmv]
    refine lintegral_mono fun x => ?_
    rw [show (∫⁻ a, F i a x ∂μ) = _ from lintegral_mul_const _ (by
      apply ENNReal.measurable_ofReal.comp
      exact ((show Measurable (radialMoment (d := d) k K) by unfold radialMoment; fun_prop).comp (measurable_const.sub measurable_id)))]
    exact mul_le_mul_left (hbound _) _
  have hm i : Measurable (fun a => ∫⁻ x, F i a x) := (hF i).lintegral_prod_right
  have hsum : (∫⁻ a, ∑' i, ∫⁻ x, F i a x ∂volume ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum fun i => (hm i).aemeasurable]
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hC p.area_summable.tsum_ofReal_lt_top.ne)
    rw [←ENNReal.tsum_mul_left]; exact ENNReal.tsum_le_tsum hI
  filter_upwards [ae_lt_top (Measurable.tsum hm) hsum] with a ha
  let density i x := radialMoment k K (g i x-a)*w i x
  have hg i : AEStronglyMeasurable (density i) volume := by
    have hρ : Measurable (radialMoment (d := d) k K) := by unfold radialMoment; fun_prop
    exact (hρ.comp ((hg i).sub measurable_const)).aestronglyMeasurable.mul (p.area_integrable i).1
  have hnorm i : (fun x => ‖density i x‖ₑ) =ᵐ[volume] F i a := by
    filter_upwards [hv i] with x hx
    simp only [density,F,←hx,←ofReal_norm,Real.norm_of_nonneg (mul_nonneg (radialMoment_pos ..) (hw i x)),ENNReal.ofReal_mul (radialMoment_pos ..)]
  have hfin i : (∫⁻ x, F i a x) ≠ ⊤ := ((ENNReal.le_tsum i).trans_lt ha).ne
  have hi i : Integrable (density i) := ⟨hg i,by rw [hasFiniteIntegral_iff_enorm,lintegral_congr_ae (hnorm i)]; exact (hfin i).lt_top⟩
  refine ⟨hi,(ENNReal.summable_toReal ha.ne).congr fun i => ?_⟩
  rw [←lintegral_congr_ae (hnorm i),←integral_norm_eq_lintegral_enorm (hi i).1]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => Real.norm_of_nonneg (mul_nonneg (radialMoment_pos ..) (hw i x))

theorem ae_radial_chart_moment {d k} (hk : k < d) (p : ChartFamily d k) (K : ℝ≥0) :
    ∀ᵐ a ∂volume.restrict (Metric.ball (0:E d) (1/2)),
      (∀ i, Integrable (fun x => radialMoment k K (p.chart i x-a)*paramArea (p.chart i) (p.weight i) x)) ∧
      Summable (fun i => ∫ x, radialMoment k K (p.chart i x-a)*paramArea (p.chart i) (p.weight i) x) :=
  p.ae_radial_chart_moment_map hk K p.chart (fun i => (p.lipschitz i).choose_spec.continuous.measurable)

end ChartFamily
end FIFN.Euclidean
