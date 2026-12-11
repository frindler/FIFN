module

public import FIFN.Proofs.Slicing.SliceKernel
public import Mathlib.MeasureTheory.Covering.DensityTheorem

/-! # Differentiation of an integrable function with the one-sided time kernel -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open MeasureTheory Set Filter Metric
namespace FIFN.Euclidean

def timeKernel (n : ℕ) (t s : ℝ) := ((n:ℝ)+1)*transitionDensity (((n:ℝ)+1)*(t-s))

theorem timeKernel_continuous (n : ℕ) (t : ℝ) : Continuous (timeKernel n t) :=
  continuous_const.mul (transitionDensity_smooth.continuous.comp (continuous_const.mul (continuous_const.sub continuous_id)))

theorem timeKernel_support (n : ℕ) (t : ℝ) :
    Function.support (timeKernel n t) ⊆ Ioc (t-((n:ℝ)+1)⁻¹) t := by
  intro s hs
  let N : ℝ := (n:ℝ)+1
  have hN : 0<N := by dsimp [N]; positivity
  have hρ : transitionDensity (N*(t-s))≠0 := fun h => hs (show N*transitionDensity (N*(t-s))=0 by rw [h,mul_zero])
  have ha := lt_of_not_ge fun h => hρ (transitionDensity_zero_left h)
  have hb := lt_of_not_ge fun h => hρ (transitionDensity_zero_right h)
  have hc : t-s < N⁻¹ := by rw [←one_div,lt_div_iff₀ hN,mul_comm]; exact hb
  have ht := (mul_pos_iff_of_pos_left hN).mp ha
  exact ⟨by change t-N⁻¹<s; linarith,by linarith⟩

theorem timeKernel_integrable (n : ℕ) (t : ℝ) : Integrable (timeKernel n t) :=
  (timeKernel_continuous n t).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((timeKernel_support n t).trans Ioc_subset_Icc_self))

theorem timeKernel_integral (n : ℕ) (t : ℝ) : ∫ s, timeKernel n t s = 1 := by
  let N : ℝ := (n:ℝ)+1
  have hN : 0<N := by dsimp [N]; positivity
  have hle : t-N⁻¹≤t := sub_le_self _ (inv_nonneg.mpr hN.le)
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (t-N⁻¹) t) (fun s hs => by_contra (fun h => hs (timeKernel_support n t h))),
    ←intervalIntegral.integral_of_le hle]
  let f (s : ℝ) := -Real.smoothTransition (N*(t-s))
  have hd s : HasDerivAt f (timeKernel n t s) s := by
    have hi : HasDerivAt (fun s => N*(t-s)) (-N) s := by
      convert! (((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul N) using 1; simp
    have H := (((Real.smoothTransition.contDiff (n:=1)).differentiable_one.differentiableAt (x := N*(t-s))).hasDerivAt.comp s hi).neg
    convert! H using 1
    change N * transitionDensity _ = -(transitionDensity _ * -N); ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) ((timeKernel_continuous n t).intervalIntegrable ..)]
  simp [f,hN.ne']

theorem timeKernel_ae_limit {F : ℝ → ℝ} (hF : Integrable F) : ∀ᵐ t ∂volume,
    Tendsto (fun n : ℕ => ∫ s, timeKernel n t s * F s) atTop (𝓝 (F t)) := by
  obtain ⟨B,hB⟩ := transitionDensity_compact.exists_bound_of_continuous transitionDensity_smooth.continuous
  have hb := (norm_nonneg _).trans (hB 0)
  let N (n : ℕ) : ℝ := (n:ℝ)+1
  let r (n : ℕ) := (N n)⁻¹
  have hN n : 0<N n := by dsimp [N]; positivity
  have hr n : 0<r n := inv_pos.mpr (hN n)
  have hlim : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop),Eventually.of_forall hr⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hF.locallyIntegrable (1:ℝ)] with t ht
  have H := ht (fun _ : ℕ => t) r hlim (Eventually.of_forall fun n => mem_closedBall_self (by simp [le_of_lt (hr n)]))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (g := fun n => (2*B) * (⨍ s in closedBall t (r n), ‖F s-F t‖)) _ (by simpa using H.const_mul (2*B))
  intro n
  let b := closedBall t (r n)
  have hsubset : Function.support (timeKernel n t) ⊆ b := by
    apply (timeKernel_support n t).trans
    rw [show b=Icc (t-r n) (t+r n) from Real.closedBall_eq_Icc ..]
    intro s hs; exact ⟨hs.1.le,hs.2.trans (le_add_of_nonneg_right (hr n).le)⟩
  have hK s : |timeKernel n t s| ≤ N n*B := by
    change |N n*transitionDensity _| ≤ _
    rw [abs_mul,abs_of_pos (hN n)]
    exact mul_le_mul_of_nonneg_left (hB _) (hN n).le
  have hI : Integrable (fun s => timeKernel n t s*F s) := by
    have hi := (integral_mul_bounded hF (timeKernel_continuous n t).aestronglyMeasurable hK).1
    simpa only [mul_comm] using hi
  have hconst : Integrable (fun s => timeKernel n t s*F t) := (timeKernel_integrable n t).mul_const _
  have he : (∫ s, timeKernel n t s*F s)-F t = ∫ s, timeKernel n t s*(F s-F t) := by
    simp only [mul_sub,MeasureTheory.integral_sub hI hconst,integral_mul_const,timeKernel_integral,one_mul]
  rw [he,←setIntegral_eq_integral_of_forall_compl_eq_zero (s := b) (fun s hs => by rw [show timeKernel n t s=0 from by_contra (fun h => hs (hsubset h)),zero_mul])]
  apply (norm_integral_le_integral_norm _).trans
  have hfin : volume b ≠ ⊤ := (isCompact_closedBall t (r n)).measure_ne_top
  have hbase : IntegrableOn (fun s => ‖F s-F t‖) b := (hF.integrableOn.sub (integrableOn_const hfin)).norm
  have hM : (∫ s in b, ‖timeKernel n t s*(F s-F t)‖) ≤ ∫ s in b, (N n*B)*‖F s-F t‖ := by
    have hdiff : Integrable (fun s => timeKernel n t s*(F s-F t)) := by
      apply (hI.sub hconst).congr
      exact Eventually.of_forall fun s => (mul_sub _ _ _).symm
    apply integral_mono hdiff.norm.integrableOn (hbase.const_mul _)
    intro s; change ‖timeKernel n t s * (F s-F t)‖ ≤ _
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hK s) (norm_nonneg _)
  apply hM.trans_eq
  rw [integral_const_mul,setAverage_eq,Real.volume_real_closedBall (hr n).le]
  change (N n*B)*_ = (2*B)*((2*(N n)⁻¹)⁻¹ * _)
  field_simp; rfl

end FIFN.Euclidean
