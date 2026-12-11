module

public import FIFN.Proofs.Currents.ProjectedJacobian
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! # Absolutely summable integer multiplicities -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open MeasureTheory Set Filter
namespace FIFN.Euclidean

theorem integral_mul_bounded {X} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Integrable (fun x => f x*g x) μ ∧
      (∫ x, |f x*g x| ∂μ) ≤ C*(∫ x, |f x| ∂μ) := by
  have h : ∀ x, ‖f x*g x‖ ≤ C*|f x| := fun x => by
    rw [Real.norm_eq_abs,abs_mul,mul_comm C]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
  have hi := (hf.abs.const_mul C).mono' (hf.1.mul hg) (Eventually.of_forall h)
  refine ⟨hi,?_⟩
  rw [←MeasureTheory.integral_const_mul]
  exact integral_mono hi.abs (hf.abs.const_mul C) h

/-- An absolutely convergent series in L¹ of integer multiplicities is integer almost everywhere.
The last clause allows bounded measurable test functions. -/
theorem sum_integer_densities {ι X : Type*} [Countable ι] [MeasurableSpace X] {μ : Measure X}
    (a : ι → X → ℤ) (hi : ∀ i, Integrable (fun x => (a i x : ℝ)) μ)
    (hs : Summable (fun i => ∫ x, |(a i x : ℝ)| ∂μ)) :
    ∃ b : X → ℤ, Integrable (fun x => (b x : ℝ)) μ ∧
      (∫ x, |(b x : ℝ)| ∂μ) ≤ ∑' i, ∫ x, |(a i x : ℝ)| ∂μ ∧
      ∀ (g : X → ℝ), AEStronglyMeasurable g μ → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
        HasSum (fun i => ∫ x, (a i x : ℝ)*g x ∂μ) (∫ x, (b x : ℝ)*g x ∂μ) := by
  let F (i : ι) := (hi i).toL1 (fun x => (a i x : ℝ))
  have hn (i : ι) : ‖F i‖ = ∫ x, |(a i x : ℝ)| ∂μ := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [(hi i).coeFn_toL1] with x hx using congrArg abs hx
  have hsum : Summable (fun i => ‖F i‖) := by simpa only [hn] using hs
  let S := ∑' i, F i
  have hp : ∀ᵐ x ∂μ, HasSum (fun i => (a i x : ℝ)) (S x) := by
    filter_upwards [Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hsum),
      ae_all_iff.mpr (fun i => (hi i).coeFn_toL1)] with x hx he
    exact hx.congr_fun (fun i => (he i).symm)
  let b (x : X) : ℤ := ⌊S x⌋
  have hb : (fun x => (b x : ℝ)) =ᵐ[μ] (fun x => S x) := by
    filter_upwards [hp] with x hx
    have hv : S x ∈ Set.range (Int.cast : ℤ → ℝ) :=
      Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto hx (Eventually.of_forall
        (fun s : Finset ι => ⟨∑ i ∈ s, a i x,by simp⟩))
    obtain ⟨m,hm⟩ := hv
    simp [b,←hm]
  refine ⟨b,(L1.integrable_coeFn S).congr hb.symm,?_,?_⟩
  · calc
      _ = ‖S‖ := by rw [L1.norm_eq_integral_norm]; exact integral_congr_ae (hb.fun_comp abs)
      _ ≤ _ := by simpa only [hn] using norm_tsum_le_tsum_norm hsum
  · rintro g hg ⟨C,hC⟩
    have hpair i := integral_mul_bounded (hi i) hg hC
    have hsn : Summable (fun i => ∫ x, ‖(a i x : ℝ)*g x‖ ∂μ) :=
      (hs.mul_left C).of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun i => (hpair i).2)
    have hres := hasSum_integral_of_summable_integral_norm (fun i => (hpair i).1) hsn
    convert hres using 1
    apply integral_congr_ae
    filter_upwards [hp,hb] with x hx he
    exact he ▸ (hx.mul_right (g x)).tsum_eq.symm

end FIFN.Euclidean
