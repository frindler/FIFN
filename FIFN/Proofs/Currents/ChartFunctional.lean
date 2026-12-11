module

public import FIFN.Proofs.Currents.ParametricMass
public import FIFN.Proofs.Currents.RectifiableProjection

/-! # The current defined by an absolutely summable family of parametrizations -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
open MeasureTheory Filter
namespace FIFN.Euclidean

structure ChartFamily (d k : ℕ) where
  chart : ℕ → E k → E d
  weight : ℕ → E k → ℤ
  lipschitz : ∀ n, ∃ L, LipschitzWith L (chart n)
  weight_integrable : ∀ n, Integrable fun x => (weight n x : ℝ)
  area_integrable : ∀ n, Integrable (paramArea (chart n) (weight n))
  area_summable : Summable fun n => ∫ x, paramArea (chart n) (weight n) x

namespace ChartFamily

def integrand {d k} (p : ChartFamily d k) (ω : Test d k) (i : ℕ) (x : E k) : ℝ :=
  (p.weight i x : ℝ) * ω.val (p.chart i x) (frame (p.chart i) x)

theorem integrand_bound {d k} (p : ChartFamily d k) (ω : Test d k) : ∃ C : ℝ, 0≤C ∧
    ∀ i x, |p.integrand ω i x| ≤ C * paramArea (p.chart i) (p.weight i) x := by
  obtain ⟨D,hD,hb⟩ := exists_frame_area_bound d k
  obtain ⟨B,hB⟩ := ω.property.2.exists_bound_of_continuous ω.property.1.continuous
  refine ⟨D*B,mul_nonneg hD ((norm_nonneg _).trans (hB 0)),?_⟩
  intro i x
  have h := (hb (ω.val (p.chart i x)) (p.chart i) x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hB _) hD) (Real.sqrt_nonneg _))
  rw [integrand,abs_mul,paramArea]
  calc
    _ ≤ |(p.weight i x : ℝ)| * (D*B*jacobian (p.chart i) x) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring

theorem integrand_integrable {d k} (p : ChartFamily d k) (ω : Test d k) (i) :
    Integrable (p.integrand ω i) := by
  obtain ⟨C,_,hC⟩ := p.integrand_bound ω
  apply ((p.area_integrable i).const_mul C).mono' _ (Eventually.of_forall (hC i))
  have hw : Continuous (fun q : E d × (Fin k → E d) => ω.val q.1 q.2) :=
    covector_eval_continuous.comp ((ω.property.1.continuous.comp continuous_fst).prodMk continuous_snd)
  exact (p.weight_integrable i).1.mul ((hw.measurable.comp
    ((p.lipschitz i).choose_spec.continuous.measurable.prodMk (measurable_frame _))).aestronglyMeasurable)

theorem integrand_norm_summable {d k} (p : ChartFamily d k) (ω : Test d k) :
    Summable (fun i => ∫ x, |p.integrand ω i x|) := by
  obtain ⟨C,_,hC⟩ := p.integrand_bound ω
  apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _) _ (p.area_summable.mul_left C)
  intro i
  rw [←integral_const_mul]
  exact integral_mono (p.integrand_integrable ω i).abs ((p.area_integrable i).const_mul C) (hC i)

theorem integrand_summable {d k} (p : ChartFamily d k) (ω : Test d k) :
    Summable (fun i => ∫ x, p.integrand ω i x) :=
  (p.integrand_norm_summable ω).of_norm_bounded fun _ => norm_integral_le_integral_norm _

def current {d k} (p : ChartFamily d k) : Functional d k where
  toFun ω := ∑' i, ∫ x, p.integrand ω i x
  map_add' ω η := by
    rw [←(p.integrand_summable ω).tsum_add (p.integrand_summable η)]
    apply tsum_congr; intro i
    rw [←MeasureTheory.integral_add (p.integrand_integrable ω i) (p.integrand_integrable η i)]
    apply integral_congr_ae; exact Eventually.of_forall fun x => mul_add _ _ _
  map_smul' c ω := by
    change _ = c * _
    rw [←tsum_mul_left]
    apply tsum_congr; intro i
    rw [←integral_const_mul]
    apply integral_congr_ae; exact Eventually.of_forall fun x => mul_left_comm _ _ _

theorem rectifiable_current {d k} (p : ChartFamily d k) : integerRectifiable p.current :=
  ⟨p.chart,p.weight,p.lipschitz,p.weight_integrable,p.area_integrable,p.area_summable,
    fun ω => (p.integrand_summable ω).hasSum⟩

end ChartFamily

theorem exists_chartFamily {d k} {T : Functional d k} (hT : integerRectifiable T) :
    ∃ p : ChartFamily d k, p.current = T := by
  obtain ⟨f,θ,hL,hθ,hA,hs,ht⟩ := hT
  refine ⟨⟨f,θ,hL,hθ,hA,hs⟩,?_⟩
  ext ω; exact (ht ω).tsum_eq

end FIFN.Euclidean
