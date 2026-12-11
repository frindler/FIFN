module

public import FIFN.Proofs.Slicing.ProductIntegration
public import FIFN.Proofs.Currents.ParametricMass
public import FIFN.Proofs.Slicing.CylinderComparison

/-! # Integer-rectifiable parametrizations of the product current -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal
open MeasureTheory Filter Set
namespace FIFN.Euclidean

def chartTimePair {d k} (ω : Test (d+1) (k+1)) (f : E k → E d) (θ : E k → ℤ)
    (p : ℝ × E k) : ℝ :=
  unitTimeWindow p.1 * ((θ p.2 : ℝ) *
    (contractedForm d k (ω.val (spaceTime p.1 (f p.2)))) (frame f p.2))

theorem chartTimePair_bound {d k} (ω : Test (d+1) (k+1)) :
    ∃ C : ℝ, 0≤C ∧ ∀ (f : E k → E d) (θ : E k → ℤ) (p : ℝ × E k),
      |chartTimePair ω f θ p| ≤ unitTimeWindow p.1 * (C * (|(θ p.2 : ℝ)| * jacobian f p.2)) := by
  obtain ⟨A,hA,hb⟩ := exists_frame_area_bound d k
  obtain ⟨B,hC⟩ := ω.property.2.exists_bound_of_continuous ω.property.1.continuous
  refine ⟨A*B,mul_nonneg hA ((norm_nonneg _).trans (hC 0)),?_⟩
  intro f θ p
  have hh := (hb (contractedForm d k (ω.val (spaceTime p.1 (f p.2)))) f p.2).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((contractedForm_bound _).trans (hC _)) hA) (Real.sqrt_nonneg _))
  by_cases ht : p.1 ∈ Ioc (0:ℝ) 1
  · simp only [chartTimePair,unitTimeWindow,indicator_of_mem ht,one_mul,abs_mul]
    calc
      _ ≤ |(θ p.2 : ℝ)| * (A*B*jacobian f p.2) := mul_le_mul_of_nonneg_left hh (abs_nonneg _)
      _ = _ := by ring
  · simp [chartTimePair,unitTimeWindow,ht]

theorem chartTimePair_integrable {d k} (ω : Test (d+1) (k+1)) {f : E k → E d} {L}
    (hf : LipschitzWith L f) (θ : E k → ℤ) (hθ : Integrable (fun x => (θ x : ℝ)))
    (hA : Integrable (fun x => |(θ x : ℝ)| * jacobian f x)) :
    Integrable (chartTimePair ω f θ) := by
  obtain ⟨C,_,hC⟩ := chartTimePair_bound ω
  have hU := unitTimeWindow_integrable.mul_prod (hA.const_mul C)
  apply hU.mono' _ (Eventually.of_forall (hC f θ))
  have hB : Continuous (fun p : ℝ × E k => contractedForm d k (ω.val (spaceTime p.1 (f p.2)))) :=
    (contractedForm d k).continuous.comp (ω.property.1.continuous.comp
      (spaceTime_smooth.continuous.comp (continuous_fst.prodMk (hf.continuous.comp continuous_snd))))
  have hw : Measurable unitTimeWindow := measurable_const.indicator measurableSet_Ioc
  have hp : Continuous (fun y : (ℝ × E k) × (Fin k → E d) =>
      contractedForm d k (ω.val (spaceTime y.1.1 (f y.1.2))) y.2) :=
    covector_eval_continuous.comp ((hB.comp continuous_fst).prodMk continuous_snd)
  exact (hw.comp measurable_fst).aestronglyMeasurable.mul
    ((hθ.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (hp.measurable.comp (measurable_id.prodMk ((measurable_frame f).comp measurable_snd))).aestronglyMeasurable)

theorem productChart_pairing {d k} (ω : Test (d+1) (k+1)) {f : E k → E d} {L}
    (hf : LipschitzWith L f) (θ : E k → ℤ) (hi : Integrable (chartTimePair ω f θ)) :
    (∫ z, (slabWeight θ z : ℝ)*ω.val (productChart f z) (frame (productChart f) z)) =
      ∫ t, ∫ x, chartTimePair ω f θ (t,x) := by
  have H := (timeSplit_volume k).integral_comp' (chartTimePair ω f θ)
  calc
    _ = ∫ z, chartTimePair ω f θ (timeSplit k z) := by
      apply integral_congr_ae
      filter_upwards [ae_spaceProj hf.ae_differentiableAt] with z hz
      rw [productChart_frame hz,timeSplit_apply,cast_slabWeight]
      change (unitTimeWindow (z 0) * _) * _ = unitTimeWindow (z 0) * (_ * _)
      rw [mul_assoc]; rfl
    _ = _ := H.trans (integral_prod _ hi)

theorem cylinder_rectifiable {d k} {T : Functional d k} (hT : mass T ≠ ⊤)
    (hr : integerRectifiable T) : integerRectifiable (cylinder T hT) := by
  obtain ⟨f,θ,hL,hθ,hA,hs,hev⟩ := hr
  have H (n) := productChart_area_ae (hL n).choose_spec (θ n)
  have eqArea (n) : (∫ z, |(slabWeight (θ n) z : ℝ)| * jacobian (productChart (f n)) z) =
      ∫ x, |(θ n x : ℝ)| * jacobian (f n) x :=
    (integral_congr_ae (H n)).trans (slabLift_integral _)
  refine ⟨fun n => productChart (f n),fun n => slabWeight (θ n),
    fun n => productChart_lipschitz (hL n).choose_spec,?_,
    fun n => (slabLift_integrable (hA n)).congr (H n).symm,?_,?_⟩
  · intro n
    simpa only [cast_slabWeight] using slabLift_integrable (hθ n)
  · simpa only [eqArea] using hs
  · intro ω
    let F (n : ℕ) := chartTimePair ω (f n) (θ n)
    have hi (n) : Integrable (F n) := chartTimePair_integrable ω (hL n).choose_spec (θ n) (hθ n) (hA n)
    obtain ⟨C,_,hb⟩ := chartTimePair_bound ω
    have hs' : Summable (fun n => ∫ t, ‖∫ x, F n (t,x)‖) := by
      apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _ (hs.mul_left C)
      intro n
      calc
        _ ≤ ∫ p, |F n p| := by
          rw [show (∫ p, |F n p|) = ∫ t, ∫ x, |F n (t,x)| from integral_prod _ (hi n).abs]
          exact integral_mono (hi n).integral_prod_left.norm (hi n).abs.integral_prod_left fun t =>
            norm_integral_le_integral_norm _
        _ ≤ ∫ p : ℝ × E k, unitTimeWindow p.1 * (C*(|(θ n p.2 : ℝ)| * jacobian (f n) p.2)) :=
          integral_mono (hi n).abs (unitTimeWindow_integrable.mul_prod ((hA n).const_mul C)) (hb _ _)
        _ = _ := by
          change (∫ p : ℝ × E k, _ ∂volume.prod volume) = _
          rw [integral_prod_mul unitTimeWindow (fun x => C*(|(θ n x : ℝ)| * jacobian (f n) x)),unitTimeWindow_integral,one_mul,integral_const_mul]
    have hsum := hasSum_integral_of_summable_integral_norm (fun n => (hi n).integral_prod_left) hs'
    have he (t : ℝ) : (∑' n, ∫ x, F n (t,x)) =
        unitTimeWindow t * T (timeTest (contractedForm d k) t ω) := by
      have Ht := ((hev (timeTest (contractedForm d k) t ω)).mul_left (unitTimeWindow t)).tsum_eq
      simp only [F,chartTimePair,integral_const_mul]
      exact Ht
    have eqValue : (∫ t, ∑' n, ∫ x, F n (t,x)) = cylinder T hT ω := by
      simp only [he]
      change (∫ t, unitTimeWindow t * T (timeTest (contractedForm d k) t ω)) = ∫ t in (0:ℝ)..1, _
      rw [intervalIntegral.integral_of_le zero_le_one,←integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by by_cases ht : t∈Ioc (0:ℝ) 1 <;> simp [unitTimeWindow,ht]
    rw [←eqValue]
    convert! hsum using 1
    funext n
    exact productChart_pairing ω (hL n).choose_spec (θ n) (hi n)

end FIFN.Euclidean
