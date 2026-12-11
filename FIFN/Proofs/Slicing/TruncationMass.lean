module

public import FIFN.Proofs.Slicing.ProjectedRestriction
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # The mass of the spatial projection of a half-space restriction -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open MeasureTheory Set Filter
namespace FIFN.Euclidean.ChartFamily

def spatialIntegrand {d k} (p : ChartFamily (d+1) k) (ω : Test d k) (i : ℕ) (x : E k) : ℝ :=
  (p.weight i x : ℝ) * ω.val (spaceProj d (p.chart i x)) (fun j => spaceProj d (frame (p.chart i) x j))

theorem spatialIntegrand_bound {d k} (p : ChartFamily (d+1) k) (ω : Test d k) :
    ∃ C : ℝ, 0≤C ∧ ∀ i x, |p.spatialIntegrand ω i x| ≤ C*paramArea (p.chart i) (p.weight i) x := by
  obtain ⟨D,hD,hb⟩ := exists_frame_area_bound (d+1) k
  obtain ⟨B,hB⟩ := ω.property.2.exists_bound_of_continuous ω.property.1.continuous
  refine ⟨D*B,mul_nonneg hD ((norm_nonneg _).trans (hB 0)),?_⟩
  intro i x
  let w := liftSpatialForm d k (ω.val (spaceProj d (p.chart i x)))
  have hw : ‖w‖ ≤ B := (liftSpatialForm_bound _).trans (hB _)
  have HH := (hb w (p.chart i) x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hD) (Real.sqrt_nonneg _))
  change |(p.weight i x : ℝ)*w (frame (p.chart i) x)| ≤ _
  rw [abs_mul,paramArea]
  exact (mul_le_mul_of_nonneg_left HH (abs_nonneg _)).trans_eq (by ring)

theorem spatialIntegrand_integrable {d k} (p : ChartFamily (d+1) k) (ω : Test d k) (i : ℕ) :
    Integrable (p.spatialIntegrand ω i) := by
  obtain ⟨C,_,hC⟩ := p.spatialIntegrand_bound ω
  apply ((p.area_integrable i).const_mul C).mono' _ (Eventually.of_forall (hC i))
  have hm : Measurable (fun x j => spaceProj d (frame (p.chart i) x j)) :=
    Measurable.of_eval fun j => (spaceProj d).continuous.measurable.comp ((measurable_pi_apply j).comp (measurable_frame (p.chart i)))
  have hw : Continuous (fun y : E d × (Fin k → E d) => ω.val y.1 y.2) :=
    covector_eval_continuous.comp ((ω.property.1.continuous.comp continuous_fst).prodMk continuous_snd)
  exact (p.weight_integrable i).1.mul ((hw.measurable.comp
    (((spaceProj d).continuous.comp (p.lipschitz i).choose_spec.continuous).measurable.prodMk hm)).aestronglyMeasurable)

theorem spatialIntegrand_summable {d k} (p : ChartFamily (d+1) k) (ω : Test d k) :
    Summable fun i => ∫ x, |p.spatialIntegrand ω i x| := by
  obtain ⟨C,_,hC⟩ := p.spatialIntegrand_bound ω
  apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _) _ (p.area_summable.mul_left C)
  intro i
  rw [←integral_const_mul]
  exact integral_mono (p.spatialIntegrand_integrable ω i).abs ((p.area_integrable i).const_mul C) (hC i)

theorem projectBelow_eval {d k} (p : ChartFamily (d+1) k) (ω : Test d k) (t : ℝ) :
    (p.projectBelow t).current ω = ∑' i, ∫ x, if p.chart i x 0<t then p.spatialIntegrand ω i x else 0 := by
  apply tsum_congr
  intro i
  apply integral_congr_ae
  filter_upwards [(p.lipschitz i).choose_spec.ae_differentiableAt] with x hx
  change (p.belowWeight t i x : ℝ) * ω.val _ (frame (spaceProj d ∘ p.chart i) x) = _
  rw [frame_project hx]
  by_cases h : p.chart i x 0<t <;> simp [spatialIntegrand,belowWeight,projectBelow,h]

theorem lowerTimeTest_limit_of_cut {d k} (p : ChartFamily (d+1) k) (ω : Test d k) {t : ℝ} (c : ℕ → ℝ)
    (hcut : ∀ s, ∀ᶠ n : ℕ in atTop, lowerTimeCut (c n) n s = if s<t then 1 else 0) :
    Tendsto (fun n => p.current (lowerTimeTest (c n) n ω)) atTop (𝓝 ((p.projectBelow t).current ω)) := by
  rw [projectBelow_eval]
  let a (n i : ℕ) (x : E k) := p.spatialIntegrand ω i x * lowerTimeCut (c n) n (p.chart i x 0)
  have hC (n i) : ∀ x, |lowerTimeCut (c n) n (p.chart i x 0)|≤1 := fun x => by
    rw [abs_of_nonneg (lowerTimeCut_interval ..).1]; exact (lowerTimeCut_interval ..).2
  have hm (n i) : Continuous (fun x => lowerTimeCut (c n) n (p.chart i x 0)) :=
    (lowerTimeCut_smooth (c n) n).continuous.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp (p.lipschitz i).choose_spec.continuous)
  have hlim (i) : Tendsto (fun n => ∫ x, a n i x) atTop
      (𝓝 (∫ x, if p.chart i x 0<t then p.spatialIntegrand ω i x else 0)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => |p.spatialIntegrand ω i x|)
      (fun n => (p.spatialIntegrand_integrable ω i).1.mul (hm n i).aestronglyMeasurable)
      (p.spatialIntegrand_integrable ω i).abs
    · intro n; apply Eventually.of_forall; intro x
      change |p.spatialIntegrand ω i x * lowerTimeCut (c n) n (p.chart i x 0)| ≤ _
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hC n i x)
    · apply Eventually.of_forall
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [hcut (p.chart i x 0)] with n hn
      by_cases hx : p.chart i x 0<t <;> simp [hn,hx]
  have H := tendsto_tsum_of_dominated_convergence (p.spatialIntegrand_summable ω) hlim
    (Eventually.of_forall fun n i => (norm_integral_le_integral_norm _).trans (by
      simpa only [Real.norm_eq_abs,one_mul] using (integral_mul_bounded (p.spatialIntegrand_integrable ω i)
        (hm n i).aestronglyMeasurable (hC n i)).2))
  apply H.congr
  intro n
  apply tsum_congr
  intro i
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    let y := ω.val (spaceProj d (p.chart i x)) (fun j => spaceProj d (frame (p.chart i) x j))
    let c := lowerTimeCut (c n) n (p.chart i x 0)
    change ((p.weight i x : ℝ) * y) * c = (p.weight i x : ℝ) * (c * y)
    ring

theorem lowerTimeTest_limit {d k} (p : ChartFamily (d+1) k) (ω : Test d k) (t : ℝ) :
    Tendsto (fun n => p.current (lowerTimeTest t n ω)) atTop (𝓝 ((p.projectBelow t).current ω)) :=
  p.lowerTimeTest_limit_of_cut ω (fun _ => t) (lowerTimeCut_eventually t)

theorem mass_projectBelow_le {d k} (p : ChartFamily (d+1) k) (t : ℝ) :
    mass (p.projectBelow t).current ≤ mass p.current := by
  apply iSup_le fun ω => iSup_le fun hw => ?_
  have he := (ENNReal.continuous_ofReal.tendsto _).comp (p.lowerTimeTest_limit ω t).abs
  exact le_of_tendsto he (Eventually.of_forall fun n => eval_le_mass p.current
    (lowerTimeTest t n ω) (lowerTimeTest_comass ω hw t n))

theorem projectBelow_congr {d k} {p q : ChartFamily (d+1) k} (he : p.current=q.current) (t : ℝ) :
    (p.projectBelow t).current = (q.projectBelow t).current := by
  ext ω
  apply tendsto_nhds_unique (p.lowerTimeTest_limit ω t)
  rw [he]
  exact q.lowerTimeTest_limit ω t

end FIFN.Euclidean.ChartFamily
