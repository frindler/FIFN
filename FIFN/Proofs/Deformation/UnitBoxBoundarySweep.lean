module
public import FIFN.Proofs.Deformation.RadialChartMoment

/-! # The rectifiable boundary sweep on one box

For almost every centre in the inner ball, the endpoint and the swept current
converge against every test form with integer rectifiable limits.
-/
@[expose] public section
noncomputable section
open scoped Classical NNReal ENNReal Topology BigOperators
open Set Filter MeasureTheory
namespace FIFN.Euclidean

theorem ae_unitBox_rectifiable_sweep {d k} (hk : k < d) {T : Functional d k}
    (hn : normal T) (hi : integerRectifiable T) (b : ContDiffBump (0:E d))
    (hs : support T ⊆ Metric.ball 0 b.rIn) :
    ∀ᵐ a ∂volume.restrict (Metric.ball (0:E d) (1/2)),
    ∃ (U : Functional d k) (H : Functional d (k+1)), integerRectifiable U ∧ integerRectifiable H ∧
      (∀ ω, Tendsto (fun n => pushWithCut _ (unitBoxStage_smooth a n) b b.contDiff b.hasCompactSupport T ω) atTop (𝓝 (U ω))) ∧
      (∀ ω, Tendsto (fun n => straightHomotopy (unitBoxStage_smooth a n) b T (mass_finite hn) ω) atTop (𝓝 (H ω))) := by
  obtain ⟨p₀,hp₀⟩ := exists_chartFamily hi
  obtain ⟨p,hp,h1⟩ := p₀.restrictWeights_cutoff_one b b.contDiff (fun _ => ⟨b.nonneg,b.le_one⟩)
    (fun x hx => b.eventuallyEq_one_of_mem_ball (hs (hp₀ ▸ hx)))
  have hT := hp.trans hp₀
  let μ i := Measure.map (p.chart i) volume
  have hstab := ae_unitBoxStage_stable (Nat.zero_le k |>.trans_lt hk) μ
  let : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have hnz i : ∀ᵐ a ∂volume, ∀ᵐ x ∂volume, p.chart i x ≠ a := by
    apply (Measure.ae_ae_comm (μ := volume) (ν := volume) ?_).mpr
    · apply Eventually.of_forall; intro x
      apply ae_iff.mpr
      simpa only [not_not,show {a : E d | p.chart i x = a} = {p.chart i x} by ext a; exact eq_comm] using
        (measure_singleton (μ := (volume : Measure (E d))) (p.chart i x))
    · exact (isClosed_eq ((p.lipschitz i).choose_spec.continuous.comp continuous_snd) continuous_fst).measurableSet.compl
  obtain ⟨K,hK,he⟩ := unitBox_deformation_estimates d
  let K' : ℝ≥0 := ⟨K,hK⟩
  filter_upwards [ae_restrict_mem (μ := volume) Metric.isOpen_ball.measurableSet,
    ae_restrict_of_ae hstab,ae_restrict_of_ae (ae_all_iff.mpr hnz),p.ae_radial_chart_moment hk K'] with a ha hst hne hmoment
  have ha' (i : Fin d) : |a i| ≤ 1/2 := (PiLp.norm_apply_le (p := 2) a i).trans (by
    apply le_of_lt; simpa [Metric.mem_ball] using ha)
  have hreg i : ∀ᵐ x ∂volume, p.weight i x ≠ 0 → ∃ N, p.chart i x ∈ stableDeformationSet (unitBoxStage a) N := by
    have hMeas : MeasurableSet {x | ∃ N, x ∈ stableDeformationSet (unitBoxStage a) N} := by
      rw [Set.ofPred_exists]; exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => isOpen_interior.measurableSet
    have h := (ae_map_iff ((p.lipschitz i).choose_spec.continuous.measurable.aemeasurable) hMeas).mp (hst ha' i)
    filter_upwards [h] with x hx; exact fun _ => hx
  let D i x := radialMoment k K' (p.chart i x-a)*paramArea (p.chart i) (p.weight i) x
  have hD n i : ∀ᵐ x ∂volume, (max 1 ‖fderiv ℝ (unitBoxStage a n) (p.chart i x)‖)^k *
      paramArea (p.chart i) (p.weight i) x ≤ D i x := by
    filter_upwards [hne i] with x hx
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    apply pow_le_pow_left₀ (le_max_of_le_left zero_le_one)
    exact max_le (by change 1 ≤ 1+K/‖p.chart i x-a‖; exact le_add_of_nonneg_right (div_nonneg hK (norm_nonneg _))) ((he a ha' _ (boxScale_pos n) _).2 hx)
  have h := p.exists_rectifiable_of_stable_stages (hT ▸ mass_finite hn) b h1 (unitBoxStage a) (unitBoxStage_smooth a)
    (fun n => unitBox_smoothStage_lipschitz ha' _ (boxScale_pos n)) hreg (4*d)
    (fun n x => by simpa [unitBoxStage] using (he a ha' _ (boxScale_pos n) x).1) D hmoment.1 hmoment.2 hD
  simpa only [hT] using h

end FIFN.Euclidean
