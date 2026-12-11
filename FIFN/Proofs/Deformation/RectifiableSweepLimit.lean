module
public import FIFN.Proofs.Deformation.DeformationChartSweep

/-! # Integer-rectifiable limits of the endpoint and the straight sweep

The hypotheses concern spatial parametrizations of the input. They use the
spatial degree for the Jacobian estimate, including for the swept current.
-/
@[expose] public section
noncomputable section
open scoped BigOperators Classical NNReal ENNReal Topology TensorProduct
open Set Filter MeasureTheory
namespace FIFN.Euclidean.ChartFamily

theorem exists_rectifiable_endpoint_and_sweep {d k} (p : ChartFamily d k) (hm : mass p.current ≠ ⊤)
    (b : ContDiffBump (0:E d)) (hone : ∀ i x, p.weight i x ≠ 0 → b (p.chart i x) = 1)
    (f : ℕ → E d → E d) (hf : ∀ n, ContDiff ℝ (⊤:ℕ∞) (f n))
    (g : ℕ → E k → E d) (hg : ∀ i, ∃ L, LipschitzWith L (g i))
    (hlim : ∀ i, ∀ᵐ x ∂volume, p.weight i x ≠ 0 →
      Tendsto (fun n => f n (p.chart i x)) atTop (𝓝 (g i x)) ∧
      Tendsto (fun n => frame (f n ∘ p.chart i) x) atTop (𝓝 (frame (g i) x)))
    (r : ℝ≥0) (hr : ∀ n i x, p.weight i x ≠ 0 → ‖f n (p.chart i x)-p.chart i x‖ ≤ r)
    (D : ℕ → E k → ℝ) (hD : ∀ i, Integrable (D i)) (hDs : Summable fun i => ∫ x, D i x)
    (hB : ∀ n i, ∀ᵐ x ∂volume,
      (max 1 ‖fderiv ℝ (f n) (p.chart i x)‖)^k * paramArea (p.chart i) (p.weight i) x ≤ D i x) :
    ∃ (U : Functional d k) (H : Functional d (k+1)), integerRectifiable U ∧ integerRectifiable H ∧
      (∀ ω, Tendsto (fun n => pushWithCut _ (hf n) b b.contDiff b.hasCompactSupport p.current ω) atTop (𝓝 (U ω))) ∧
      (∀ ω, Tendsto (fun n => straightHomotopy (hf n) b p.current hm ω) atTop (𝓝 (H ω))) := by
  obtain ⟨C,hC,hL⟩ := exterior_distortion_degree d d k
  have pend n i : ∀ᵐ x ∂volume, paramArea (f n ∘ p.chart i) (p.weight i) x ≤ C*D i x := by
    filter_upwards [(p.lipschitz i).choose_spec.ae_differentiableAt,hB n i] with x hx hb
    let L := fderiv ℝ (f n) (p.chart i x)
    have he : frame (f n ∘ p.chart i) x = L ∘ frame (p.chart i) x := by
      funext j; rw [frame,fderiv_comp x ((hf n).differentiable (by simp) _) hx]; rfl
    have hv := hL L (max 1 ‖L‖) (zero_lt_one.trans_le (le_max_left ..)) (le_max_right ..) (frame (p.chart i) x)
    rw [←he,wedgeNorm_eq_jacobian,wedgeNorm_eq_jacobian] at hv
    apply (mul_le_mul_of_nonneg_left hv (abs_nonneg (p.weight i x : ℝ))).trans
    calc
      _ = C * ((max 1 ‖L‖)^k * paramArea (p.chart i) (p.weight i) x) := by unfold paramArea; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hC
  obtain ⟨U,hu,hut⟩ := p.exists_rectifiable_push_limit f hf b b.contDiff b.hasCompactSupport
    (fun i => Eventually.of_forall (hone i)) g hg hlim _ (fun i => (hD i).const_mul C)
    (by simpa [integral_const_mul] using hDs.mul_left C) pend
  choose G A hGA hG using fun i => exists_lipschitz_sweptChart (p.lipschitz i).choose_spec (hg i).choose_spec r
  obtain ⟨C',hC',hJ⟩ := jacobian_sweptChart (d := d) (k := k)
  let K := C'*(r : ℝ)
  have hk : 0 ≤ K := mul_nonneg hC' r.coe_nonneg
  let E' i := slabLift (fun x => K * D i x)
  have hE i : Integrable (E' i) := slabLift_integrable ((hD i).const_mul K)
  have hEs : Summable fun i => ∫ x, E' i x := by simpa only [E',slabLift_integral,integral_const_mul] using hDs.mul_left K
  let q := p.productPresentation
  have h1 i z (hw : q.weight i z ≠ 0) : z 0 ∈ Ioc (0:ℝ) 1 ∧ p.weight i (spaceProj k z) ≠ 0 := by
    change (if z 0 ∈ Ioc (0:ℝ) 1 then p.weight i (spaceProj k z) else 0) ≠ 0 at hw
    split at hw <;> simp_all
  have hon i : ∀ᵐ z ∂volume, q.weight i z ≠ 0 → radialCut b (q.chart i z) = 1 := by
    apply Eventually.of_forall
    intro z hw
    obtain ⟨ht,hw⟩ := h1 i z hw
    let τ : ContDiffBump (0:ℝ) := ⟨2,3,by norm_num,by norm_num⟩
    change τ (z 0) * b (p.chart i (spaceProj k z)) = 1
    have hm' : z 0 ∈ Metric.closedBall (0:ℝ) τ.rIn := by
      rw [Metric.mem_closedBall,Real.dist_0_eq_abs,abs_of_nonneg ht.1.le]
      change z 0 ≤ 2; linarith [ht.2]
    rw [τ.one_of_mem_closedBall hm',hone _ _ hw,mul_one]
  have hframe i : ∀ᵐ z ∂volume, q.weight i z ≠ 0 →
      Tendsto (fun n => deformationPath (f n) (q.chart i z)) atTop (𝓝 (G i z)) ∧
      Tendsto (fun n => frame (deformationPath (f n) ∘ q.chart i) z) atTop (𝓝 (frame (G i) z)) := by
    filter_upwards [ae_spaceProj (hlim i),ae_spaceProj (p.lipschitz i).choose_spec.ae_differentiableAt,
      ae_spaceProj (hg i).choose_spec.ae_differentiableAt] with z hlim hp hg'
    intro hw
    obtain ⟨ht,hw'⟩ := h1 i z hw
    obtain ⟨hval,hfr⟩ := hlim hw'
    have hb := le_of_tendsto ((hval.sub_const (p.chart i (spaceProj k z))).norm) (Eventually.of_forall fun n => hr n i _ hw')
    have he := hG i z ⟨ht.1.le,ht.2⟩ hb
    rw [he.eq_of_nhds]
    constructor
    · exact tendsto_const_nhds.add ((hval.sub_const _).const_smul _)
    · have hge : frame (G i) z = frame (sweptChart (p.chart i) (g i)) z := by funext j; rw [frame,he.fderiv_eq]; rfl
      rw [hge,sweptChart_frame hp hg']
      change Tendsto (fun n => frame (sweptChart (p.chart i) (f n ∘ p.chart i)) z) atTop _
      simp_rw [fun n => sweptChart_frame hp (((hf n).differentiable (by simp) _).comp _ hp)]
      apply tendsto_pi_nhds.mpr
      intro j
      cases j using Fin.cases with
      | zero => simpa only [Fin.cons_zero,Function.comp_apply] using hval.sub_const (p.chart i (spaceProj k z))
      | succ j => exact tendsto_const_nhds.add (((tendsto_pi_nhds.mp hfr j).sub_const _).const_smul _)
  have hend n i : ∀ᵐ z ∂volume, paramArea (deformationPath (f n) ∘ q.chart i) (q.weight i) z ≤ E' i z := by
    filter_upwards [ae_spaceProj (p.lipschitz i).choose_spec.ae_differentiableAt,ae_spaceProj (hB n i)] with z hz hb
    by_cases ht : z 0 ∈ Ioc (0:ℝ) 1
    · have hj := hJ (hf n) (p.chart i) z ⟨ht.1.le,ht.2⟩ hz
      simp only [E',slabLift,unitTimeWindow,indicator_of_mem ht,one_mul]
      change |(slabWeight (p.weight i) z : ℝ)| * _ ≤ _
      rw [slabWeight,ite_eq_left ht]
      by_cases hw : p.weight i (spaceProj k z) = 0
      · simp [hw,paramArea] at hb ⊢; exact mul_nonneg hk hb
      · apply (mul_le_mul_of_nonneg_left hj (abs_nonneg _)).trans
        calc
          _ ≤ |(p.weight i (spaceProj k z) : ℝ)| * (C' * r * (max 1 ‖fderiv ℝ (f n) (p.chart i (spaceProj k z))‖)^k * jacobian (p.chart i) (spaceProj k z)) := by
            gcongr <;> first | exact Real.sqrt_nonneg _ | exact hr n i _ hw
          _ = K * ((max 1 ‖fderiv ℝ (f n) (p.chart i (spaceProj k z))‖)^k * paramArea (p.chart i) (p.weight i) (spaceProj k z)) := by unfold K paramArea; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hb hk
    · simp [E',slabLift,unitTimeWindow,q,productPresentation,paramArea,slabWeight,ht]
  obtain ⟨H,hH,hHt⟩ := q.exists_rectifiable_push_limit (fun n => deformationPath (f n))
    (fun n => deformationPath_smooth (hf n)) _ (radialCut_smooth b) (radialCut_compact b) hon
    G (fun i => ⟨A i,hGA i⟩) hframe E' hE hEs hend
  refine ⟨U,H,hu,hH,hut,?_⟩
  simpa only [q,productPresentation_current p hm,straightHomotopy] using hHt

end FIFN.Euclidean.ChartFamily
