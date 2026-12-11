module

public import FIFN.Proofs.Slicing.GraphSections
public import FIFN.Proofs.Slicing.KernelDifferentiation

/-! # Disintegration of the vertical component against spatial test forms -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open MeasureTheory Filter Set
namespace FIFN.Euclidean.GraphPresentation
variable {d k : ℕ} {S : Functional (d+1) (k+1)}

def vertical (p : GraphPresentation S) (ω : Test d k) (i : ℕ) (z : E (k+1)) : ℝ :=
  (p.charts.weight i z : ℝ) * timeWedge d k (ω.val (p.space i z)) (frame (p.charts.chart i) z)

theorem vertical_bound (p : GraphPresentation S) (ω : Test d k) :
    ∃ A : ℝ, ∀ i x, |p.vertical ω i x|≤A*paramArea (p.charts.chart i) (p.charts.weight i) x := by
  obtain ⟨C,hC,h⟩ := exists_frame_area_bound (d+1) (k+1)
  obtain ⟨B,hB⟩ := ω.property.2.exists_bound_of_continuous ω.property.1.continuous
  refine ⟨C*(‖timeWedge d k‖*B),?_⟩
  intro i x
  have hw := (timeWedge_bound (ω.val (p.space i x))).trans (mul_le_mul_of_nonneg_left (hB _) (timeWedge d k).opNorm_nonneg)
  have he := (h (timeWedge d k (ω.val (p.space i x))) (p.charts.chart i) x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC) (Real.sqrt_nonneg _))
  rw [vertical,abs_mul,paramArea]
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq (by ring)

theorem vertical_integrable (p : GraphPresentation S) (ω : Test d k) (i : ℕ) : Integrable (p.vertical ω i) := by
  obtain ⟨A,hA⟩ := p.vertical_bound ω
  apply ((p.charts.area_integrable i).const_mul A).mono' _ (Eventually.of_forall (hA i))
  have ht : Continuous (fun q : E d × (Fin (k+1) → E (d+1)) => timeWedge d k (ω.val q.1) q.2) :=
    covector_eval_continuous.comp (((timeWedge d k).continuous.comp (ω.property.1.continuous.comp continuous_fst)).prodMk continuous_snd)
  exact (p.charts.weight_integrable i).1.mul (ht.measurable.comp
    ((p.lipschitz i).choose_spec.continuous.measurable.prodMk (measurable_frame _))).aestronglyMeasurable

theorem vertical_summable (p : GraphPresentation S) (ω : Test d k) :
    Summable fun i => ∫ z, |p.vertical ω i z| := by
  obtain ⟨A,hA⟩ := p.vertical_bound ω
  apply (p.charts.area_summable.mul_left A).of_nonneg_of_le (fun i => integral_nonneg fun _ => abs_nonneg _) ?_
  intro i
  rw [←integral_const_mul]; exact integral_mono (p.vertical_integrable ω i).abs ((p.charts.area_integrable i).const_mul A) (hA i)

def marginal (p : GraphPresentation S) (ω : Test d k) (i : ℕ) (t : ℝ) := ∫ y, p.vertical ω i (spaceTime t y)

theorem marginal_integrable (p : GraphPresentation S) (ω : Test d k) (i : ℕ) : Integrable (p.marginal ω i) :=
  (integrable_in_timeCoordinates (p.vertical_integrable ω i)).integral_prod_left

theorem marginal_summable (p : GraphPresentation S) (ω : Test d k) :
    Summable fun i => ∫ t, ‖p.marginal ω i t‖ := by
  apply (p.vertical_summable ω).of_nonneg_of_le (fun i => integral_nonneg fun t => norm_nonneg _) ?_
  intro i
  rw [←integral_in_timeCoordinates _,integral_prod _ (integrable_in_timeCoordinates (p.vertical_integrable ω i).abs)]
  exact integral_mono (p.marginal_integrable ω i).norm (integrable_in_timeCoordinates (p.vertical_integrable ω i).abs).integral_prod_left
    (fun t => norm_integral_le_integral_norm _)

theorem marginal_series (p : GraphPresentation S) (ω : Test d k) :
    ∃ H : ℝ → ℝ, Integrable H ∧ (∀ᵐ t ∂volume, HasSum (fun i => p.marginal ω i t) (H t)) ∧
      ∀ᵐ t ∂volume, H t = p.sectionCurrent t ω := by
  let v (i) := (p.marginal_integrable ω i).toL1 _
  have hv (i) : ‖v i‖=∫ t, ‖p.marginal ω i t‖ := by
    rw [L1.norm_eq_integral_norm]; exact integral_congr_ae ((p.marginal_integrable ω i).coeFn_toL1.fun_comp norm)
  have hs : Summable (fun i => ‖v i‖) := by simpa only [hv] using p.marginal_summable ω
  let V := ∑' i, v i
  have hseries : ∀ᵐ t ∂volume, HasSum (fun i => p.marginal ω i t) (V t) := by
    filter_upwards [Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hs),
      ae_all_iff.mpr (fun i => (p.marginal_integrable ω i).coeFn_toL1)] with t ht he
    exact ht.congr_fun fun i => (he i).symm
  refine ⟨V,L1.integrable_coeFn V,hseries,?_⟩
  have hd i : ∀ᵐ t ∂volume, ∀ᵐ y ∂volume, DifferentiableAt ℝ (p.space i) (spaceTime t y) := by
    have H := (timeSplit_volume k).symm.quasiMeasurePreserving.ae (p.lipschitz i).choose_spec.ae_differentiableAt
    rw [Measure.volume_eq_prod] at H
    simpa only [timeSplit_symm_apply] using Measure.ae_ae_of_ae_prod H
  filter_upwards [p.ae_goodTime,hseries,ae_all_iff.mpr hd] with t ht hsum hdt
  rw [sectionCurrent,dite_eq_left ht,←hsum.tsum_eq]
  apply tsum_congr
  intro i
  apply integral_congr_ae
  filter_upwards [hdt i] with y hy
  change (p.charts.weight i (spaceTime t y) : ℝ) * timeWedge d k _ (frame (p.charts.chart i) _) = _
  rw [p.isGraph,timeGraph_frame hy,timeWedge_on_graph]; rfl

theorem smooth_disintegration (p : GraphPresentation S) (ω : Test d k) :
    ∃ H : ℝ → ℝ, Integrable H ∧ (∀ᵐ t ∂volume, H t = p.sectionCurrent t ω) ∧
      ∀ t n, S (stripTest t n ω) = ∫ s, timeKernel n t s * H s := by
  obtain ⟨H,hH,hseries,he⟩ := p.marginal_series ω
  refine ⟨H,hH,he,?_⟩
  intro t n
  let K := timeKernel n t
  obtain ⟨B,hB⟩ := transitionDensity_compact.exists_bound_of_continuous transitionDensity_smooth.continuous
  let C := ((n:ℝ)+1)*B
  have hK (s) : |K s|≤C := by
    change |((n:ℝ)+1)*transitionDensity _|≤_
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1)]
    exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
  have hi i := integral_mul_bounded (p.marginal_integrable ω i) (timeKernel_continuous n t).aestronglyMeasurable hK
  have hs : Summable (fun i => ∫ s, ‖p.marginal ω i s * K s‖) := (p.marginal_summable ω).mul_left C |>.of_nonneg_of_le
    (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun i => (hi i).2)
  rw [←p.eval_strip]
  change (∑' i, ∫ z, p.charts.integrand (stripTest t n ω) i z) = _
  calc
    _ = ∑' i, ∫ s, p.marginal ω i s * K s := by
      apply tsum_congr
      intro i
      let V (z : E (k+1)) := p.vertical ω i z * K (z 0)
      have hV : Integrable V := (integral_mul_bounded (p.vertical_integrable ω i)
        ((timeKernel_continuous n t).comp (timeCoord k).continuous).aestronglyMeasurable (fun z => hK (z 0))).1
      have hiV (z) : p.charts.integrand (stripTest t n ω) i z = V z := by
        let c := timeKernel n t (z 0)
        let a := (p.charts.weight i z : ℝ)
        let b := timeWedge d k (ω.val (p.space i z)) (frame (p.charts.chart i) z)
        have ht : p.charts.chart i z 0 = z 0 := by rw [p.isGraph]; rfl
        have hx : spaceProj d (p.charts.chart i z) = p.space i z := by rw [p.isGraph]; rfl
        change a*(timeKernel n t (p.charts.chart i z 0) * timeWedge d k (ω.val (spaceProj d (p.charts.chart i z))) (frame (p.charts.chart i) z)) = (a*b)*c
        rw [ht,hx]; change a*(c*b) = (a*b)*c; ring
      simp_rw [hiV]
      rw [←integral_in_timeCoordinates V,integral_prod _ (integrable_in_timeCoordinates hV)]
      apply integral_congr_ae; apply Eventually.of_forall; intro s
      change (∫ y, p.vertical ω i (spaceTime s y) * K s) = _
      exact MeasureTheory.integral_mul_const (K s) (fun y => p.vertical ω i (spaceTime s y))
    _ = _ := by
      rw [integral_tsum_of_summable_integral_norm (fun i => (hi i).1) hs]
      apply integral_congr_ae
      filter_upwards [hseries] with s hs
      exact (hs.mul_right (K s)).tsum_eq.trans (mul_comm _ _)

end FIFN.Euclidean.GraphPresentation
