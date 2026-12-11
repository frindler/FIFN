module
public import FIFN.Proofs.Deformation.RectifiableDeformationLimit

/-! # Localization of the parametrizations used in a deformation

Cutting integer multiplicities on a measurable partition preserves their
sum as a current. A compactly supported current may also be represented
using only the points where a smooth cutoff equals one.
-/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open Set Filter MeasureTheory
namespace FIFN.Euclidean.ChartFamily

def restrictWeights {d k} (p : ChartFamily d k) (s : ℕ → Set (E k)) (hs : ∀ i, MeasurableSet (s i)) :
    ChartFamily d k where
  chart := p.chart
  weight i := (s i).indicator (p.weight i)
  lipschitz := p.lipschitz
  weight_integrable i := by
    convert! (p.weight_integrable i).indicator (hs i) using 1
    ext x; by_cases h : x ∈ s i <;> simp [indicator,h]
  area_integrable i := by
    convert! (p.area_integrable i).indicator (hs i) using 1
    ext x; by_cases h : x ∈ s i <;> simp [paramArea,indicator,h]
  area_summable := by
    have he i : paramArea (p.chart i) ((s i).indicator (p.weight i)) =
        (s i).indicator (paramArea (p.chart i) (p.weight i)) := by
      funext x; by_cases h : x ∈ s i <;> simp [paramArea,indicator,h]
    simp_rw [he,integral_indicator (hs _)]
    apply Summable.of_nonneg_of_le (fun i => setIntegral_nonneg (hs i) fun x _ =>
      mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) _ p.area_summable
    exact fun i => setIntegral_le_integral (p.area_integrable i)
      (Eventually.of_forall fun x => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))

theorem restrictWeights_integrand {d k} (p : ChartFamily d k) (s : ℕ → Set (E k))
    (hs : ∀ i, MeasurableSet (s i)) (ω : Test d k) (i) :
    (p.restrictWeights s hs).integrand ω i = (s i).indicator (p.integrand ω i) := by
  funext x
  by_cases h : x ∈ s i <;> simp [integrand,restrictWeights,h,indicator]

/-- A countable measurable partition of each parameter domain gives a refinement
of the chart family with exactly the same current and integer multiplicities. -/
theorem exists_partition_charts {d k} (p : ChartFamily d k) (piece : ℕ → E k → ℕ)
    (hm : ∀ i, Measurable (piece i)) :
    ∃ q : ChartFamily d k, q.current = p.current ∧
      ∀ i j, q.chart (Nat.pair i j) = p.chart i ∧
        q.weight (Nat.pair i j) = {x | piece i x = j}.indicator (p.weight i) := by
  let s i j := {x | piece i x = j}
  have hs i j : MeasurableSet (s i j) := (hm i) (measurableSet_singleton j)
  have hd i : Pairwise (Function.onFun Disjoint (s i)) :=
    fun j l hjl => disjoint_left.mpr fun _ hx hy => hjl (hx.symm.trans hy)
  have hu i : ⋃ j, s i j = univ := by ext x; simp [s]
  have hsum {i} {f : E k → ℝ} (hf : Integrable f) : HasSum (fun j => ∫ x in s i j, f x) (∫ x, f x) := by
    simpa only [hu,setIntegral_univ] using hasSum_integral_iUnion (hs i) (hd i) hf.integrableOn
  let e := Nat.pairEquiv.symm
  let qj (j : ℕ) := p.restrictWeights (fun i => s i j) (fun i => hs i j)
  let A (ij : ℕ × ℕ) := ∫ x in s ij.1 ij.2, paramArea (p.chart ij.1) (p.weight ij.1) x
  have hA : Summable A := by
    apply (summable_prod_of_nonneg (fun ij => setIntegral_nonneg (hs ij.1 ij.2)
      fun x _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mpr
    exact ⟨fun i => (hsum (p.area_integrable i)).summable,
      p.area_summable.congr fun i => (hsum (p.area_integrable i)).tsum_eq.symm⟩
  let q : ChartFamily d k := {
    chart n := (qj (e n).2).chart (e n).1
    weight n := (qj (e n).2).weight (e n).1
    lipschitz n := (qj (e n).2).lipschitz (e n).1
    weight_integrable n := (qj (e n).2).weight_integrable (e n).1
    area_integrable n := (qj (e n).2).area_integrable (e n).1
    area_summable := by
      apply (e.summable_iff.mpr hA).congr
      intro n
      change (∫ x in s (e n).1 (e n).2, paramArea (p.chart (e n).1) (p.weight (e n).1) x) = _
      rw [←integral_indicator (hs (e n).1 (e n).2)]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      by_cases h : x ∈ s (e n).1 (e n).2 <;> simp [qj,restrictWeights,paramArea,indicator,h] }
  refine ⟨q,?_,?_⟩
  · ext ω
    let V (ij : ℕ × ℕ) := ∫ x in s ij.1 ij.2, p.integrand ω ij.1 x
    have hV (n) : (∫ x, q.integrand ω n x) = V (e n) := by
      change (∫ x, (qj (e n).2).integrand ω (e n).1 x) = _
      rw [show qj (e n).2 = _ from rfl,restrictWeights_integrand,integral_indicator (hs _ _)]
    change (∑' n, ∫ x, q.integrand ω n x) = _
    simp_rw [hV]
    rw [e.tsum_eq]
    have hVs : Summable V := e.summable_iff.mp ((q.integrand_summable ω).congr hV)
    rw [hVs.tsum_prod]
    apply tsum_congr
    intro i
    exact (hsum (p.integrand_integrable ω i)).tsum_eq
  · intro i j
    simp [q,qj,e,Nat.pairEquiv_symm_apply,restrictWeights,s]

set_option maxHeartbeats 600000 in
/-- Restriction to the plateau of a cutoff which is locally one on the support.
Every test has the same current evaluation after the restriction. -/
theorem restrictWeights_cutoff_one {d k} (p : ChartFamily d k) (χ : E d → ℝ)
    (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hI : ∀ x, χ x ∈ Icc 0 1)
    (h1 : ∀ x ∈ support p.current, χ =ᶠ[𝓝 x] 1) :
    ∃ q : ChartFamily d k, q.current = p.current ∧
      ∀ i x, q.weight i x ≠ 0 → χ (q.chart i x) = 1 := by
  let s i := {x | χ (p.chart i x) = 1}
  have hs i : MeasurableSet (s i) := (isClosed_eq (hχ.continuous.comp
    (p.lipschitz i).choose_spec.continuous) continuous_const).measurableSet
  let q := p.restrictWeights s hs
  refine ⟨q,?_,?_⟩
  · ext ω
    let ωn (n : ℕ) : Test d k := ⟨fun x => (χ x)^n • ω.val x,
      (hχ.pow n).smul ω.property.1,(ω.property.2.smul_left (f := fun x => (χ x)^n))⟩
    have he n : p.current (ωn n) = p.current ω := by
      apply eval_eq_of_local
      intro x hx
      filter_upwards [h1 x hx] with y hy
      change χ y ^ n • ω.val y = ω.val y
      rw [show χ y = 1 from hy,one_pow,one_smul]
    have hnorm n i x : ‖p.integrand (ωn n) i x‖ ≤ |p.integrand ω i x| := by
      change |(p.weight i x : ℝ) * (χ (p.chart i x)^n * _)| ≤ _
      rw [←mul_left_comm,abs_mul,abs_of_nonneg (pow_nonneg (hI _).1 n)]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (hI _).1 (hI _).2)
    have hi i : Tendsto (fun n => ∫ x, p.integrand (ωn n) i x) atTop
        (𝓝 (∫ x, q.integrand ω i x)) := by
      apply tendsto_integral_of_dominated_convergence (fun x => |p.integrand ω i x|)
        (fun n => (p.integrand_integrable _ _).1) (p.integrand_integrable ω i).abs
        (fun n => Eventually.of_forall (hnorm n i))
      apply Eventually.of_forall
      intro x
      rw [show q = _ from rfl,restrictWeights_integrand]
      have hn (n) : p.integrand (ωn n) i x = (χ (p.chart i x))^n * p.integrand ω i x := mul_left_comm _ _ _
      simp_rw [hn]
      by_cases hx : χ (p.chart i x) = 1
      · simp [s,hx]
      · simpa [s,hx] using (tendsto_pow_atTop_nhds_zero_of_lt_one (hI _).1 (lt_of_le_of_ne (hI _).2 hx)).mul_const
          (p.integrand ω i x)
    have H := tendsto_tsum_of_dominated_convergence (p.integrand_norm_summable ω) hi
      (Eventually.of_forall fun n i => (norm_integral_le_integral_norm _).trans (integral_mono
        (p.integrand_integrable _ _).norm (p.integrand_integrable ω i).abs (hnorm n i)))
    change Tendsto (fun n => p.current (ωn n)) atTop (𝓝 (q.current ω)) at H
    simp_rw [he] at H
    exact tendsto_nhds_unique H tendsto_const_nhds
  · intro i x hn
    by_contra hx
    apply hn
    change (s i).indicator _ x = 0
    exact indicator_of_notMem (show x ∉ s i from hx) _

end FIFN.Euclidean.ChartFamily
