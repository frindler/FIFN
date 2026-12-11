module

public import FIFN.Proofs.Currents.RectifiableProjection
public import FIFN.Proofs.Currents.CellLocalization
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Identifying the integer coefficients of a rectifiable cubical current -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical Topology
open MeasureTheory Set Filter
namespace FIFN.Euclidean

/-- Powers of the cell cutoff select its plateau, with the contribution of every
other grid cell identically zero at every stage. -/
theorem rectifiable_plateau_evaluation {d k} {h : ℝ} (hh : 0<h) (Q : Cube d k) (P : Chain d k ℝ)
    (u : Margin) (f : ℕ → E k → E d) (θ : ℕ → E k → ℤ)
    (hL : ∀ i, ∃ L, LipschitzWith L (f i))
    (hθ : ∀ i, Integrable (fun x => (θ i x : ℝ)))
    (hA : ∀ i, Integrable (paramArea (f i) (θ i)))
    (hs : Summable (fun i => ∫ x, paramArea (f i) (θ i) x))
    (hev : ∀ ω : Test d k, HasSum
      (fun i => ∫ x, (θ i x : ℝ)*ω.val (f i x) (frame (f i) x)) (chainCurrent h P ω))
    (ψ : E k → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    (∑' i, ∫ x, if cellCut u h Q (f i x)=1 then
      moment Q (f i) (θ i) x * ψ (cellProjection h Q (f i x)) else 0) =
      P Q * (h^k * ∫ t in cellPlateau u h Q, ψ t) := by
  let p := cellCut u h Q
  let F (i : ℕ) (x : E k) := moment Q (f i) (θ i) x * ψ (cellProjection h Q (f i x))
  have hp := (cellCut_smooth u h Q).continuous
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hψ.continuous
  have hC0 : 0≤C := (norm_nonneg _).trans (hC 0)
  have hFc (i : ℕ) := integral_mul_bounded (moment_integrable Q (hθ i) (hA i))
    ((hψ.continuous.comp ((cellProjection_smooth h Q).continuous.comp (hL i).choose_spec.continuous)).aestronglyMeasurable)
    (fun x => hC (cellProjection h Q (f i x)))
  have hFs : Summable (fun i => ∫ x, |F i x|) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _)
      (fun i => (hFc i).2.trans (mul_le_mul_of_nonneg_left
        (integral_mono (moment_integrable Q (hθ i) (hA i)).abs (hA i) (moment_bound Q (f i) (θ i))) hC0))
      (hs.mul_left C)
  have hlim := series_cutoff_pow_limit (F := F) (p := fun i x => p (f i x))
    (fun i => (hFc i).1) hFs (fun i => (hp.comp (hL i).choose_spec.continuous).measurable)
    (fun i x => cellCut_interval u h Q (f i x))
  have hlim' := integral_cutoff_pow_limit (μ := volume.restrict (unitBox k))
    (F := ψ) (p := fun t => p (cubeChart h Q t))
    (hψ.continuous.continuousOn.integrableOn_compact (unitBox_compact k))
    ((hp.comp (cubeChart_continuous h Q)).measurable) (fun t => cellCut_interval u h Q (cubeChart h Q t))
  have hresult := (hlim'.const_mul (h^k)).const_mul (P Q)
  have seq_eq (n : ℕ) : (∑' i, ∫ x, F i x * p (f i x)^(n+1)) =
      P Q * (h^k * ∫ t in unitBox k, ψ t * p (cubeChart h Q t)^(n+1)) := by
    rw [←chainCurrent_cellTest u hh Q P n ψ hψ,←(hev (cellTest u hh Q n ψ hψ)).tsum_eq]
    apply tsum_congr
    intro i
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp only [F,p,moment,cellTest_eval]; ring
  have he := tendsto_nhds_unique (hlim.congr seq_eq) hresult
  change _ = P Q * (h^k * ∫ t in unitBox k, (if p (cubeChart h Q t)=1 then ψ t else 0)) at he
  rw [he]
  congr 2
  let s := {t | p (cubeChart h Q t)=1}
  have hsm : MeasurableSet s := measurableSet_eq_fun (hp.comp (cubeChart_continuous h Q)).measurable measurable_const
  change (∫ t in unitBox k, s.indicator ψ t) = _
  rw [integral_indicator hsm,Measure.restrict_restrict hsm]
  simp only [cellPlateau,inter_comm s]; rfl

theorem integer_coefficient_of_rectifiable {d k} {h : ℝ} (hh : 0<h) (P : Chain d k ℝ)
    (hP : integerRectifiable (chainCurrent h P)) (Q : Cube d k) : ∃ z : ℤ, (z : ℝ) = P Q := by
  obtain ⟨f,θ,hL,hθ,hA,hs,hev⟩ := hP
  let u : Margin := ⟨1/4,by constructor <;> norm_num⟩
  let K := cellPlateau u h Q
  have hK := cellPlateau_measurable u h Q
  have hfin : volume K ≠ ⊤ := ne_top_of_le_ne_top (by simp) (measure_mono (show K ⊆ unitBox k from inter_subset_left))
  choose b hb hbm hbt using fun i => projected_integer_density hh Q
    (cellCut_smooth u h Q).continuous.measurable (hL i).choose_spec (θ i) (hθ i) (hA i)
  have hbs : Summable (fun i => ∫ x, |(b i x : ℝ)|) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _) hbm (hs.mul_left _)
  obtain ⟨B,hB,_,hBtest⟩ := sum_integer_densities b hb hbs
  have hIK : Integrable (K.indicator (fun _ => P Q)) volume :=
    (integrableOn_const hfin).integrable_indicator hK
  have he : ∀ᵐ x ∂volume, (B x : ℝ) = K.indicator (fun _ => P Q) x := by
    apply ae_eq_of_integral_contDiff_smul_eq hB.locallyIntegrable hIK.locallyIntegrable
    intro ψ hψ hc
    have hc' : ∃ C : ℝ, ∀ x, |ψ x| ≤ C := hc.exists_bound_of_continuous hψ.continuous
    have D := ((hBtest ψ hψ.continuous.aestronglyMeasurable hc').mul_left (h^k)).tsum_eq
    have D' := rectifiable_plateau_evaluation hh Q P u f θ hL hθ hA hs hev ψ hψ hc
    have hbtest := fun i => (hbt i ψ hψ.continuous.measurable hc').symm
    rw [tsum_congr hbtest,D] at D'
    have hval : (∫ y, (B y : ℝ)*ψ y) = P Q*(∫ t in K, ψ t) := by
      apply mul_left_cancel₀ (pow_pos hh k).ne'
      simpa only [mul_left_comm (P Q) (h^k)] using D'
    simp only [smul_eq_mul]
    rw [show (fun x => ψ x * (B x : ℝ)) = (fun x => (B x : ℝ)*ψ x) by funext x; ring,hval,←integral_const_mul]
    rw [←integral_indicator hK]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change K.indicator (fun y => P Q * ψ y) x = ψ x * K.indicator (fun _ => P Q) x
      by_cases hx : x∈K <;> simp [hx,mul_comm]
  obtain ⟨x,hx,hval⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (cellPlateau_pos u hh Q)
    (ae_restrict_of_ae he)
  exact ⟨B x,by simpa [show x∈K from hx] using hval⟩

theorem integerCoefficients_of_rectifiable {d k} {h : ℝ} (hh : 0<h) (P : Chain d k ℝ)
    (hP : integerRectifiable (chainCurrent h P)) : ∃ A : Chain d k ℤ, castInt A = P := by
  refine ⟨P.mapRange Int.floor (by simp),?_⟩
  ext Q
  obtain ⟨z,hz⟩ := integer_coefficient_of_rectifiable hh P hP Q
  simp [castInt_apply,←hz]

end FIFN.Euclidean
