module
public import FIFN.Proofs.Deformation.RadialPatchMass

/-! # Localization of the limiting homotopy to the swept segments -/
@[expose] public section
noncomputable section
open scoped NNReal ENNReal Topology Classical
open Set Filter Metric MeasureTheory
namespace FIFN.Euclidean

theorem weak_straight_support {d k} {T : Functional d k} (m : MassRepresentation T) (hm : mass T ≠ ⊤)
    {f : ℕ → E d → E d} (hf : ∀ n, ContDiff ℝ (⊤:ℕ∞) (f n)) (b : ContDiffBump (0:E d))
    (r : ℝ≥0) (hr : ∀ n x, ‖f n x-x‖ ≤ r)
    (W : E d → ℝ≥0∞) (hW : Measurable W) (hw : (∫⁻ x, W x ∂m.μ) ≠ ⊤)
    (hd : ∀ n x, (max 1 ‖fderiv ℝ (f n) x‖ₑ)^k ≤ W x)
    {K : Set (E d)} (hK : IsClosed K)
    (hseg : ∀ᵐ x ∂m.μ, ∃ y, Tendsto (fun n => f n x) atTop (𝓝 y) ∧
      ∀ t ∈ Icc (0:ℝ) 1, x+t • (y-x) ∈ K)
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop) {H : Functional d (k+1)}
    (ht : ∀ ω, Tendsto (fun n => -(straightHomotopy (hf n) b T hm ω)) u (𝓝 (H ω))) :
    support H ⊆ K := by
  intro z hz
  by_contra hn
  apply (notMem_support_iff _ _).mpr ⟨Kᶜ,hK.isOpen_compl,hn,?_⟩ hz
  intro ω hω
  obtain ⟨M,hM⟩ := ω.property.2.exists_bound_of_continuous ω.property.1.continuous
  have hM₀ := (norm_nonneg _).trans (hM 0)
  let Ω n := pullTest _ (deformationPath_smooth (hf n)) (radialCut b) (radialCut_smooth b) (radialCut_compact b) ω
  let η n t := timeTest (contractedForm d k) t (Ω n)
  let A := ENNReal.ofReal M * (r:ℝ≥0∞)
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
  have hfin : (∫⁻ x, A*W x ∂m.μ) ≠ ⊤ := by rw [lintegral_const_mul _ hW]; exact ENNReal.mul_ne_top hA hw
  have bound n t (h : t ∈ Icc (0:ℝ) 1) (x : E d) : ‖(η n t).val x‖ₑ ≤ A*W x := by
    have he := ENNReal.ofReal_le_ofReal (straight_contraction_norm (hf n) b h x ω)
    simp only [ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_pow (le_max_of_le_left zero_le_one),ENNReal.ofReal_max,ENNReal.ofReal_one,ofReal_norm] at he
    apply he.trans
    apply mul_le_mul' _ (hd n x)
    exact mul_le_mul' (by rw [←ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM _))
      (ENNReal.coe_le_coe.mpr (show ‖f n x-x‖₊ ≤ r from hr n x))
  have hpt (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) :
      Tendsto (fun n => T (η n t)) atTop (𝓝 0) := by
    have hp : ∀ᵐ x ∂m.μ, Tendsto (fun n => ‖(η n t).val x‖ₑ) atTop (𝓝 (0:ℝ≥0∞)) := by
      filter_upwards [hseg] with x hx
      obtain ⟨y,hy,hpath⟩ := hx
      have ha : Tendsto (fun n => x+t • (f n x-x)) atTop (𝓝 (x+t • (y-x))) :=
        tendsto_const_nhds.add ((hy.sub tendsto_const_nhds).const_smul t)
      have hn : x+t • (y-x) ∉ tsupport ω.val := fun e => hω e (hpath t h)
      apply tendsto_const_nhds.congr'
      filter_upwards [ha.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds hn)] with n hy'
      have he : (η n t).val x = 0 := by
        rw [show (η n t).val x = _ from straight_contraction (hf n) b t x ω,image_eq_zero_of_notMem_tsupport hy']
        ext v; exact mul_zero _
      rw [he,←ofReal_norm,norm_zero,ENNReal.ofReal_zero]
    have hi := tendsto_lintegral_of_dominated_convergence (μ := m.μ) (fun x => A*W x)
      (fun n => (η n t).property.1.continuous.enorm.measurable) (fun n => Eventually.of_forall (bound n t h)) hfin hp
    apply tendsto_zero_iff_enorm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hi) (fun _ => bot_le)
    intro n; simpa only [←ofReal_norm,Real.norm_eq_abs] using massRepresentation_dominates m (η n t)
  have htime n : Continuous (fun t => T (η n t)) := continuous_timeTest_eval T hm _ _
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hmem : ∀ᵐ t ∂ν, t ∈ Icc (0:ℝ) 1 := (ae_restrict_mem measurableSet_Ioc).mono fun _ h => ⟨h.1.le,h.2⟩
  have hlim := tendsto_integral_of_dominated_convergence (μ := ν) (F := fun n t => T (η n t))
    (f := fun _ => (0:ℝ)) (fun _ => (∫⁻ x, A*W x ∂m.μ).toReal)
    (fun n => (htime n).aestronglyMeasurable) (integrable_const _) (fun n => hmem.mono fun t h => by
      rw [Real.norm_eq_abs]; apply (ENNReal.ofReal_le_iff_le_toReal hfin).mp
      exact (massRepresentation_dominates m _).trans (lintegral_mono (bound n t h)))
    (hmem.mono hpt)
  have hzero : Tendsto (fun n => straightHomotopy (hf n) b T hm ω) atTop (𝓝 0) := by
    change Tendsto (fun n => ∫ t in (0:ℝ)..1, T (η n t)) _ _
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    simpa only [ν,MeasureTheory.integral_zero] using hlim
  exact tendsto_nhds_unique (ht ω) (by simpa only [neg_zero] using (hzero.mono_left hu).neg)

end FIFN.Euclidean
