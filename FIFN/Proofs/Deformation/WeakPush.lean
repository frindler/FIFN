module

public import FIFN.Proofs.Currents.MassSupport
public import FIFN.Proofs.Currents.WeakCurrentLimit
public import FIFN.Proofs.Deformation.FaceProjectionMass

/-! # Localizing weak limits of smooth pushforwards

The integrable majorant controls the derivatives of the maps. The supports
of the limiting functionals then follow from pointwise convergence of the maps
at almost every point for the mass measure.
-/
@[expose] public section
noncomputable section
open scoped Classical NNReal ENNReal Topology
open Set Filter MeasureTheory
namespace FIFN.Euclidean

variable {d p : ℕ} {T : Functional d p} (m : MassRepresentation T)
    {F : ℕ → E d → E d} (hf : ∀ n, ContDiff ℝ (⊤:ℕ∞) (F n)) (b : ContDiffBump (0:E d))

def smoothPushSeq (n : ℕ) (T : Functional d p) : Functional d p :=
  pushWithCut _ (hf n) b b.contDiff b.hasCompactSupport T

theorem mass_smoothPushSeq {W : E d → ℝ≥0∞}
    (hW : ∀ n x, ‖fderiv ℝ (F n) x‖ₑ^p ≤ W x) (n : ℕ) :
    mass (smoothPushSeq hf b n T) ≤ ∫⁻ x, W x ∂m.μ := by
  have h := m.mass_push_restrict_le univ MeasurableSet.univ (F n) (hf n) b b.contDiff b.hasCompactSupport
    (fun _ => (abs_of_nonneg b.nonneg).le.trans b.le_one)
  rw [m.restrict_univ,Measure.restrict_univ] at h
  exact h.trans (lintegral_mono (hW n))

theorem weak_smoothPush_support {K : Set (E d)} (hK : IsClosed K)
    (himage : ∀ᵐ x ∂m.μ, ∃ y ∈ K, Tendsto (fun n => F n x) atTop (𝓝 y))
    {W : E d → ℝ≥0∞} (hm : Measurable W) (hfin : (∫⁻ x, W x ∂m.μ) ≠ ⊤)
    (hder : ∀ n x, ‖fderiv ℝ (F n) x‖ₑ^p ≤ W x) {C : ℝ≥0} (hc : ∀ n, mass (smoothPushSeq hf b n T) ≤ C) :
    support (weakCurrentLimit _ hc) ⊆ K := by
  intro z hz
  by_contra hn
  apply (notMem_support_iff _ _).mpr ⟨Kᶜ,hK.isOpen_compl,hn,?_⟩ hz
  intro ω hω
  let η (n : ℕ) := pullTest (F n) (hf n) b b.contDiff b.hasCompactSupport ω
  obtain ⟨M,hM⟩ := ω.property.2.exists_bound_of_continuous ω.property.1.continuous
  have hM₀ := (norm_nonneg _).trans (hM 0)
  have hbound (n : ℕ) (x : E d) : ‖(η n).val x‖ₑ ≤ ENNReal.ofReal M * W x := by
    have he : ‖(η n).val x‖ ≤ M * ‖fderiv ℝ (F n) x‖^p := by
      change ‖b x • (ω.val (F n x)).compContinuousLinearMap _‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg b.nonneg]
      apply (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans
      apply ((ω.val _).norm_compContinuousLinearMap_le _).trans
      simpa only [Fintype.card_fin] using mul_le_mul_of_nonneg_right (hM _) (pow_nonneg (norm_nonneg _) p)
    rw [←ofReal_norm]
    apply (ENNReal.ofReal_le_ofReal he).trans
    rw [ENNReal.ofReal_mul hM₀,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
    exact mul_le_mul_right (hder n x) _
  have hpt : ∀ᵐ x ∂m.μ, Tendsto (fun n => ‖(η n).val x‖ₑ) atTop (𝓝 (0:ℝ≥0∞)) := by
    filter_upwards [himage] with x hx
    obtain ⟨y,hy,hl⟩ := hx
    have hy' : y ∈ (tsupport ω.val)ᶜ := fun h => hω h hy
    apply tendsto_const_nhds.congr'
    filter_upwards [hl.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds hy')] with n h
    change 0 = ‖b x • (ω.val (F n x)).compContinuousLinearMap _‖ₑ
    rw [image_eq_zero_of_notMem_tsupport h,
      show (0:Covector d p).compContinuousLinearMap (fderiv ℝ (F n) x) = 0 by ext; rfl,
      smul_zero,←ofReal_norm,norm_zero,ENNReal.ofReal_zero]
  have hI := tendsto_lintegral_of_dominated_convergence (μ := m.μ) (fun x => ENNReal.ofReal M * W x)
    (fun n => (η n).property.1.continuous.enorm.measurable) (fun n => Eventually.of_forall (hbound n))
    (by rw [lintegral_const_mul _ hm]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hpt
  have hzero : Tendsto (fun n => ENNReal.ofReal |smoothPushSeq hf b n T ω|) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hI) (fun _ => bot_le)
    intro n
    have H := m.restrict_eval_bound univ MeasurableSet.univ (η n)
    rw [m.restrict_univ,Measure.restrict_univ] at H
    apply (ENNReal.ofReal_le_ofReal H).trans_eq
    rw [ofReal_integral_eq_lintegral_ofReal (test_integrable m.μ (η n)).norm (Eventually.of_forall fun _ => norm_nonneg _)]
    simp only [ofReal_norm]
  have he := tendsto_nhds_unique ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_weakCurrentLimit _ hc ω).abs)
    (hzero.mono_left currentLimitFilter_le)
  exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp he) (abs_nonneg _))

end FIFN.Euclidean
