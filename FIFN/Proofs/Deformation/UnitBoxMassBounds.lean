module
public import FIFN.Proofs.Deformation.IntegralBoxDeformation

/-! # Averaged mass bounds on one box -/
@[expose] public section
noncomputable section
open scoped Classical ENNReal NNReal Topology
open Set MeasureTheory Filter
namespace FIFN.Euclidean

/-- The same integrable function of the centre bounds every smooth endpoint
mass and, after multiplication by the displacement, every homotopy mass. -/
theorem unitBox_averaged_mass_bounds {d k} (hk : k < d) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (T : Functional d k) (hm : mass T ≠ ⊤)
    (b : ContDiffBump (0:E d)) (μ : Measure (E d)) [IsFiniteMeasure μ],
    (∀ ω : Test d k, ENNReal.ofReal |T ω| ≤ ∫⁻ x, ‖ω.val x‖ₑ ∂μ) →
    ∃ L : E d → ℝ≥0∞, Measurable L ∧
      (∫⁻ a in Metric.ball (0:E d) (1/2), L a) ≤ C * μ univ ∧
      ∀ᵐ a ∂volume.restrict (Metric.ball (0:E d) (1/2)), L a ≠ ⊤ ∧ ∀ n,
        mass (pushWithCut _ (unitBoxStage_smooth a n) b b.contDiff b.hasCompactSupport T) ≤ L a ∧
        mass (straightHomotopy (unitBoxStage_smooth a n) b T hm) ≤ ENNReal.ofReal (4*(d:ℝ)) * L a := by
  obtain ⟨K,hK,he⟩ := unitBox_deformation_estimates d
  let K' : ℝ≥0 := ⟨K,hK⟩
  obtain ⟨C,hC,hbound⟩ := integrated_radialMoment hk K'
  refine ⟨C,hC,?_⟩
  intro T hm b μ _ hμ
  let F (a x : E d) := ENNReal.ofReal (radialMoment k K' (x-a))
  have hρ : Measurable (radialMoment (d := d) k K') := by unfold radialMoment; fun_prop
  have hF : Measurable (Function.uncurry F) :=
    ENNReal.measurable_ofReal.comp (hρ.comp (measurable_snd.sub measurable_fst))
  let L (a : E d) := ∫⁻ x, F a x ∂μ
  have hL : Measurable L := hF.lintegral_prod_right
  let ν := volume.restrict (Metric.ball (0:E d) (1/2))
  have hI : (∫⁻ a, L a ∂ν) ≤ C*μ univ := by
    unfold L
    rw [lintegral_lintegral_swap hF.aemeasurable]
    exact (lintegral_mono hbound).trans_eq (lintegral_const _)
  let : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have hn : ∀ᵐ a ∂volume, ∀ᵐ x ∂μ, x ≠ a := by
    apply (Measure.ae_ae_comm (μ := volume) (ν := μ) ?_).mpr
    · apply Eventually.of_forall; intro x; apply ae_iff.mpr
      simpa only [not_not,show {a : E d | x = a} = {x} by ext a; exact eq_comm] using
        (measure_singleton (μ := (volume : Measure (E d))) x)
    · exact (isClosed_eq continuous_snd continuous_fst).measurableSet.compl
  refine ⟨L,hL,hI,?_⟩
  filter_upwards [ae_lt_top hL ((hI.trans_lt (ENNReal.mul_ne_top hC (measure_ne_top μ univ)).lt_top).ne),
    ae_restrict_of_ae hn,ae_restrict_mem (μ := volume) Metric.isOpen_ball.measurableSet] with a hfin hne ha
  have ha' (i) : |a i| ≤ 1/2 := (PiLp.norm_apply_le (p := 2) a i).trans (by apply le_of_lt; simpa [Metric.mem_ball] using ha)
  refine ⟨hfin.ne,fun n => ?_⟩
  let f := unitBoxStage a n
  have hD : ∀ᵐ x ∂μ, (max 1 ‖fderiv ℝ f x‖ₑ)^k ≤ F a x := by
    filter_upwards [hne] with x hx
    have h : max 1 ‖fderiv ℝ f x‖ ≤ 1+K/‖x-a‖ := max_le
      (le_add_of_nonneg_right (div_nonneg hK (norm_nonneg _))) ((he a ha' _ (boxScale_pos n) x).2 hx)
    have hpow := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) h k)
    change _ ≤ ENNReal.ofReal ((1+K/‖x-a‖)^k)
    simpa only [ENNReal.ofReal_pow (le_max_of_le_left zero_le_one),ENNReal.ofReal_max,ENNReal.ofReal_one,ofReal_norm] using hpow
  constructor
  · refine iSup_le fun ω => iSup_le fun hω => (hμ _).trans (lintegral_mono_ae ?_)
    filter_upwards [hD] with x hx
    apply le_trans _ hx
    have hn : ‖b x • (ω.val (f x)).compContinuousLinearMap (fderiv ℝ f x)‖ ≤ (max 1 ‖fderiv ℝ f x‖)^k := by
      rw [norm_smul,Real.norm_of_nonneg b.nonneg]
      apply (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans
      apply (ContinuousAlternatingMap.norm_compContinuousLinearMap_le ..).trans
      simp only [Fintype.card_fin]
      exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hω _)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) _)
    change ‖b x • (ω.val (f x)).compContinuousLinearMap (fderiv ℝ f x)‖ₑ ≤ _
    simpa only [ENNReal.ofReal_pow (le_max_of_le_left zero_le_one),ENNReal.ofReal_max,ENNReal.ofReal_one,ofReal_norm] using ENNReal.ofReal_le_ofReal hn
  · apply (mass_straightHomotopy_le _ b T hm μ hμ).trans
    have hFa : Measurable (F a) := ENNReal.measurable_ofReal.comp (hρ.comp (measurable_id.sub measurable_const))
    rw [show L a = ∫⁻ x, F a x ∂μ from rfl,←lintegral_const_mul _ hFa]
    apply lintegral_mono_ae
    filter_upwards [hD] with x hx
    have hmove : ‖unitBoxStage a n x-x‖ ≤ 4*(d:ℝ) := (he a ha' _ (boxScale_pos n) x).1
    exact mul_le_mul' (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hmove) hx

/-- With finite measures dominating a real current and its integral boundary,
all four mass estimates hold with integrable majorants for the centre. -/
theorem unitBox_relative_with_mass_measures {d k} (hk : k+1 < d) :
    ∃ C D : ℝ≥0∞, C ≠ ⊤ ∧ D ≠ ⊤ ∧ ∀ (R : Functional d (k+1)) (_hR : normal R)
      (_hi : integral (bdry R)) (b : ContDiffBump (0:E d)), support R ⊆ Metric.ball 0 b.rIn →
    ∀ (μ ν : Measure (E d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
    (∀ ω : Test d (k+1), ENNReal.ofReal |R ω| ≤ ∫⁻ x, ‖ω.val x‖ₑ ∂μ) →
    (∀ ω : Test d k, ENNReal.ofReal |bdry R ω| ≤ ∫⁻ x, ‖ω.val x‖ₑ ∂ν) →
    ∃ L J : E d → ℝ≥0∞, Measurable L ∧ Measurable J ∧
      (∫⁻ a in Metric.ball (0:E d) (1/2), L a) ≤ C*μ univ ∧
      (∫⁻ a in Metric.ball (0:E d) (1/2), J a) ≤ D*ν univ ∧
      ∀ᵐ a ∂volume.restrict (Metric.ball (0:E d) (1/2)),
      ∃ (P Q : Functional d (k+1)) (X : Functional d (k+2)),
      R = P+Q+bdry X ∧ normal P ∧ integral (bdry P) ∧ integral Q ∧ normal X ∧
      mass P ≤ L a ∧ mass (bdry P) ≤ J a ∧
      mass Q ≤ ENNReal.ofReal (4*(d:ℝ))*J a ∧ mass X ≤ ENNReal.ofReal (4*(d:ℝ))*L a ∧
      support P ⊆ Metric.cthickening (4*(d:ℝ)) (support R) ∧
      support Q ⊆ Metric.cthickening (4*(d:ℝ)) (support (bdry R)) ∧
      support X ⊆ Metric.cthickening (4*(d:ℝ)) (support R) := by
  have hk' : k < d := by omega
  obtain ⟨C,hC,h₁⟩ := unitBox_averaged_mass_bounds hk
  obtain ⟨D,hD,h₂⟩ := unitBox_averaged_mass_bounds hk'
  refine ⟨C,D,hC,hD,?_⟩
  intro R hR hi b hs μ ν _ _ hμ hν
  obtain ⟨L,hmL,hL,heL⟩ := h₁ R (mass_finite hR) b μ hμ
  obtain ⟨J,hmJ,hJ,heJ⟩ := h₂ (bdry R) (mass_finite (normal_bdry hR)) b ν hν
  refine ⟨L,J,hmL,hmJ,hL,hJ,?_⟩
  filter_upwards [heL,heJ,ae_unitBox_relative_deformation hk' hR hi b hs] with a l j h
  obtain ⟨P,Q,X,he,hP,hiP,hQ,hX,mp,mq,mx,sq,sx,sp,mb⟩ := h (Ultrafilter.of atTop) (Ultrafilter.of_le _)
    _ _ _ l.1 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top l.1) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top j.1)
    (fun n => (l.2 n).1) (fun n => (l.2 n).2) (fun n => (j.2 n).2)
  exact ⟨P,Q,X,he,hP,hiP,hQ,hX,mp,mb _ (fun n => (j.2 n).1),mq,mx,sp,sq,sx⟩

end FIFN.Euclidean
