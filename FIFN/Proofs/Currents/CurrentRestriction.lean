module

public import FIFN.Proofs.Currents.MassMeasure
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Borel restrictions of normal currents and mass on a partition

Restricting the action to a Borel set always gives a finite-mass current.
Normality of a restriction requires a separate boundary estimate.
-/
@[expose] public section
noncomputable section
open scoped Classical ENNReal Topology
open Set MeasureTheory Filter
namespace FIFN.Euclidean

theorem test_integrable {d k} (μ : Measure (E d)) [IsFiniteMeasure μ] (ω : Test d k) :
    Integrable ω.val μ := ω.property.1.continuous.integrable_of_hasCompactSupport ω.property.2

def testL1 {d k} (μ : Measure (E d)) [IsFiniteMeasure μ] :
    Test d k →ₗ[ℝ] (E d →₁[μ] Covector d k) where
  toFun ω := (test_integrable μ ω).toL1 ω.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem norm_toL1_integral {d k} {μ : Measure (E d)} {f : E d → Covector d k} (hf : Integrable f μ) :
    ‖hf.toL1 f‖ = ∫ x, ‖f x‖ ∂μ := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toL1] with x hx using congrArg norm hx

/-- A realization of a current on integrable covector fields. -/
structure MassRepresentation {d k} (T : Functional d k) where
  μ : Measure (E d)
  finite : IsFiniteMeasure μ
  total : μ univ = mass T
  action : (E d →₁[μ] Covector d k) →L[ℝ] ℝ
  contractive : ‖action‖ ≤ 1
  agrees : ∀ ω : Test d k, action (@testL1 d k μ finite ω) = T ω

attribute [instance] MassRepresentation.finite

private theorem extend_contractive {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (J : V →ₗ[ℝ] W) (T : V →ₗ[ℝ] ℝ)
    (hJ : ∀ ω, ‖T ω‖ ≤ ‖J ω‖) :
    ∃ G : W →L[ℝ] ℝ, ‖G‖ ≤ 1 ∧ ∀ ω, G (J ω) = T ω := by
  have hker : J.ker ≤ T.ker := by
    intro ω hω
    exact norm_le_zero_iff.mp ((hJ ω).trans_eq (by rw [show J ω = 0 from hω,norm_zero]))
  let A := (J.ker.liftQ T hker).comp J.quotKerEquivRange.symm.toLinearMap
  have hA (ω : V) : A (J.rangeRestrict ω) = T ω := by
    change J.ker.liftQ T hker (J.quotKerEquivRange.symm ⟨J ω,_⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image]; rfl
  have ha (v : J.range) : ‖A v‖ ≤ 1 * ‖v‖ := by
    obtain ⟨ω,hω⟩ := v.property
    have he : J.rangeRestrict ω = v := Subtype.ext hω
    rw [←he,hA,one_mul]; exact hJ ω
  let a := A.mkContinuous 1 ha
  obtain ⟨G,hG,hnorm⟩ := exists_extension_norm_eq J.range a
  exact ⟨G,hnorm.trans_le (a.opNorm_le_bound zero_le_one ha),
    fun ω => (hG (J.rangeRestrict ω)).trans (hA ω)⟩

theorem exists_massRepresentation {d k} (T : Functional d k) (hn : normal T) :
    Nonempty (MassRepresentation T) := by
  obtain ⟨μ,hμ,ht,hb⟩ := exists_massMeasure T hn
  let : IsFiniteMeasure μ := hμ
  obtain ⟨A,hA,hrep⟩ := extend_contractive (testL1 μ) T (fun ω =>
    (hb ω).trans_eq (norm_toL1_integral (test_integrable μ ω)).symm)
  exact ⟨⟨μ,hμ,ht,A,hA,hrep⟩⟩

namespace MassRepresentation
variable {d k} {T : Functional d k} (m : MassRepresentation T)

def cutField (s : Set (E d)) (hs : MeasurableSet s) (ω : Test d k) : E d →₁[m.μ] Covector d k :=
  ((test_integrable m.μ ω).indicator hs).toL1 (s.indicator ω.val)

private theorem cutField_ae (s : Set (E d)) (hs : MeasurableSet s) (ω : Test d k) :
    ⇑(m.cutField s hs ω) =ᵐ[m.μ] s.indicator ω.val := Integrable.coeFn_toL1 _

def restrictedTest (s : Set (E d)) (hs : MeasurableSet s) :
    Test d k →ₗ[ℝ] (E d →₁[m.μ] Covector d k) where
  toFun := m.cutField s hs
  map_add' ω η := by
    apply Lp.ext
    filter_upwards [m.cutField_ae s hs (ω+η),m.cutField_ae s hs ω,m.cutField_ae s hs η,
      Lp.coeFn_add (m.cutField s hs ω) (m.cutField s hs η)] with x h he hf hsum
    rw [h,hsum,Pi.add_apply,he,hf]; by_cases hx : x∈s <;> simp [hx]
  map_smul' c ω := by
    apply Lp.ext
    filter_upwards [m.cutField_ae s hs (c • ω),m.cutField_ae s hs ω,
      Lp.coeFn_smul c (m.cutField s hs ω)] with x h he hsm
    change (m.cutField s hs (c • ω)) x = ((c • m.cutField s hs ω) : E d →₁[m.μ] Covector d k) x
    rw [h,hsm,Pi.smul_apply,he]; by_cases hx : x∈s <;> simp [hx]

def restrict (s : Set (E d)) (hs : MeasurableSet s) : Functional d k :=
  m.action.toLinearMap.comp (m.restrictedTest s hs)

theorem restrict_eval_of_tsupport_subset (s : Set (E d)) (hs : MeasurableSet s)
    (ω : Test d k) (hω : tsupport ω.val ⊆ s) : m.restrict s hs ω = T ω := by
  rw [←m.agrees ω]
  apply congrArg m.action
  apply Lp.ext
  filter_upwards [m.cutField_ae s hs ω,(test_integrable m.μ ω).coeFn_toL1] with x hx hy
  change m.cutField s hs ω x = ((test_integrable m.μ ω).toL1 _) x
  rw [hx,hy]
  by_cases h : x ∈ s
  · simp [h]
  · simp [h,image_eq_zero_of_notMem_tsupport (fun h' => h (hω h'))]

theorem restrict_eval_of_tsupport_disjoint (s : Set (E d)) (hs : MeasurableSet s)
    (ω : Test d k) (hω : Disjoint (tsupport ω.val) s) : m.restrict s hs ω = 0 := by
  suffices hz : m.cutField s hs ω = 0 by change m.action (m.cutField s hs ω) = 0; rw [hz,map_zero]
  apply Lp.ext
  filter_upwards [m.cutField_ae s hs ω,Lp.coeFn_zero (p := 1) (μ := m.μ) (E := Covector d k)] with x hx hy
  rw [hx,hy]
  by_cases h : x ∈ s
  · simp [h,image_eq_zero_of_notMem_tsupport (fun h' => Set.disjoint_left.mp hω h' h)]
  · simp [h]

theorem restrict_univ : m.restrict univ MeasurableSet.univ = T := by
  ext ω
  rw [←m.agrees ω]
  apply congrArg m.action
  apply Lp.ext
  exact (by simpa only [Set.indicator_univ] using m.cutField_ae univ MeasurableSet.univ ω : ⇑(m.cutField univ MeasurableSet.univ ω) =ᵐ[m.μ] ω.val).trans (test_integrable m.μ ω).coeFn_toL1.symm

theorem restrict_union {s t : Set (E d)} (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t) :
    m.restrict (s∪t) (hs.union ht) = m.restrict s hs + m.restrict t ht := by
  ext ω
  change m.action _ = m.action _ + m.action _
  rw [←map_add]
  apply congrArg m.action
  apply Lp.ext
  filter_upwards [m.cutField_ae _ (hs.union ht) ω,m.cutField_ae s hs ω,m.cutField_ae t ht ω,
    Lp.coeFn_add (m.cutField s hs ω) (m.cutField t ht ω)] with x hu h₁ h₂ hsum
  change (m.cutField (s ∪ t) (hs.union ht) ω) x = ((m.cutField s hs ω + m.cutField t ht ω) : E d →₁[m.μ] Covector d k) x
  rw [hu,hsum,Pi.add_apply,h₁,h₂,Set.indicator_union_of_disjoint hd]

theorem restrict_eval_bound (s : Set (E d)) (hs : MeasurableSet s) (ω : Test d k) :
    |m.restrict s hs ω| ≤ ∫ x in s, ‖ω.val x‖ ∂m.μ := by
  have h := (m.action.le_opNorm (m.restrictedTest s hs ω)).trans
    (mul_le_of_le_one_left (norm_nonneg _) m.contractive)
  have he : ‖m.restrictedTest s hs ω‖ = ∫ x in s, ‖ω.val x‖ ∂m.μ := by
    rw [L1.norm_eq_integral_norm,←integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [m.cutField_ae s hs ω] with x hx
    change ‖m.cutField s hs ω x‖ = _
    rw [hx]; by_cases h : x∈s <;> simp [h]
  exact h.trans_eq he

theorem mass_restrict_le (s : Set (E d)) (hs : MeasurableSet s) : mass (m.restrict s hs) ≤ m.μ s := by
  refine iSup_le fun ω => iSup_le fun hω => ?_
  have h := m.restrict_eval_bound s hs ω
  have hm := setIntegral_mono_on (test_integrable m.μ ω).norm.integrableOn
    (integrable_const (μ := m.μ.restrict s) (1 : ℝ)) hs (fun x _ => hω x)
  rw [setIntegral_const,smul_eq_mul,mul_one] at hm
  exact (ENNReal.ofReal_le_ofReal (h.trans hm)).trans_eq (ENNReal.ofReal_toReal (measure_ne_top m.μ s))

/-- Both pieces retain exactly their share of the mass, so cutting does not
increase the total mass. This identity concerns the pieces themselves. -/
theorem mass_restrict_add_compl (s : Set (E d)) (hs : MeasurableSet s) :
    mass (m.restrict s hs) + mass (m.restrict sᶜ hs.compl) = mass T := by
  have he := m.restrict_union hs hs.compl disjoint_compl_right
  have he' : T = _ := (m.restrict_univ).symm.trans ((by congr 1; exact (union_compl_self s).symm : m.restrict univ _ = m.restrict (s∪sᶜ) _).trans he)
  apply le_antisymm
  · exact (add_le_add (m.mass_restrict_le s hs) (m.mass_restrict_le sᶜ hs.compl)).trans_eq
      ((measure_add_measure_compl hs).trans m.total)
  · conv_lhs => rw [he']
    exact mass_add ..

theorem mass_restrict (s : Set (E d)) (hs : MeasurableSet s) : mass (m.restrict s hs) = m.μ s := by
  apply le_antisymm (m.mass_restrict_le s hs)
  apply (ENNReal.add_le_add_iff_right (measure_ne_top m.μ sᶜ)).mp
  rw [measure_add_measure_compl hs,m.total,←m.mass_restrict_add_compl s hs]
  exact add_le_add le_rfl (m.mass_restrict_le _ hs.compl)

theorem support_restrict_subset_closure (s : Set (E d)) (hs : MeasurableSet s) :
    support (m.restrict s hs) ⊆ closure s := by
  intro x hx
  by_contra h
  apply (notMem_support_iff _ _).mpr ⟨(closure s)ᶜ,isClosed_closure.isOpen_compl,h,?_⟩ hx
  intro ω hω
  change m.action _ = 0
  suffices m.restrictedTest s hs ω = 0 by rw [this,map_zero]
  have hz : s.indicator ω.val = 0 := by
    funext y
    by_cases hy : y∈s
    · rw [indicator_of_mem hy]
      exact image_eq_zero_of_notMem_tsupport (fun h' => hω h' (subset_closure hy))
    · simp [hy]
  apply Lp.ext
  exact (m.cutField_ae s hs ω).trans (hz ▸ (Lp.coeFn_zero (p := 1) (μ := m.μ) (E := Covector d k)).symm)

set_option maxHeartbeats 500000 in
/-- Smooth scalar approximations of a Borel indicator converge on every test
form. The representation need only be fixed during the approximation. -/
theorem restrict_limit (s : Set (E d)) (hs : MeasurableSet s)
    (g : ℕ → E d → ℝ) (hg : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (g n))
    (hb : ∀ n x, |g n x| ≤ 1) (he : ∀ x, (fun n => g n x) =ᶠ[atTop] (fun _ => if x∈s then 1 else 0))
    (ω : Test d k) :
    Tendsto (fun n => T (multiplyTest (g n) (hg n) ω)) atTop (𝓝 (m.restrict s hs ω)) := by
  let η n := multiplyTest (g n) (hg n) ω
  let u n := testL1 m.μ (η n)
  let v := m.cutField s hs ω
  suffices H : Tendsto u atTop (𝓝 v) by
    have h := m.action.continuous.continuousAt.tendsto.comp H
    change Tendsto (fun n => T (η n)) atTop (𝓝 (m.action v))
    simpa only [Function.comp_def,u,m.agrees] using h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let F (n : ℕ) (x : E d) := ‖(η n).val x - s.indicator ω.val x‖
  have norm_eq (n) : ‖u n - v‖ = ∫ x, F n x ∂m.μ := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (u n) v,(test_integrable m.μ (η n)).coeFn_toL1,m.cutField_ae s hs ω] with x hx hy hz
    change ‖(u n-v) x‖ = ‖(η n).val x - s.indicator ω.val x‖
    rw [hx,Pi.sub_apply,show u n x = (η n).val x from hy,show v x = _ from hz]
  change Tendsto (fun n => ‖u n-v‖) atTop (𝓝 0)
  simp only [norm_eq]
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) m.μ := by
    exact ((test_integrable m.μ (η n)).sub ((test_integrable m.μ ω).indicator hs)).norm.aestronglyMeasurable
  have hbound (n : ℕ) (x : E d) : ‖F n x‖ ≤ 2 * ‖ω.val x‖ := by
    change ‖(‖(η n).val x - s.indicator ω.val x‖ : ℝ)‖ ≤ _
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h₁ : ‖(η n).val x‖ ≤ ‖ω.val x‖ := by
      change ‖g n x • ω.val x‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb n x)
    have h₂ : ‖s.indicator ω.val x‖ ≤ ‖ω.val x‖ := by by_cases hx : x∈s <;> simp [hx]
    exact (norm_sub_le ((η n).val x) (s.indicator ω.val x)).trans
      ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)
  have hlim (x : E d) : Tendsto (fun n => F n x) atTop (𝓝 0) := by
    apply (tendsto_const_nhds (x := (0:ℝ))).congr'
    filter_upwards [he x] with n hn
    change (0:ℝ) = ‖g n x • ω.val x - s.indicator ω.val x‖
    by_cases hx : x∈s <;> simp [hn,hx]
  have H := tendsto_integral_of_dominated_convergence (F := F) (μ := m.μ) (f := fun _ => (0:ℝ))
    (fun x => 2 * ‖ω.val x‖) hmeas ((test_integrable m.μ ω).norm.const_mul 2)
    (fun n => Eventually.of_forall (hbound n)) (Eventually.of_forall hlim)
  simpa only [integral_const, smul_zero] using H

end MassRepresentation
end FIFN.Euclidean
