module

public import FIFN.Proofs.Currents.CurrentRestriction
public import FIFN.Proofs.Slicing.KernelDifferentiation
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Cutting an arbitrary normal current by parallel hyperplanes

The slice is the extra boundary introduced by restriction to an open half-space.
A measurable majorant for its mass is obtained from the one-sided smooth kernels.
-/
@[expose] public section
noncomputable section
open scoped Classical ENNReal Topology
open Set MeasureTheory Filter ContinuousAlternatingMap
namespace FIFN.Euclidean

def halfSpace {d} (π : E d →L[ℝ] ℝ) (t : ℝ) := {x | π x < t}
theorem halfSpace_measurable {d} (π : E d →L[ℝ] ℝ) (t : ℝ) : MeasurableSet (halfSpace π t) :=
  measurableSet_lt π.continuous.measurable measurable_const

def halfCut {d} (π : E d →L[ℝ] ℝ) (t : ℝ) (n : ℕ) (x : E d) :=
  Real.smoothTransition (((n:ℝ)+1)*(t-π x))

theorem halfCut_smooth {d} (π : E d →L[ℝ] ℝ) (t : ℝ) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (halfCut π t n) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub π.contDiff))

theorem halfCut_le_one {d} (π : E d →L[ℝ] ℝ) (t : ℝ) (n : ℕ) (x : E d) : |halfCut π t n x| ≤ 1 :=
  (abs_of_nonneg (Real.smoothTransition.nonneg _)).le.trans (Real.smoothTransition.le_one _)

theorem halfCut_eventually {d} (π : E d →L[ℝ] ℝ) (t : ℝ) (x : E d) :
    (fun n => halfCut π t n x) =ᶠ[atTop] (fun _ => if x ∈ halfSpace π t then 1 else 0) := by
  by_cases h : π x < t
  · obtain ⟨N,hN⟩ := exists_nat_gt ((t-π x)⁻¹)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h₁ : 1 ≤ ((n:ℝ)+1)*(t-π x) := by
      apply (div_le_iff₀ (sub_pos.mpr h)).mp
      rw [one_div]; linarith [(show (N:ℝ) ≤ n by exact_mod_cast hn)]
    simp [halfCut,halfSpace,h,Real.smoothTransition.one_of_one_le h₁]
  · exact Eventually.of_forall fun n => by
      simp [halfSpace,h,halfCut,Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (n:ℝ)+1) (sub_nonpos.mpr (le_of_not_gt h)))]

def wedgeCovector {d} (π : E d →L[ℝ] ℝ) (k : ℕ) : Covector d k →L[ℝ] Covector d (k+1) :=
  alternatizeUncurryFinCLM ℝ (E d) ℝ ∘L ContinuousLinearMap.smulRightL ℝ (E d) (Covector d k) π

theorem timeKernel_nonneg (n : ℕ) (t s : ℝ) : 0 ≤ timeKernel n t s :=
  mul_nonneg (by positivity) Real.smoothTransition.monotone.deriv_nonneg

private theorem halfCut_deriv {d} (π : E d →L[ℝ] ℝ) (t : ℝ) (n : ℕ) (x : E d) :
    HasFDerivAt (halfCut π t n) ((-timeKernel n t (π x)) • π) x := by
  let N : ℝ := (n:ℝ)+1
  have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable_one.differentiableAt
    (x := N*(t-π x))).hasDerivAt.comp_hasFDerivAt x (((π.hasFDerivAt (x := x)).const_sub t).const_smul N)
  convert! h using 1
  ext v
  change -timeKernel n t (π x) * π v = _
  simp [timeKernel,transitionDensity,N]; ring

def cutErrorTest {d k} (π : E d →L[ℝ] ℝ) (t : ℝ) (n : ℕ) (ω : Test d k) : Test d (k+1) :=
  multiplyTest _ (halfCut_smooth π t n) (exterior ω) - exterior (multiplyTest _ (halfCut_smooth π t n) ω)

theorem cutErrorTest_value {d k} (π : E d →L[ℝ] ℝ) (t : ℝ) (n : ℕ) (ω : Test d k) (x : E d) :
    (cutErrorTest π t n ω).val x = timeKernel n t (π x) • wedgeCovector π k (ω.val x) := by
  let c := halfCut π t n
  let L := alternatizeUncurryFinCLM (n := k) ℝ (E d) ℝ
  have hD := ((halfCut_deriv π t n x).smul ((ω.property.1.differentiable (by simp)).differentiableAt.hasFDerivAt)).fderiv
  change c x • L (fderiv ℝ ω.val x) - L (fderiv ℝ (c • ω.val) x) = _
  rw [hD,map_add,map_smul]
  have e : ((-timeKernel n t (π x)) • π).smulRight (ω.val x) =
      (-timeKernel n t (π x)) • π.smulRight (ω.val x) := by
    ext v w
    change ((-timeKernel n t (π x)) * π v) * (ω.val x) w = (-timeKernel n t (π x)) * (π v * (ω.val x) w)
    ring
  rw [e,map_smul,neg_smul]
  change _ = timeKernel n t (π x) • L (π.smulRight (ω.val x))
  abel

namespace MassRepresentation
variable {d k} {T : Functional d (k+1)} (m : MassRepresentation T) (b : MassRepresentation (bdry T))

def cutSlice (π : E d →L[ℝ] ℝ) (t : ℝ) : Functional d k :=
  bdry (m.restrict (halfSpace π t) (halfSpace_measurable π t)) -
    b.restrict (halfSpace π t) (halfSpace_measurable π t)

theorem cutErrorTest_limit (π : E d →L[ℝ] ℝ) (t : ℝ) (ω : Test d k) :
    Tendsto (fun n => T (cutErrorTest π t n ω)) atTop (𝓝 (m.cutSlice b π t ω)) := by
  have HT := m.restrict_limit _ (halfSpace_measurable π t) _ (halfCut_smooth π t)
    (halfCut_le_one π t) (halfCut_eventually π t) (exterior ω)
  have HB := b.restrict_limit _ (halfSpace_measurable π t) _ (halfCut_smooth π t)
    (halfCut_le_one π t) (halfCut_eventually π t) ω
  simpa only [cutErrorTest,eval_test_sub,cutSlice,LinearMap.sub_apply,bdry,LinearMap.comp_apply] using HT.sub HB

end MassRepresentation

/-- At fixed spatial position the cut kernel integrates to one over all cutting levels. -/
theorem timeKernel_lintegral_levels (n : ℕ) (s : ℝ) :
    ∫⁻ t, ENNReal.ofReal (timeKernel n t s) = 1 := by
  have hrefl (t : ℝ) : timeKernel n t s = timeKernel n (-s) (-t) := by
    unfold timeKernel; rw [neg_sub_neg]
  simp_rw [hrefl]
  rw [lintegral_neg_eq_self (fun u => ENNReal.ofReal (timeKernel n (-s) u)),←ofReal_integral_eq_lintegral_ofReal (timeKernel_integrable n (-s))
    (Eventually.of_forall (timeKernel_nonneg n (-s))),timeKernel_integral,ENNReal.ofReal_one]

namespace MassRepresentation
variable {d k} {T : Functional d (k+1)} (m : MassRepresentation T) (b : MassRepresentation (bdry T))

def stripBound (π : E d →L[ℝ] ℝ) (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ‖wedgeCovector π k‖ * ∫⁻ x, ENNReal.ofReal (timeKernel n t (π x)) ∂m.μ

private theorem kernel_measurable (π : E d →L[ℝ] ℝ) (n : ℕ) :
    Measurable (fun p : ℝ × E d => ENNReal.ofReal (timeKernel n p.1 (π p.2))) :=
  ENNReal.continuous_ofReal.measurable.comp ((continuous_const.mul (transitionDensity_smooth.continuous.comp
    (continuous_const.mul (continuous_fst.sub (π.continuous.comp continuous_snd))))).measurable)

theorem stripBound_measurable (π : E d →L[ℝ] ℝ) (n : ℕ) : Measurable (m.stripBound π n) :=
  measurable_const.mul ((kernel_measurable π n).lintegral_prod_right')

theorem lintegral_stripBound (π : E d →L[ℝ] ℝ) (n : ℕ) :
    ∫⁻ t, m.stripBound π n t = ENNReal.ofReal ‖wedgeCovector π k‖ * mass T := by
  let f (p : ℝ × E d) := ENNReal.ofReal (timeKernel n p.1 (π p.2))
  have hf : Measurable f := kernel_measurable π n
  rw [show m.stripBound π n = (fun t => _ * ∫⁻ x, f (t,x) ∂m.μ) from rfl,
    lintegral_const_mul _ hf.lintegral_prod_right',←lintegral_prod _ hf.aemeasurable,
    lintegral_prod_symm _ hf.aemeasurable]
  simp [f,timeKernel_lintegral_levels,m.total]

theorem mass_cutSlice_le (π : E d →L[ℝ] ℝ) (t : ℝ) :
    mass (m.cutSlice b π t) ≤ liminf (fun n => m.stripBound π n t) atTop := by
  apply iSup_le fun ω => iSup_le fun hω => ?_
  have hconv := (ENNReal.continuous_ofReal.tendsto _).comp ((m.cutErrorTest_limit b π t ω).abs)
  calc
    _ = liminf (fun n => ENNReal.ofReal |T (cutErrorTest π t n ω)|) atTop := hconv.liminf_eq.symm
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun n => by
      let η := cutErrorTest π t n ω
      have h := (m.action.le_opNorm (testL1 m.μ η)).trans (mul_le_of_le_one_left (norm_nonneg _) m.contractive)
      rw [m.agrees] at h
      have he : ‖testL1 m.μ η‖ = ∫ x, ‖η.val x‖ ∂m.μ := by
        rw [L1.norm_eq_integral_norm]; apply integral_congr_ae
        filter_upwards [(test_integrable m.μ η).coeFn_toL1] with x hx using congrArg norm hx
      rw [he] at h
      apply (ENNReal.ofReal_le_ofReal h).trans
      rw [ofReal_integral_eq_lintegral_ofReal (test_integrable m.μ η).norm (Eventually.of_forall fun x => norm_nonneg _)]
      unfold stripBound
      have hmeas : Measurable (fun x => ENNReal.ofReal (timeKernel n t (π x))) :=
        ENNReal.continuous_ofReal.measurable.comp ((timeKernel_continuous n t).measurable.comp π.continuous.measurable)
      rw [←lintegral_const_mul _ hmeas]
      apply lintegral_mono
      intro x
      change ENNReal.ofReal ‖(cutErrorTest π t n ω).val x‖ ≤
        ENNReal.ofReal ‖wedgeCovector π k‖ * ENNReal.ofReal (timeKernel n t (π x))
      rw [←ENNReal.ofReal_mul (norm_nonneg (wedgeCovector π k)),cutErrorTest_value,norm_smul,
        Real.norm_of_nonneg (timeKernel_nonneg ..),mul_comm ‖wedgeCovector π k‖]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (((wedgeCovector π k).le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hω x))) (timeKernel_nonneg ..))

/-- Integrated boundary cost for cutting a normal current in any linear direction. -/
theorem lintegral_mass_cutSlice (π : E d →L[ℝ] ℝ) :
    ∫⁻ t, mass (m.cutSlice b π t) ≤ ENNReal.ofReal ‖wedgeCovector π k‖ * mass T := by
  apply (lintegral_mono (m.mass_cutSlice_le b π)).trans
  apply (lintegral_liminf_le (m.stripBound_measurable π)).trans
  simp only [m.lintegral_stripBound,liminf_const,le_refl]

theorem support_restrict_halfSpace {j : ℕ} {S : Functional d j} (m : MassRepresentation S) (π : E d →L[ℝ] ℝ) (t : ℝ) :
    support (m.restrict (halfSpace π t) (halfSpace_measurable π t)) ⊆ support S := by
  intro x hx
  by_contra h
  obtain ⟨U,hU,hxU,hvan⟩ := (notMem_support_iff S x).mp h
  apply (notMem_support_iff _ x).mpr ⟨U,hU,hxU,?_⟩ hx
  intro ω hω
  have hlim := m.restrict_limit _ (halfSpace_measurable π t) _ (halfCut_smooth π t)
    (halfCut_le_one π t) (halfCut_eventually π t) ω
  apply tendsto_nhds_unique hlim
  apply (tendsto_const_nhds (x := (0:ℝ))).congr'
  exact Eventually.of_forall fun n => (hvan _ ((tsupport_smul_subset_right (halfCut π t n) ω.val).trans hω)).symm

include b in
/-- For almost every level the half-space restriction is a compact normal current. -/
theorem ae_normal_restrict_halfSpace (hT : normal T) (π : E d →L[ℝ] ℝ) :
    ∀ᵐ t : ℝ, normal (m.restrict (halfSpace π t) (halfSpace_measurable π t)) := by
  let B (t : ℝ) := liminf (fun n => m.stripBound π n t) atTop
  have hB : Measurable B := Measurable.liminf (m.stripBound_measurable π)
  have hI : ∫⁻ t, B t ≤ ENNReal.ofReal ‖wedgeCovector π k‖ * mass T := by
    apply (lintegral_liminf_le (m.stripBound_measurable π)).trans
    simp only [m.lintegral_stripBound,liminf_const,le_refl]
  have hf := ae_lt_top hB (hI.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (mass_finite hT).lt_top)).ne
  filter_upwards [hf] with t ht
  let s := halfSpace π t
  have hs := halfSpace_measurable π t
  have hcut : mass (m.cutSlice b π t) < ⊤ := (m.mass_cutSlice_le b π t).trans_lt ht
  refine ⟨(support_compact hT).of_isClosed_subset (isClosed_support _) (m.support_restrict_halfSpace π t),
    (m.mass_restrict s hs).trans_ne (measure_ne_top m.μ s),?_⟩
  have he : bdry (m.restrict s hs) = m.cutSlice b π t + b.restrict s hs := (sub_add_cancel ..).symm
  rw [he]
  apply ne_top_of_le_ne_top _ (mass_add ..)
  exact ENNReal.add_ne_top.mpr ⟨hcut.ne,(b.mass_restrict s hs).trans_ne (measure_ne_top b.μ s)⟩

/-- The extra boundary is supported on the cutting hyperplane itself. -/
theorem support_cutSlice_level (π : E d →L[ℝ] ℝ) (t : ℝ) :
    support (m.cutSlice b π t) ⊆ {x | π x = t} := by
  intro x hx
  by_contra h
  have dω (ω : Test d k) : tsupport (exterior ω).val ⊆ tsupport ω.val :=
    (tsupport_comp_subset (g := alternatizeUncurryFinCLM (n := k) ℝ (E d) ℝ) (map_zero _) _).trans
      (tsupport_fderiv_subset ℝ)
  rcases lt_or_gt_of_ne (show π x ≠ t from h) with hlt | hgt
  · apply (notMem_support_iff _ x).mpr ⟨halfSpace π t,isOpen_lt π.continuous continuous_const,hlt,?_⟩ hx
    intro ω hω
    change m.restrict _ _ (exterior ω) - b.restrict _ _ ω = 0
    rw [m.restrict_eval_of_tsupport_subset _ _ _ ((dω ω).trans hω),b.restrict_eval_of_tsupport_subset _ _ _ hω]
    exact sub_self _
  · apply (notMem_support_iff _ x).mpr ⟨{y | t < π y},isOpen_lt continuous_const π.continuous,hgt,?_⟩ hx
    intro ω hω
    have hd : Disjoint (tsupport ω.val) (halfSpace π t) :=
      Set.disjoint_left.mpr fun y hy hcut => (show t < π y from hω hy).asymm (show π y < t from hcut)
    change m.restrict _ _ (exterior ω) - b.restrict _ _ ω = 0
    rw [m.restrict_eval_of_tsupport_disjoint _ _ _ (hd.mono_left (dω ω)),b.restrict_eval_of_tsupport_disjoint _ _ _ hd,sub_zero]

theorem ae_normal_cutSlice (hT : normal T) (π : E d →L[ℝ] ℝ) :
    ∀ᵐ t : ℝ, normal (m.cutSlice b π t) := by
  have hS := normal_bdry hT
  have hD : ∀ᵐ t : ℝ, normal (b.restrict (halfSpace π t) (halfSpace_measurable π t)) := by
    cases k with
    | zero =>
      exact Eventually.of_forall fun t => ⟨(support_compact hS).of_isClosed_subset (isClosed_support _)
        (b.support_restrict_halfSpace π t), (b.mass_restrict _ _).trans_ne (measure_ne_top _ _)⟩
    | succ j => exact b.ae_normal_restrict_halfSpace (exists_massRepresentation _ (normal_bdry hS)).some hS π
  filter_upwards [m.ae_normal_restrict_halfSpace b hT π,hD] with t h₁ h₂
  exact normal_sub (normal_bdry h₁) h₂

end MassRepresentation
end FIFN.Euclidean
