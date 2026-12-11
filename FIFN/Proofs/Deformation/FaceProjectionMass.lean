module

public import FIFN.Proofs.Deformation.SmoothFaceProjection
public import FIFN.Proofs.Currents.CurrentRestriction
public import FIFN.Proofs.Currents.SmoothPush

/-! # Mass of the smooth radial deformations on a cubical face

The same center works for the current and its boundary throughout the
regularization. The constants do not depend on the shrinking cutoff or on
the mollifier.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology
namespace FIFN.Euclidean

/-- The mass of the pushforward of a restriction is bounded by the integral
of the appropriate power of the derivative against its mass measure. -/
theorem MassRepresentation.mass_push_restrict_le {d n k} {T : Functional d k} (m : MassRepresentation T)
    (s : Set (E d)) (hs : MeasurableSet s) (f : E d → E n) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (χ : E d → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (h₁ : ∀ x, |χ x| ≤ 1) :
    mass (pushWithCut f hf χ hχ hc (m.restrict s hs)) ≤ ∫⁻ x in s, ‖fderiv ℝ f x‖ₑ ^ k ∂m.μ := by
  refine iSup_le fun ω => iSup_le fun hω => ?_
  let η := pullTest f hf χ hχ hc ω
  apply (ENNReal.ofReal_le_ofReal (m.restrict_eval_bound s hs η)).trans
  rw [ofReal_integral_eq_lintegral_ofReal (test_integrable (m.μ.restrict s) η).norm
    (Filter.Eventually.of_forall fun x => norm_nonneg _)]
  apply lintegral_mono
  intro x
  have H : ‖η.val x‖ ≤ ‖fderiv ℝ f x‖ ^ k := by
    change ‖χ x • (ω.val (f x)).compContinuousLinearMap _‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    apply (mul_le_of_le_one_left (norm_nonneg _) (h₁ x)).trans
    apply ((ω.val (f x)).norm_compContinuousLinearMap_le _).trans
    simpa only [Fintype.card_fin] using
      mul_le_of_le_one_left (pow_nonneg (norm_nonneg (fderiv ℝ f x)) k) (hω (f x))
  simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using ENNReal.ofReal_le_ofReal H

/-- Map in the original coordinates of the cube of side two. -/
def smoothFaceMap {d} (a : E d) (δ : ℝ≥0) (b : ContDiffBump (0 : E d)) (x : E d) :=
  a + mollifyMap b (faceProjection (centeredFace a) (δ:ℝ)) (x-a)

theorem smoothFaceMap_smooth {d} {a : E d} (ha : ‖a‖ ≤ 1/2) {δ : ℝ≥0} (hδ : 0 < δ)
    (b : ContDiffBump (0 : E d)) : ContDiff ℝ (⊤ : ℕ∞) (smoothFaceMap a δ b) :=
  contDiff_const.add ((mollifyMap_smooth b (faceProjection_lip ha hδ).continuous).comp
    (contDiff_id.sub contDiff_const))

def distortionConstant (d : ℕ) : ℝ≥0 :=
  2 * (2*d+1) * (1 + 2*(2*d+1))

theorem smoothFaceMap_derivative_enorm {d} {a : E d} (ha : ‖a‖ ≤ 1/2) {δ : ℝ≥0} (hδ : 0 < δ)
    (b : ContDiffBump (0 : E d)) (hb : b.rOut ≤ (2*d+1 : ℝ) * δ) (x : E d) :
    ‖fderiv ℝ (smoothFaceMap a δ b) x‖ₑ ≤ (distortionConstant d : ℝ≥0∞) / ‖a-x‖ₑ := by
  have h := mollified_face_derivative ha hδ b hb (x-a)
  have hA : (distortionConstant d : ℝ≥0∞) ≠ 0 := by
    simp [distortionConstant]
  apply (ENNReal.le_div_iff_mul_le (Or.inr hA) (Or.inr ENNReal.coe_ne_top)).mpr
  change ‖fderiv ℝ (fun z => a + mollifyMap b (faceProjection (centeredFace a) (δ:ℝ)) (z-a)) x‖ₑ * _ ≤ _
  rw [fderiv_const_add,fderiv_comp_sub]
  rw [←ofReal_norm (fderiv ℝ _ _),←ofReal_norm (a-x),←ENNReal.ofReal_mul (norm_nonneg _),norm_sub_rev a x]
  have hA' : (distortionConstant d : ℝ) = 2*(2*(d:ℝ)+1)*(1+2*(2*d+1)) := by simp [distortionConstant]
  rw [←hA'] at h
  simpa only [mul_comm ‖x-a‖,ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal h

theorem MassRepresentation.mass_smoothFaceMap_le {d k} {T : Functional d k} (m : MassRepresentation T)
    (s : Set (E d)) (hs : MeasurableSet s) {a : E d} (ha : ‖a‖ ≤ 1/2)
    {δ : ℝ≥0} (hδ : 0 < δ) (b : ContDiffBump (0 : E d)) (hb : b.rOut ≤ (2*d+1 : ℝ)*δ)
    (χ : E d → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (h₁ : ∀ x, |χ x| ≤ 1) :
    mass (pushWithCut _ (smoothFaceMap_smooth ha hδ b) χ hχ hc (m.restrict s hs)) ≤
      (distortionConstant d : ℝ≥0∞)^k * ∫⁻ x in s, (‖a-x‖ₑ ^ k)⁻¹ ∂m.μ := by
  apply (m.mass_push_restrict_le s hs _ _ χ hχ hc h₁).trans
  have hm : Measurable (fun x : E d => (‖a-x‖ₑ ^ k)⁻¹) :=
    ((measurable_const.sub measurable_id).enorm.pow_const k).inv
  rw [←lintegral_const_mul _ hm]
  apply lintegral_mono
  intro x
  simpa only [div_eq_mul_inv,mul_pow,ENNReal.inv_pow] using
    pow_le_pow_left' (smoothFaceMap_derivative_enorm ha hδ b hb x) k

/-- A uniform mass bound simultaneously for the two restricted currents,
with the same smooth map at every regularization scale. -/
theorem exists_center_smooth_push_bounds {d q p : ℕ} (hq : q < d) (hp : p < d) :
    ∃ C : ℝ≥0, ∀ {T : Functional d q} {B : Functional d p}
      (m : MassRepresentation T) (b : MassRepresentation B),
      ∃ a : E d, ∃ ha : ‖a‖ ≤ 1/2, ∀ (δ : ℝ≥0) (hδ : 0 < δ) (φ : ContDiffBump (0 : E d)),
        φ.rOut ≤ (2*d+1 : ℝ)*δ → ∀ (χ : E d → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
          (hc : HasCompactSupport χ), (∀ x, |χ x| ≤ 1) →
        let F := centeredFace (0 : E d)
        let hF := (isClosed_centeredFace (0 : E d)).measurableSet
        mass (pushWithCut _ (smoothFaceMap_smooth ha hδ φ) χ hχ hc (m.restrict F hF)) ≤ C * m.μ F ∧
        mass (pushWithCut _ (smoothFaceMap_smooth ha hδ φ) χ hχ hc (b.restrict F hF)) ≤ C * b.μ F := by
  obtain ⟨K,hK⟩ := exists_center_in_cube hq hp
  let A := distortionConstant d
  refine ⟨max (A^q) (A^p) * K,?_⟩
  intro T B m b
  obtain ⟨a,ha,h₁,h₂⟩ := hK m.μ b.μ
  have hnorm := (mem_ball_zero_iff.mp ha).le
  refine ⟨a,hnorm,?_⟩
  intro δ hδ φ hφ χ hχ hc hbound
  constructor
  · apply (m.mass_smoothFaceMap_le _ _ hnorm hδ φ hφ χ hχ hc hbound).trans
    push_cast
    rw [mul_assoc]
    exact mul_le_mul' (le_max_left ..) h₁
  · apply (b.mass_smoothFaceMap_le _ _ hnorm hδ φ hφ χ hχ hc hbound).trans
    push_cast
    rw [mul_assoc]
    exact mul_le_mul' (le_max_right ..) h₂

end FIFN.Euclidean
