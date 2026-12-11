module

public import FIFN.Proofs.Deformation.SingularFaceMap

/-! # Smooth radial deformation relative to the boundary of a face

Remove smooth displacements smaller than twice the mollification error. On an
open neighbourhood of the frontier the resulting map is exactly the identity.
Rescaling a single bump keeps the derivative bound independent of the width.
-/
@[expose] public section
noncomputable section
open scoped NNReal ENNReal Topology
open Set Metric Filter
namespace FIFN.Euclidean

def displacementBump (d : ℕ) : ContDiffBump (0:E d) := ⟨2,3,by norm_num,by norm_num⟩

def smallDisplacement {d} (v : E d) := displacementBump d v • v

private theorem smooth_smallDisplacement {d} : ContDiff ℝ (⊤:ℕ∞) (@smallDisplacement d) :=
  (displacementBump d).contDiff.smul contDiff_id

theorem exists_smallDisplacement_lip (d : ℕ) :
    ∃ L, LipschitzWith L (@smallDisplacement d) :=
  ContDiff.lipschitzWith_of_hasCompactSupport (displacementBump d).hasCompactSupport.smul_right
    smooth_smallDisplacement (by simp)

def displacementLip (d : ℕ) : ℝ≥0 := (exists_smallDisplacement_lip d).choose

def scaledDisplacement {d} (r : ℝ) (v : E d) := r • smallDisplacement (r⁻¹ • v)

private theorem smooth_scaledDisplacement {d} (r : ℝ) : ContDiff ℝ (⊤:ℕ∞) (@scaledDisplacement d r) :=
  (contDiff_const (c := r)).smul (smooth_smallDisplacement.comp ((contDiff_const (c := r⁻¹)).smul contDiff_id))

private theorem scaledDisplacement_lip {d} {r : ℝ} (hr : 0 < r) :
    LipschitzWith (displacementLip d) (@scaledDisplacement d r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (exists_smallDisplacement_lip d).choose_spec.dist_le_mul (r⁻¹ • x) (r⁻¹ • y)
  simp only [scaledDisplacement,dist_smul₀,Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at *
  calc
    _ ≤ r * ((displacementLip d : ℝ) * (r⁻¹ * dist x y)) := mul_le_mul_of_nonneg_left h hr.le
    _ = _ := by field_simp [hr.ne']

private theorem scaledDisplacement_eq {d} {r : ℝ} (hr : 0 < r) {v : E d} (hv : ‖v‖ < 2*r) :
    scaledDisplacement r v = v := by
  have h : r⁻¹ • v ∈ closedBall (0:E d) (displacementBump d).rIn := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),←div_eq_inv_mul]
    exact (div_le_iff₀ hr).mpr hv.le
  simp [scaledDisplacement,smallDisplacement,(displacementBump d).one_of_mem_closedBall h,smul_smul,hr.ne']

private theorem norm_scaledDisplacement {d} {r : ℝ} (hr : 0 < r) (v : E d) :
    ‖scaledDisplacement r v‖ ≤ 3*r := by
  by_cases h : r⁻¹ • v ∈ ball (0:E d) (displacementBump d).rOut
  · have hv : ‖r⁻¹ • v‖ ≤ 3 := (mem_ball_zero_iff.mp h).le
    rw [scaledDisplacement,smallDisplacement,norm_smul,Real.norm_of_nonneg hr.le,norm_smul,
      Real.norm_of_nonneg (displacementBump d).nonneg,mul_comm 3 r]
    gcongr
    exact (mul_le_of_le_one_left (norm_nonneg _) (displacementBump d).le_one).trans hv
  · have hb := (displacementBump d).zero_of_le_dist (not_lt.mp (mt mem_ball.mp h))
    simp [scaledDisplacement,smallDisplacement,hb,hr.le]

def faceErrorScale (d n : ℕ) : ℝ := (1+2*(2*(d:ℝ)+1))*faceScale n

theorem faceErrorScale_pos (d n : ℕ) : 0 < faceErrorScale d n := by
  unfold faceErrorScale
  positivity [faceScale_pos n]

theorem faceErrorScale_tendsto (d : ℕ) : Tendsto (faceErrorScale d) atTop (𝓝 0) := by
  unfold faceErrorScale
  simpa using faceScale_tendsto_zero.const_mul (1+2*(2*(d:ℝ)+1))

def relativeFaceMap {d} (a : E d) (n : ℕ) (x : E d) :=
  faceMapSeq a n x - scaledDisplacement (faceErrorScale d n) (faceMapSeq a n x - x)

theorem relativeFaceMap_smooth {d} {a : E d} (ha : ‖a‖ ≤ 1/2) (n : ℕ) :
    ContDiff ℝ (⊤:ℕ∞) (relativeFaceMap a n) :=
  (faceMapSeq_smooth ha n).sub ((smooth_scaledDisplacement _).comp ((faceMapSeq_smooth ha n).sub contDiff_id))

theorem relativeFaceMap_tendsto {d} {a : E d} (ha : ‖a‖ ≤ 1/2) (x : E d) :
    Tendsto (fun n => relativeFaceMap a n x) atTop (𝓝 (singularFaceMap a x)) := by
  have h : Tendsto (fun n => scaledDisplacement (faceErrorScale d n) (faceMapSeq a n x-x)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_scaledDisplacement (faceErrorScale_pos d n) _)
    simpa using (faceErrorScale_tendsto d).const_mul 3
  simpa [relativeFaceMap] using (faceMapSeq_tendsto_all ha x).sub h

theorem relativeFaceMap_fixes_frontier {d} {a x : E d} (ha : ‖a‖ ≤ 1/2)
    (hx : x ∈ frontier (centeredFace (0:E d))) (n : ℕ) :
    relativeFaceMap a n =ᶠ[𝓝 x] id := by
  have h0 : centeredFace a ∈ 𝓝 0 := mem_of_superset (ball_mem_nhds _ (by norm_num : 0<(1/2:ℝ))) (centeredFace_inner ha)
  let e := Homeomorph.addLeft a
  have he : e ⁻¹' centeredFace (0:E d) = centeredFace a := by ext v; simp [e,centeredFace,add_comm]
  have hy : x-a ∈ frontier (centeredFace a) := by
    rw [←he,←e.preimage_frontier]
    change a+(x-a) ∈ frontier (centeredFace (0:E d))
    rwa [show a+(x-a) = x by abel]
  have herr := faceMapSeq_error ha n x
  rw [faceProjection_boundary (convex_centeredFace _) h0 (show (faceScale n:ℝ) ≤ 1 from faceScale_le_one n) hy,
    show a+(x-a) = x by abel,dist_eq_norm] at herr
  have hl : ‖faceMapSeq a n x-x‖ < 2*faceErrorScale d n := by
    change _ ≤ faceErrorScale d n at herr
    linarith [faceErrorScale_pos d n]
  have hcont := ((faceMapSeq_smooth ha n).continuous.sub continuous_id).norm
  filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hl)] with y hy'
  change faceMapSeq a n y - scaledDisplacement _ _ = y
  change ‖faceMapSeq a n y-y‖ < 2*faceErrorScale d n at hy'
  rw [scaledDisplacement_eq (faceErrorScale_pos d n) hy']; abel


def relativeDistortion (d : ℕ) : ℝ≥0 := (1+displacementLip d)*(1+distortionConstant d)

theorem relativeFaceMap_derivative {d} {a : E d} (ha : ‖a‖ ≤ 1/2) (n : ℕ) (x : E d) :
    ‖fderiv ℝ (relativeFaceMap a n) x‖ₑ ≤ (relativeDistortion d : ℝ≥0∞) * max 1 ‖a-x‖ₑ⁻¹ := by
  let f := faceMapSeq a n
  let g := @scaledDisplacement d (faceErrorScale d n)
  let A := fderiv ℝ f x
  let B := fderiv ℝ g (f x-x)
  have hf := (faceMapSeq_smooth ha n).differentiable (by simp) x
  have hg := (smooth_scaledDisplacement (d := d) (faceErrorScale d n)).differentiable (by simp) (f x-x)
  have hsub : HasFDerivAt (fun z => f z-z) (A-ContinuousLinearMap.id ℝ (E d)) x :=
    hf.hasFDerivAt.sub (hasFDerivAt_id x)
  have hcomp : HasFDerivAt (fun z => g (f z-z)) (B.comp (A-ContinuousLinearMap.id ℝ (E d))) x :=
    hg.hasFDerivAt.comp (f := fun z => f z-z) x hsub
  have hder : fderiv ℝ (relativeFaceMap a n) x = A - B.comp (A-ContinuousLinearMap.id ℝ (E d)) :=
    (hf.hasFDerivAt.sub hcomp).fderiv
  have hB : ‖B‖ ≤ displacementLip d := norm_fderiv_le_of_lipschitz ℝ (scaledDisplacement_lip (faceErrorScale_pos d n))
  have hI : ‖ContinuousLinearMap.id ℝ (E d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hreal : ‖fderiv ℝ (relativeFaceMap a n) x‖ ≤ (1+(displacementLip d:ℝ))*(1+‖A‖) := by
    rw [hder]
    apply (norm_sub_le ..).trans
    apply (add_le_add le_rfl (B.opNorm_comp_le _)).trans
    have hsub := (norm_sub_le A _).trans (add_le_add le_rfl hI)
    calc
      _ ≤ ‖A‖ + (displacementLip d : ℝ) * (‖A‖ + 1) :=
        add_le_add le_rfl (mul_le_mul hB hsub (norm_nonneg _) (displacementLip d).2)
      _ ≤ _ := by nlinarith
  let M := max (1:ℝ≥0∞) ‖a-x‖ₑ⁻¹
  have hA : ‖A‖ₑ ≤ (distortionConstant d : ℝ≥0∞)*M := by
    apply (smoothFaceMap_derivative_enorm ha (faceScale_pos n) _ (faceMollifier_radius d n) x).trans
    rw [div_eq_mul_inv]
    exact mul_le_mul_right (le_max_right ..) _
  rw [relativeDistortion,ENNReal.coe_mul,mul_assoc]
  have hcoef : ENNReal.ofReal (1+(displacementLip d : ℝ)) = 1 + (displacementLip d : ℝ≥0∞) := by
    simpa only [NNReal.coe_add,NNReal.coe_one,ENNReal.coe_add,ENNReal.coe_one] using
      (show ENNReal.ofReal ((1+displacementLip d : ℝ≥0):ℝ) = ((1+displacementLip d : ℝ≥0):ℝ≥0∞) from ENNReal.ofReal_coe_nnreal)
  apply (show ‖fderiv ℝ (relativeFaceMap a n) x‖ₑ ≤ ((1+displacementLip d : ℝ≥0):ℝ≥0∞)*(1+‖A‖ₑ) by
    simpa only [←ofReal_norm,ENNReal.ofReal_mul (show (0:ℝ) ≤ 1+displacementLip d by positivity),
      ENNReal.ofReal_add zero_le_one (norm_nonneg _),ENNReal.ofReal_one,ENNReal.coe_add,ENNReal.coe_one,
      hcoef] using ENNReal.ofReal_le_ofReal hreal).trans
  apply mul_le_mul_right
  simp only [ENNReal.coe_add,ENNReal.coe_one,add_mul,one_mul]
  exact add_le_add (le_max_left ..) hA

theorem relativeFaceMap_derivative_pow {d} {a : E d} (ha : ‖a‖ ≤ 1/2) (n p : ℕ) (x : E d) :
    ‖fderiv ℝ (relativeFaceMap a n) x‖ₑ^p ≤
      (relativeDistortion d : ℝ≥0∞)^p * (1 + (‖a-x‖ₑ^p)⁻¹) := by
  apply (pow_le_pow_left' (relativeFaceMap_derivative ha n x) p).trans
  rw [mul_pow]
  apply mul_le_mul_right
  rcases le_total ‖a-x‖ₑ⁻¹ 1 with h | h
  · rw [max_eq_left h,one_pow]; exact le_self_add
  · rw [max_eq_right h,ENNReal.inv_pow]; exact le_add_self

end FIFN.Euclidean
