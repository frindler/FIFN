module

public import FIFN.Proofs.Deformation.FaceProjection
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Smooth approximations to one step of cubical deformation

Convolution makes the regularized radial projection act on the project's smooth
test forms. The derivative estimate below is uniform as the cutoff and the
radius of the mollifier tend to zero together.
-/
@[expose] public section
noncomputable section
open MeasureTheory Metric Filter Set ContinuousLinearMap
open scoped NNReal ENNReal Topology Convolution
namespace FIFN.Euclidean

def mollifyMap {d n} (b : ContDiffBump (0 : E d)) (f : E d → E n) : E d → E n :=
  b.normed volume ⋆[lsmul ℝ ℝ,volume] f

theorem mollifyMap_smooth {d n} (b : ContDiffBump (0 : E d)) {f : E d → E n} (hf : Continuous f) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifyMap b f) :=
  b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed hf.locallyIntegrable

theorem dist_mollifyMap_le {d n} (b : ContDiffBump (0 : E d)) {f : E d → E n}
    (hf : Continuous f) {x y : E d} {A : ℝ}
    (h : ∀ z ∈ ball (0 : E d) b.rOut, dist (f (x-z)) (f (y-z)) ≤ A) :
    dist (mollifyMap b f x) (mollifyMap b f y) ≤ A := by
  have hi (v : E d) : Integrable (fun z => b.normed volume z • f (v-z)) volume :=
    b.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) b.continuous_normed hf.locallyIntegrable v
  rw [dist_eq_norm]
  simp only [mollifyMap,convolution_def,lsmul_apply]
  rw [←MeasureTheory.integral_sub (hi x) (hi y)]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ z, b.normed volume z * A := by
      apply integral_mono ((hi x).sub (hi y)).norm (b.integrable_normed.mul_const A)
      intro z
      change ‖b.normed volume z • f (x-z) - b.normed volume z • f (y-z)‖ ≤ b.normed volume z * A
      rw [←smul_sub,norm_smul,Real.norm_of_nonneg (b.nonneg_normed _)]
      by_cases hz : z ∈ ball (0 : E d) b.rOut
      · exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using h z hz) (b.nonneg_normed _)
      · have he : b.normed volume z = 0 := by
          by_contra hn
          exact hz (b.support_normed_eq (μ := volume) ▸ (show z ∈ Function.support (b.normed volume) from hn))
        simp [he]
    _ = A := by rw [integral_mul_const,b.integral_normed,one_mul]

theorem mollifyMap_error {d n} (b : ContDiffBump (0 : E d)) {f : E d → E n}
    {L : ℝ≥0} (hf : LipschitzWith L f) (x : E d) :
    dist (mollifyMap b f x) (f x) ≤ (L:ℝ) * b.rOut := by
  apply b.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
  exact fun y hy => (hf.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le L.2)

theorem faceProjection_lip {d} {a : E d} (ha : ‖a‖ ≤ 1/2) {δ : ℝ≥0} (hδ : 0 < δ) :
    LipschitzWith ((1 + (2*d+1) / (1/2)) / δ) (faceProjection (centeredFace a) (δ:ℝ)) := by
  apply lipschitzWith_faceProjection (convex_centeredFace a) (by norm_num) _ (by positivity) _ hδ
  · simpa using centeredFace_inner ha
  · simpa using centeredFace_outer ha

/-- After mollification, the inverse-distance bound on the derivative still
holds with a dimensional constant independent of the regularization scales. -/
theorem mollified_face_derivative {d} {a : E d} (ha : ‖a‖ ≤ 1/2) {δ : ℝ≥0} (hδ : 0 < δ)
    (b : ContDiffBump (0 : E d)) (hb : b.rOut ≤ (2*d+1 : ℝ) * δ) (x : E d) :
    ‖x‖ * ‖fderiv ℝ (mollifyMap b (faceProjection (centeredFace a) (δ:ℝ))) x‖ ≤
      2*(2*(d:ℝ)+1)*(1 + 2*(2*d+1)) := by
  let R : ℝ := 2*d+1
  let A : ℝ := 2*R*(1+2*R)
  let S := centeredFace a
  let P := faceProjection S (δ:ℝ)
  have hR : 0 < R := by dsimp [R]; positivity
  by_cases hx : x=0
  · rw [hx,norm_zero,zero_mul]; positivity
  have hx' := norm_pos_iff.mpr hx
  have hL := faceProjection_lip ha hδ
  suffices HD : ‖fderiv ℝ (mollifyMap b P) x‖ ≤ A / ‖x‖ by
    simpa only [mul_comm ‖x‖] using (le_div_iff₀ hx').mp HD
  apply norm_fderiv_le_of_lip' ℝ (by dsimp [A]; positivity)
  apply Eventually.of_forall
  intro y
  rw [←dist_eq_norm,←dist_eq_norm]
  apply dist_mollifyMap_le b hL.continuous
  intro z hz
  let D := max (gauge S (x-z)) (δ:ℝ)
  have hρ : ‖x-z‖ ≤ D * R := by
    have hlow := le_gauge_of_subset_closedBall (x := x-z)
      ((absorbent_ball_zero (by norm_num : 0 < (1/2:ℝ))).mono (centeredFace_inner ha))
      hR.le (centeredFace_outer ha)
    exact ((div_le_iff₀ hR).mp hlow).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hR.le)
  have hscale : ‖x‖ ≤ 2*R*D := by
    have hz' := (mem_ball_zero_iff.mp hz).le.trans hb
    have htriangle : ‖x‖ ≤ ‖x-z‖ + ‖z‖ := by simpa using norm_add_le (x-z) z
    have hδD : (δ:ℝ) ≤ D := le_max_right ..
    nlinarith [mul_le_mul_of_nonneg_left hδD hR.le]
  have hbase := scaled_dist_faceProjection_le (r := 1/2) (convex_centeredFace a) (by norm_num)
    (by simpa using centeredFace_inner ha) hR (centeredFace_outer ha) (show (0:ℝ) < δ from hδ) (x-z) (y-z)
  have hdist : D * dist (P (x-z)) (P (y-z)) ≤ (1+2*R) * dist y x := by
    have he : dist (x-z) (y-z) = dist y x := by
      rw [dist_comm y x,dist_eq_norm,dist_eq_norm]
      congr 1
      abel
    simpa [D,P,S,he,div_eq_mul_inv,mul_comm R] using hbase
  rw [dist_comm (P (y-z)),div_mul_eq_mul_div,le_div_iff₀ hx',mul_comm _ ‖x‖]
  calc
    _ ≤ (2*R*D) * dist (P (x-z)) (P (y-z)) := mul_le_mul_of_nonneg_right hscale dist_nonneg
    _ ≤ (2*R) * ((1+2*R) * dist y x) := by rw [mul_assoc]; gcongr
    _ = A * dist y x := by ring

end FIFN.Euclidean
