module

public import FIFN.Proofs.Deformation.ProjectionCenters
public import Mathlib.Analysis.Convex.Gauge

/-! # Radial projection from the interior of a face

Use intrinsic coordinates in the affine span of the face, with the projection
center as origin. The gauge of the centered face equals one on the boundary.
Clipping the gauge from below gives everywhere Lipschitz approximations which
already agree with radial projection outside the small central copy of the face.
-/
@[expose] public section
noncomputable section
open scoped NNReal ENNReal Topology
open Set Metric MeasureTheory
namespace FIFN.Euclidean

/-- Radial projection, with a cutoff on the denominator at scale δ. -/
def faceProjection {d} (S : Set (E d)) (δ : ℝ) (x : E d) : E d :=
  (max (gauge S x) δ)⁻¹ • x

theorem faceProjection_boundary {d} {S : Set (E d)} (hc : Convex ℝ S)
    (hS : S ∈ 𝓝 0) {δ : ℝ} (hδ : δ ≤ 1) {x : E d} (hx : x ∈ frontier S) :
    faceProjection S δ x = x := by
  simp [faceProjection,(gauge_eq_one_iff_mem_frontier hc hS).mpr hx,max_eq_left hδ]

theorem faceProjection_mem_frontier {d} {S : Set (E d)} (hc : Convex ℝ S)
    (hS : S ∈ 𝓝 0) {δ : ℝ} {x : E d} (hx : 0 < gauge S x) (hδ : δ ≤ gauge S x) :
    faceProjection S δ x ∈ frontier S := by
  apply (gauge_eq_one_iff_mem_frontier hc hS).mp
  rw [faceProjection,max_eq_left hδ,gauge_smul_of_nonneg (inv_nonneg.mpr hx.le)]
  exact inv_mul_cancel₀ hx.ne'

private theorem smul_faceProjection {d} (S : Set (E d)) {δ : ℝ} (hδ : 0 < δ) (x : E d) :
    (max (gauge S x) δ) • faceProjection S δ x = x := by
  have h : 0 < max (gauge S x) δ := lt_of_lt_of_le hδ (le_max_right ..)
  simp [faceProjection,smul_smul,h.ne']

theorem norm_faceProjection_le {d} {S : Set (E d)} {r R δ : ℝ} (hr : 0 < r)
    (hinner : ball 0 r ⊆ S) (hR : 0 < R) (houter : S ⊆ closedBall 0 R)
    (hδ : 0 < δ) (x : E d) : ‖faceProjection S δ x‖ ≤ R := by
  have hl := le_gauge_of_subset_closedBall (x := x) ((absorbent_ball_zero hr).mono hinner) hR.le houter
  have h : 0 < max (gauge S x) δ := lt_of_lt_of_le hδ (le_max_right ..)
  rw [faceProjection,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.le),←div_eq_inv_mul,div_le_iff₀ h]
  calc
    ‖x‖ ≤ gauge S x * R := (div_le_iff₀ hR).mp hl
    _ ≤ R * max (gauge S x) δ := by rw [mul_comm R]; gcongr; exact le_max_left ..

/-- The pointwise distortion bound retains the inverse distance from the
projection center. A uniform Lipschitz bound alone would diverge as δ tends to zero. -/
theorem scaled_dist_faceProjection_le {d} {S : Set (E d)} (hc : Convex ℝ S)
    {r : ℝ≥0} (hr : 0 < r) (hinner : ball 0 (r:ℝ) ⊆ S)
    {R δ : ℝ} (hR : 0 < R) (houter : S ⊆ closedBall 0 R) (hδ : 0 < δ) (x y : E d) :
    max (gauge S x) δ * dist (faceProjection S δ x) (faceProjection S δ y) ≤
      (1 + R / (r:ℝ)) * dist x y := by
  let D (z : E d) := max (gauge S z) δ
  let P := faceProjection S δ
  have hD (z : E d) : 0 < D z := lt_of_lt_of_le hδ (le_max_right ..)
  have hP (z : E d) : D z • P z = z := smul_faceProjection _ hδ _
  have key : D x • (P x - P y) = (x - y) + (D y - D x) • P y := by
    rw [smul_sub,sub_smul,hP,hP]; abel
  have hdiff : |D y - D x| ≤ (r:ℝ)⁻¹ * dist x y := by
    apply (abs_max_sub_max_le_abs _ _ _).trans
    simpa only [Real.dist_eq,NNReal.coe_inv,dist_comm y x] using
      (hc.lipschitzWith_gauge hr hinner).dist_le_mul y x
  change D x * dist (P x) (P y) ≤ _
  calc
    _ = ‖D x • (P x - P y)‖ := by rw [norm_smul,Real.norm_of_nonneg (hD x).le,dist_eq_norm]
    _ ≤ ‖x-y‖ + ‖(D y - D x) • P y‖ := key ▸ norm_add_le _ _
    _ ≤ dist x y + ((r:ℝ)⁻¹ * dist x y) * R := by
      rw [dist_eq_norm x y,norm_smul,Real.norm_eq_abs]
      rw [dist_eq_norm x y] at hdiff
      exact add_le_add le_rfl (mul_le_mul hdiff (norm_faceProjection_le (r := r) hr hinner hR houter hδ y)
        (norm_nonneg _) (by positivity))
    _ = _ := by ring

theorem lipschitzWith_faceProjection {d} {S : Set (E d)} (hc : Convex ℝ S)
    {r R δ : ℝ≥0} (hr : 0 < r) (hinner : ball 0 (r:ℝ) ⊆ S)
    (hR : 0 < R) (houter : S ⊆ closedBall 0 (R:ℝ)) (hδ : 0 < δ) :
    LipschitzWith ((1 + R / r) / δ) (faceProjection S (δ:ℝ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := scaled_dist_faceProjection_le hc hr hinner (show (0:ℝ) < R from hR) houter
    (show (0:ℝ) < δ from hδ) x y
  have hle := (mul_le_mul_of_nonneg_right (le_max_right (gauge S x) (δ:ℝ)) (dist_nonneg ..)).trans h
  push_cast
  rw [div_mul_eq_mul_div,le_div_iff₀ (show (0:ℝ) < δ from hδ),mul_comm _ (δ:ℝ)]
  exact hle

/-- A face of side two in coordinates relative to the chosen center `a`.
Thus its points have the form `x-a` with each coordinate of `x` in [-1,1]. -/
def centeredFace {d} (a : E d) : Set (E d) := {v | ∀ i, |v i + a i| ≤ 1}

theorem isClosed_centeredFace {d} (a : E d) : IsClosed (centeredFace a) := by
  rw [show centeredFace a = ⋂ i : Fin d, {x : E d | |x i + a i| ≤ 1} by
    ext x; simp [centeredFace]]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

theorem convex_centeredFace {d} (a : E d) : Convex ℝ (centeredFace a) := by
  intro x hx y hy u v hu hv huv i
  change |u * x i + v * y i + a i| ≤ 1
  calc
    _ = |u * (x i+a i) + v * (y i+a i)| := by congr 1; linear_combination -a i * huv
    _ ≤ |u * (x i+a i)| + |v * (y i+a i)| := abs_add_le _ _
    _ ≤ u * 1 + v * 1 := by
      rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv]
      exact add_le_add (mul_le_mul_of_nonneg_left (hx i) hu) (mul_le_mul_of_nonneg_left (hy i) hv)
    _ = 1 := by simpa using huv

private theorem coordinate_abs_le {d} (x : E d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

theorem centeredFace_inner {d} {a : E d} (ha : ‖a‖ ≤ 1/2) :
    ball (0 : E d) (1/2) ⊆ centeredFace a := by
  intro x hx i
  exact (abs_add_le _ _).trans ((add_le_add ((coordinate_abs_le x i).trans (mem_ball_zero_iff.mp hx).le)
    ((coordinate_abs_le a i).trans ha)).trans (by norm_num))

private theorem norm_le_of_coordinate_bound {d} (x : E d) (B : ℝ) (h : ∀ i, |x i| ≤ B) :
    ‖x‖ ≤ d * B := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  calc
    ‖x‖ = ‖∑ i, b.repr x i • b i‖ := congrArg _ (b.sum_repr x).symm
    _ ≤ ∑ i, ‖b.repr x i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, B := Finset.sum_le_sum fun i _ => by simpa [norm_smul,b,Real.norm_eq_abs] using h i
    _ = _ := by simp

theorem centeredFace_outer {d} {a : E d} (ha : ‖a‖ ≤ 1/2) :
    centeredFace a ⊆ closedBall (0 : E d) (2*d+1) := by
  intro x hx
  rw [mem_closedBall_zero_iff]
  have h (i : Fin d) : |x i| ≤ 2 := by
    calc
      _ = |(x i+a i)-a i| := by rw [add_sub_cancel_right]
      _ ≤ |x i+a i| + |a i| := abs_sub _ _
      _ ≤ 2 := by linarith [hx i,(coordinate_abs_le a i).trans ha]
  linarith [norm_le_of_coordinate_bound x 2 h]

/-- Uniform in the cutoff: the product of distance to the singularity and
the two-point expansion is bounded, including for a noncentral choice of center. -/
theorem centeredFace_distortion {d} {a : E d} (ha : ‖a‖ ≤ 1/2) {δ : ℝ} (hδ : 0 < δ)
    (x y : E d) :
    ‖x‖ * dist (faceProjection (centeredFace a) δ x) (faceProjection (centeredFace a) δ y) ≤
      (2*(d:ℝ)+1) * (1+2*(2*d+1)) * dist x y := by
  let S := centeredFace a
  let R : ℝ := 2*d+1
  have hR : 0 < R := by dsimp [R]; positivity
  have hin := centeredFace_inner ha
  have hout := centeredFace_outer ha
  have hl := le_gauge_of_subset_closedBall (x := x) ((absorbent_ball_zero (by norm_num : 0 < (1/2:ℝ))).mono hin) hR.le hout
  have hx : ‖x‖ ≤ R * max (gauge S x) δ := by
    apply ((div_le_iff₀ hR).mp hl).trans
    rw [mul_comm R]; gcongr; exact le_max_left ..
  have h := scaled_dist_faceProjection_le (r := 1/2) (convex_centeredFace a) (by norm_num)
    (by simpa using hin) hR hout hδ x y
  calc
    _ ≤ (R * max (gauge S x) δ) * dist (faceProjection S δ x) (faceProjection S δ y) :=
      mul_le_mul_of_nonneg_right hx dist_nonneg
    _ ≤ R * ((1 + R / ((1/2:ℝ≥0):ℝ)) * dist x y) := by rw [mul_assoc]; gcongr
    _ = _ := by norm_num [R]; ring

/-- Every point of the unshifted cube enters the untruncated part of the
weight for every admissible center. The averaging theorem now controls ordinary
inverse powers of distance to one and the same center for two measures. -/
theorem exists_center_in_cube {d q p : ℕ} (hq : q < d) (hp : p < d) :
    ∃ C : ℝ≥0, ∀ (μ ν : Measure (E d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∃ a ∈ ball (0 : E d) (1/2),
        (∫⁻ x in centeredFace 0, (‖a-x‖ₑ ^ q)⁻¹ ∂μ) ≤ (C : ℝ≥0∞) * μ (centeredFace 0) ∧
        (∫⁻ x in centeredFace 0, (‖a-x‖ₑ ^ p)⁻¹ ∂ν) ≤ (C : ℝ≥0∞) * ν (centeredFace 0) := by
  let F := centeredFace (0 : E d)
  let r : ℝ := 2*d+2
  obtain ⟨C,hC⟩ := exists_common_projection_center hq hp r (by norm_num : (0:ℝ) < 1/2)
  refine ⟨C,?_⟩
  intro μ ν hμ hν
  obtain ⟨a,ha,h₁,h₂⟩ := hC (μ.restrict F) (ν.restrict F)
  have hF := (isClosed_centeredFace (0 : E d)).measurableSet
  have he (j : ℕ) (μ₀ : Measure (E d)) :
      centerCost j r (μ₀.restrict F) a = ∫⁻ x in F, (‖a-x‖ₑ ^ j)⁻¹ ∂μ₀ := by
    apply lintegral_congr_ae
    filter_upwards [self_mem_ae_restrict (μ := μ₀) hF] with x hx
    have hx' := mem_closedBall_zero_iff.mp (centeredFace_outer (a := (0 : E d)) (by simp) hx)
    have hm : a-x ∈ ball (0 : E d) r := by
      rw [mem_ball_zero_iff]; dsimp [r]
      linarith [norm_sub_le a x, mem_ball_zero_iff.mp ha]
    exact indicator_of_mem hm _
  refine ⟨a,ha,?_,?_⟩
  · simpa only [he,Measure.restrict_apply_univ] using h₁
  · simpa only [he,Measure.restrict_apply_univ] using h₂

theorem projection_center : Challenge.projectionCenterEstimate := by
  intro d q p hq hp
  have hF : centeredFace (0 : E d) = {x | ∀ i, |x i| ≤ 1} := by
    ext x
    simp [centeredFace]
  simpa only [hF] using exists_center_in_cube hq hp

end FIFN.Euclidean
