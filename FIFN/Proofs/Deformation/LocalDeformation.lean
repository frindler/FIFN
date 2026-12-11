module

public import FIFN.Proofs.Deformation.FixedMesh
public import FIFN.Proofs.Deformation.RadialCone
public import FIFN.Proofs.Currents.RectifiablePush
public import FIFN.Proofs.Slicing.IntegralCylinder

/-! # Fixed-mesh deformation of a current supported in one mesh-scale ball -/
@[expose] public section
noncomputable section
open scoped Classical ENNReal NNReal Topology
open Set
namespace FIFN.Euclidean

theorem radialCone_rectifiable {d k} {a : E d} (b : ContDiffBump a) {T : Functional d k}
    (hn : normal T) (hr : integerRectifiable T) (hs : support T ⊆ Metric.ball a b.rIn) :
    integerRectifiable (radialCone b T (mass_finite hn)) := by
  apply rectifiable_pushWithCut _ _ _ _ _ (cylinder_rectifiable _ hr)
  intro z hz
  obtain ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩ := cylinder_support_subset hn hz
  exact radialCut_one b ht (hs hx)

theorem radialCone_integral {d k} {a : E d} (b : ContDiffBump a) {T : Functional d k}
    (hi : integral T) (hs : support T ⊆ Metric.ball a b.rIn) :
    integral (radialCone b T (mass_finite (normal_of_integral hi))) := by
  cases k with
  | zero => exact radialCone_integral_zeroDegree b hi hs
  | succ k =>
    have hn := normal_of_integral hi
    have hr := rectifiable_of_integral hi
    refine ⟨radialCone_normal b hn hs,radialCone_rectifiable b hn hr hs,?_⟩
    rw [bdry_radialCone b T hn hs,sub_eq_add_neg]
    exact integerRectifiable_add hr (integerRectifiable_neg (radialCone_rectifiable b (normal_bdry hn)
      (rectifiable_of_integral (integral_bdry hi)) ((support_bdry_subset T).trans hs)))

end FIFN.Euclidean
namespace FIFN
open FIFN.Euclidean

/-- All conclusions of Proposition 4.1 hold in every degree when the support fits
inside a ball of radius ε. The grid chain is zero, Q is the cone of the integral
boundary, and X is the cone of the given normal current. -/
theorem deformationAt_of_small_support {d k : ℕ} (ε : ℝ≥0) (hε : 0 < ε)
    (R : Functional d (k+1)) (hR : normal R) (hT : integral (bdry R))
    (a : E d) (hs : support R ⊆ Metric.closedBall a ε) : Challenge.deformationAt 2 ε R := by
  by_cases hd : d = 0
  · subst d
    rw [current_eq_zero_of_dimension_lt (by omega) R]
    exact ⟨0,0,0,0,by simpa using chainCurrent_represents (ε:ℝ) (0 : Chain 0 (k+1) ℝ),
      integral_zero,normal_zero,by simp,by simp,by simp,by simp,by simp,by simp [support_zero]⟩
  have he : 0 < (ε:ℝ) := hε
  let b : ContDiffBump a := ⟨3*(ε:ℝ)/2,2*ε,by positivity,by linarith⟩
  have hball : support R ⊆ Metric.ball a b.rIn :=
    hs.trans (Metric.closedBall_subset_ball (show (ε:ℝ) < 3*ε/2 by linarith))
  let Q := radialCone b (bdry R) (mass_finite (normal_bdry hR))
  let X := radialCone b R (mass_finite hR)
  have hQ := radialCone_integral b hT ((support_bdry_subset R).trans hball)
  have hX := radialCone_normal b hR hball
  have hb : bdry X = R-Q := bdry_radialCone b R hR hball
  have scale : ENNReal.ofReal b.rOut = 2*(ε:ℝ≥0∞) := by
    change ENNReal.ofReal (2*(ε:ℝ)) = _
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_coe_nnreal]; norm_num
  have hsup := support_radialCone b R hR hs
  have hsupQ := (support_radialCone b (bdry R) (normal_bdry hR) ((support_bdry_subset R).trans hs)).trans
    (Metric.cthickening_subset_of_subset _ (support_bdry_subset R))
  refine ⟨0,0,Q,X,by simpa using chainCurrent_represents (ε:ℝ) (0 : Chain d (k+1) ℝ),hQ,hX,
    by rw [hb,zero_add]; abel,by simp,?_,by simp,?_,?_⟩
  · simpa only [ENNReal.coe_ofNat,←scale] using mass_radialCone b (bdry R) (mass_finite (normal_bdry hR))
  · simpa only [ENNReal.coe_ofNat,←scale] using mass_radialCone b R (mass_finite hR)
  · simp only [support_zero,empty_union]
    apply (union_subset hsupQ hsup).trans
    apply Metric.cthickening_mono
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    nlinarith [mul_le_mul_of_nonneg_right hd' ε.2]

theorem deformation_in_ball : Challenge.deformationInBall :=
  fun _ _ => deformationAt_of_small_support

end FIFN
