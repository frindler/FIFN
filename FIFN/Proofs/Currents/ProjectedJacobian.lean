module

public import FIFN.Proofs.Currents.Calibration
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian

/-! # The oriented Jacobian of a coordinate projection -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical RealInnerProductSpace
open MeasureTheory Set
namespace FIFN.Euclidean

def projectCLM {d k} (Q : Cube d k) : E d →L[ℝ] E k :=
  (axisProjection Q).mkContinuous 1 fun x => by simpa using axisProjection_norm_le Q x

theorem coordinateForm_inner {d k} (Q : Cube d k) (v : Fin k → E d) :
    coordinateForm Q v =
      inner ℝ (exteriorPower.ιMulti ℝ k (cubeFrame Q)) (exteriorPower.ιMulti ℝ k v) := by
  change (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.det (axisProjection Q ∘ v) = _
  rw [exteriorPower.inner_ιMulti_ιMulti,Module.Basis.det_apply,← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Module.Basis.toMatrix_apply,axisProjection,cubeFrame,EuclideanSpace.inner_single_left]
  rfl

theorem wedgeNorm_frame {d k} (Q : Cube d k) : ‖exteriorPower.ιMulti ℝ k (cubeFrame Q)‖ = 1 := by
  have h := (coordinateForm_inner Q (cubeFrame Q)).symm.trans (coordinateForm_frame Q)
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (exteriorPower.ιMulti ℝ k (cubeFrame Q))]

theorem wedgeNorm_eq_jacobian {d k} (f : E k → E d) (x : E k) :
    ‖exteriorPower.ιMulti ℝ k (frame f x)‖ = jacobian f x := by
  rw [jacobian,← Real.sqrt_sq (norm_nonneg (exteriorPower.ιMulti ℝ k (frame f x))),
    ← real_inner_self_eq_norm_sq,exteriorPower.inner_ιMulti_self]
  rfl

theorem abs_projected_frame_le {d k} (Q : Cube d k) (f : E k → E d) (x : E k) :
    |coordinateForm Q (frame f x)| ≤ jacobian f x := by
  rw [coordinateForm_inner]
  simpa only [wedgeNorm_frame,one_mul,wedgeNorm_eq_jacobian] using
    abs_real_inner_le_norm (exteriorPower.ιMulti ℝ k (cubeFrame Q)) (exteriorPower.ιMulti ℝ k (frame f x))

theorem projected_det {d k} (Q : Cube d k) (f : E k → E d) {x : E k} (hf : DifferentiableAt ℝ f x) :
    (fderiv ℝ (projectCLM Q ∘ f) x).det = coordinateForm Q (frame f x) := by
  let b := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  rw [fderiv_comp x (projectCLM Q).differentiableAt hf,(projectCLM Q).fderiv]
  change LinearMap.det ((projectCLM Q).comp (fderiv ℝ f x)).toLinearMap =
    b.det (axisProjection Q ∘ frame f x)
  rw [← LinearMap.det_toMatrix b,Module.Basis.det_apply]
  congr 1

end FIFN.Euclidean
