module

public import FIFN.Proofs.Currents.CubicalCurrent
public import FIFN.Proofs.Cubical.Axes
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Calibration forms for the mass of cubical chains -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal
open MeasureTheory Set
namespace FIFN.Euclidean

local instance (k : ℕ) : Fact (Module.finrank ℝ (E k) = k) := ⟨by simp⟩

def axisProjection {d k} (Q : Cube d k) : E d →ₗ[ℝ] E k where
  toFun x := WithLp.toLp 2 (fun i => x (Q.dir i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem axisProjection_norm_le {d k} (Q : Cube d k) (x : E d) : ‖axisProjection Q x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  change ∑ i, (x (Q.dir i))^2 ≤ ∑ j, (x j)^2
  rw [← Finset.sum_image (f := fun j : Fin d => (x j)^2) (Set.injOn_of_injective Q.dir.injective)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem axisProjection_frame {d k} (Q : Cube d k) :
    (axisProjection Q ∘ cubeFrame Q) = EuclideanSpace.basisFun (Fin k) ℝ := by
  funext i
  ext j
  rw [EuclideanSpace.basisFun_apply]
  change (EuclideanSpace.single (Q.dir i) (1 : ℝ)) (Q.dir j) = (EuclideanSpace.single i (1 : ℝ)) j
  simp

def coordinateForm {d k} (Q : Cube d k) : Covector d k :=
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let alt := b.toBasis.det.compLinearMap (axisProjection Q)
  alt.mkContinuous 1 (fun v => by
    have h := b.toBasis.orientation.abs_volumeForm_apply_le (axisProjection Q ∘ v)
    rw [b.toBasis.orientation.volumeForm_robust b rfl] at h
    apply (show ‖alt v‖ ≤ ∏ i, ‖axisProjection Q (v i)‖ from h).trans
    rw [one_mul]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => axisProjection_norm_le Q (v i)))

theorem norm_coordinateForm {d k} (Q : Cube d k) : ‖coordinateForm Q‖ ≤ 1 := by
  apply (coordinateForm Q).opNorm_le_bound (by norm_num)
  intro v
  have h := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.orientation.abs_volumeForm_apply_le (axisProjection Q ∘ v)
  rw [Orientation.volumeForm_robust _ _ rfl] at h
  exact h.trans (by rw [one_mul]; exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => axisProjection_norm_le Q (v i)))

theorem coordinateForm_frame {d k} (Q : Cube d k) : coordinateForm Q (cubeFrame Q) = 1 := by
  change (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.det (axisProjection Q ∘ cubeFrame Q) = _
  rw [axisProjection_frame]
  exact Module.Basis.det_self _

theorem chart_axis {d k} (h : ℝ) (Q : Cube d k) (t : Coordinates k) (a : Fin d) :
    chart h Q t a = h * ((Q.base a : ℝ) + ∑ i, if a = Q.dir i then t i else 0) := by
  simp [chart,cubeChart,cubeFrame,apply_ite,Pi.single_apply,mul_add]

theorem chart_on_axis {d k} (h : ℝ) (Q : Cube d k) (t : Coordinates k) (i : Fin k) :
    chart h Q t (Q.dir i) = h * ((Q.base (Q.dir i) : ℝ) + t i) := by
  rw [chart_axis]
  simp

theorem chart_off_axis {d k} (h : ℝ) (Q : Cube d k) (t : Coordinates k) (a : Fin d) (ha : a ∉ activeAxes Q) :
    chart h Q t a = h * (Q.base a : ℝ) := by
  rw [chart_axis]
  simp [show ∀ i, a ≠ Q.dir i from fun i e => ha (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))]

end FIFN.Euclidean
