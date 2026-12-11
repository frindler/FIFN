module

public import FIFN.Proofs.Currents.IntegerDensity
public import FIFN.Proofs.Currents.Cutoff

/-! # Coordinates and normalized Jacobians on a scaled grid cell -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical RealInnerProductSpace
open MeasureTheory Set Function
namespace FIFN.Euclidean

def cellProjection {d k} (h : ℝ) (Q : Cube d k) (x : E d) : E k :=
  h⁻¹ • projectCLM Q x - WithLp.toLp 2 (fun i => (Q.base (Q.dir i) : ℝ))

theorem cellProjection_lipschitz {d k} (h : ℝ) (Q : Cube d k) :
    ∃ L, LipschitzWith L (cellProjection h Q) :=
  ⟨_,((h⁻¹ • projectCLM Q).lipschitzWith).sub (LipschitzWith.const _)⟩

theorem cellProjection_smooth {d k} (h : ℝ) (Q : Cube d k) :
    ContDiff ℝ (⊤ : ℕ∞) (cellProjection h Q) :=
  (h⁻¹ • projectCLM Q).contDiff.sub contDiff_const

theorem cellProjection_chart {d k} {h : ℝ} (hh : 0<h) (Q : Cube d k) (t : E k) :
    cellProjection h Q (cubeChart h Q t) = t := by
  ext i
  change h⁻¹ * (chart h Q t.ofLp (Q.dir i)) - (Q.base (Q.dir i) : ℝ) = t i
  rw [chart_on_axis,←mul_assoc,inv_mul_cancel₀ hh.ne',one_mul,add_sub_cancel_left]

theorem scaled_det_frame {d k} {h : ℝ} (hh : 0<h) (Q : Cube d k) (f : E k → E d) {x : E k}
    (hx : DifferentiableAt ℝ f x) :
    h^k * (fderiv ℝ (cellProjection h Q ∘ f) x).det = coordinateForm Q (frame f x) := by
  have hp := ((projectCLM Q).hasFDerivAt.comp x hx.hasFDerivAt)
  have hd : HasFDerivAt (cellProjection h Q ∘ f) (h⁻¹ • (projectCLM Q).comp (fderiv ℝ f x)) x :=
    (hp.const_smul h⁻¹).sub_const _
  rw [hd.fderiv,←projected_det Q f hx,hp.fderiv]
  change h^k * LinearMap.det (h⁻¹ • ((projectCLM Q).comp (fderiv ℝ f x)).toLinearMap) = _
  rw [LinearMap.det_smul]
  simp [hh.ne']; rfl

theorem measurable_frame_eval {d k} (Q : Cube d k) (f : E k → E d) :
    Measurable (fun x => coordinateForm Q (frame f x)) := by
  apply (coordinateForm Q).toContinuousMultilinearMap.cont.measurable.comp
  apply Measurable.of_eval
  intro i
  exact ((ContinuousLinearMap.apply ℝ (E d) (EuclideanSpace.single i (1:ℝ))).continuous.measurable).comp (measurable_fderiv ℝ f)

end FIFN.Euclidean
