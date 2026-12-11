module

public import FIFN.Proofs.Currents.ChartFunctional
public import FIFN.Proofs.Slicing.LowerTimeCut

/-! # Projecting the parametrizations of a half-space restriction -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal
open MeasureTheory Filter Set
namespace FIFN.Euclidean

theorem frame_project {d k} {f : E k → E (d+1)} {x : E k} (hx : DifferentiableAt ℝ f x) :
    frame (spaceProj d ∘ f) x = fun i => spaceProj d (frame f x i) := by
  funext i
  change fderiv ℝ (spaceProj d ∘ f) x _ = _
  rw [((spaceProj d).hasFDerivAt.comp x hx.hasFDerivAt).fderiv]
  rfl

theorem spaceProj_jacobian_bound (d k : ℕ) : ∃ A : ℝ, 0≤A ∧
    ∀ (f : E k → E (d+1)) (x : E k), DifferentiableAt ℝ f x →
      jacobian (spaceProj d ∘ f) x ≤ A * jacobian f x := by
  let L := LinearMap.toContinuousLinearMap (exteriorPower.map k (spaceProj d).toLinearMap)
  refine ⟨‖L‖,L.opNorm_nonneg,?_⟩
  intro f x hx
  rw [←wedgeNorm_eq_jacobian,←wedgeNorm_eq_jacobian,frame_project hx]
  have he : L (exteriorPower.ιMulti ℝ k (frame f x)) = exteriorPower.ιMulti ℝ k (fun i => spaceProj d (frame f x i)) :=
    exteriorPower.map_apply_ιMulti _ _
  rw [←he]
  exact L.le_opNorm _

theorem measurable_jacobian {d k} (f : E k → E d) : Measurable (jacobian f) := by
  let H (v : Fin k → E d) := Real.sqrt (Matrix.det (fun i j => inner ℝ (v i) (v j)))
  have hm : Continuous H := by unfold H; fun_prop
  exact hm.measurable.comp (measurable_frame f)

namespace ChartFamily

def belowWeight {d k} (p : ChartFamily (d+1) k) (t : ℝ) (i : ℕ) (x : E k) : ℤ :=
  if p.chart i x 0 < t then p.weight i x else 0

theorem belowWeight_integrable {d k} (p : ChartFamily (d+1) k) (t : ℝ) (i : ℕ) :
    Integrable (fun x => (p.belowWeight t i x : ℝ)) := by
  let X := {x | p.chart i x 0<t}
  have hm : MeasurableSet X := measurableSet_lt ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
    (p.lipschitz i).choose_spec.continuous).measurable measurable_const
  apply ((p.weight_integrable i).indicator hm).congr
  exact Eventually.of_forall fun x => by by_cases h : p.chart i x 0<t <;> simp [belowWeight,X,h,indicator]

theorem projectBelow_area_bound {d k} (p : ChartFamily (d+1) k) (t : ℝ) :
    ∃ A : ℝ, 0≤A ∧ ∀ i, ∀ᵐ x ∂volume, paramArea (spaceProj d ∘ p.chart i) (p.belowWeight t i) x ≤
      A * paramArea (p.chart i) (p.weight i) x := by
  obtain ⟨A,hA,hjac⟩ := spaceProj_jacobian_bound d k
  refine ⟨A,hA,?_⟩
  intro i
  filter_upwards [(p.lipschitz i).choose_spec.ae_differentiableAt] with x hx
  by_cases ht : p.chart i x 0<t
  · simpa only [paramArea,belowWeight,ite_eq_left ht,mul_left_comm] using
      mul_le_mul_of_nonneg_left (hjac (p.chart i) x hx) (abs_nonneg (p.weight i x : ℝ))
  · simp only [paramArea,belowWeight,ite_eq_right ht,Int.cast_zero,abs_zero,zero_mul]
    exact mul_nonneg hA (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))

theorem projectBelow_area_integrable {d k} (p : ChartFamily (d+1) k) (t : ℝ) (i : ℕ) :
    Integrable (paramArea (spaceProj d ∘ p.chart i) (p.belowWeight t i)) := by
  obtain ⟨A,_,hA⟩ := p.projectBelow_area_bound t
  apply ((p.area_integrable i).const_mul A).mono'
    ((p.belowWeight_integrable t i).1.norm.mul (measurable_jacobian _).aestronglyMeasurable)
  filter_upwards [hA i] with x hx
  exact (abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).le.trans hx

def projectBelow {d k} (p : ChartFamily (d+1) k) (t : ℝ) : ChartFamily d k where
  chart i := spaceProj d ∘ p.chart i
  weight := p.belowWeight t
  lipschitz i := ⟨_,(spaceProj d).lipschitzWith.comp (p.lipschitz i).choose_spec⟩
  weight_integrable := p.belowWeight_integrable t
  area_integrable := p.projectBelow_area_integrable t
  area_summable := by
    obtain ⟨A,_,hA⟩ := p.projectBelow_area_bound t
    apply Summable.of_nonneg_of_le (fun i => integral_nonneg fun x => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) _ (p.area_summable.mul_left A)
    intro i
    rw [←integral_const_mul]
    exact integral_mono_ae (p.projectBelow_area_integrable t i) ((p.area_integrable i).const_mul A) (hA i)

end ChartFamily
end FIFN.Euclidean
