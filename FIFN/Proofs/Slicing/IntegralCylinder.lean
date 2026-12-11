module

public import FIFN.Proofs.Slicing.RectifiableCylinder

/-! # Integral cylinders and the projected slices used in Section 4.2 -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal
open MeasureTheory Filter Set
namespace FIFN.Euclidean

theorem timeEmbed_rectifiable {d k} {T : Functional d k} (hT : integerRectifiable T) (t : ℝ) :
    integerRectifiable (timeEmbed t T) := by
  obtain ⟨f,θ,hL,hθ,hA,hs,hev⟩ := hT
  let g (i : ℕ) (x : E k) := spaceTime t (f i x)
  have hframe (i) : ∀ᵐ x ∂volume, frame (g i) x = fun j => spaceIncl d (frame (f i) x j) := by
    filter_upwards [(hL i).choose_spec.ae_differentiableAt] with x hx
    have hd := (spaceTime_hasFDerivAt t (f i x)).comp x hx.hasFDerivAt
    funext j
    change fderiv ℝ (spaceTime t ∘ f i) x _ = _
    rw [hd.fderiv]; rfl
  have hJ (i) : ∀ᵐ x ∂volume, jacobian (g i) x = jacobian (f i) x := by
    filter_upwards [hframe i] with x hx
    simp only [jacobian,hx,(spaceIncl d).inner_map_map]
  have hM (i) : (fun x => |(θ i x : ℝ)| * jacobian (g i) x) =ᵐ[volume]
      (fun x => |(θ i x : ℝ)| * jacobian (f i) x) := by
    filter_upwards [hJ i] with x hx; rw [hx]
  refine ⟨g,θ,?_,hθ,fun i => (hA i).congr (hM i).symm,?_,?_⟩
  · intro i
    obtain ⟨L,hLi⟩ := hL i
    have H := (LipschitzWith.const (t • timeVec d)).add ((spaceIncl d).isometry.lipschitzWith.comp hLi)
    refine ⟨0+1*L,?_⟩
    convert! H using 1
    funext x; exact spaceTime_eq _ _
  · exact hs.congr fun i => (integral_congr_ae (hM i)).symm
  · intro ω
    convert! hev (timeTest (spatialForm d k) t ω) using 1
    funext i
    apply integral_congr_ae
    filter_upwards [hframe i] with x hx
    rw [hx]; rfl

theorem rectifiable_of_integral {d k} {T : Functional d k} (hT : integral T) : integerRectifiable T := by
  cases k with
  | zero => exact hT.2
  | succ k => exact hT.2.1

theorem timeEmbed_integral {d k} (t : ℝ) {T : Functional d k} (hT : integral T) : integral (timeEmbed t T) := by
  have hn := timeEmbed_normal t (normal_of_integral hT)
  have hr := timeEmbed_rectifiable (rectifiable_of_integral hT) t
  cases k with
  | zero => exact ⟨hn,hr⟩
  | succ k =>
    refine ⟨hn,hr,?_⟩
    rw [bdry_timeEmbed]
    exact timeEmbed_rectifiable hT.2.2 t

theorem cylinder_integral {d k} {T : Functional d k} (hT : integral T) :
    integral (cylinder T (mass_finite (normal_of_integral hT))) := by
  have hn := normal_of_integral hT
  refine ⟨cylinder_normal hn,cylinder_rectifiable _ (rectifiable_of_integral hT),?_⟩
  have he := rectifiable_of_integral (integral_sub (timeEmbed_integral 1 hT) (timeEmbed_integral 0 hT))
  cases k with
  | zero => rwa [bdry_cylinder_zeroDegree]
  | succ k =>
    rw [bdry_cylinder T hn,sub_eq_add_neg]
    exact integerRectifiable_add he (integerRectifiable_neg (cylinder_rectifiable _ hT.2.2))

end FIFN.Euclidean

namespace FIFN
open FIFN.Euclidean

/-- Projected-slice estimates for the unit cylinder constructed in the proof. -/
def Intermediate.projectedSlices : Prop :=
  ∀ (d k : ℕ) (T : Functional d k) (hT : integral T) (S : Functional (d+1) (k+1)),
    integral S → bdry S = bdry (cylinder T (mass_finite (normal_of_integral hT))) →
      ∃ Q : ℝ → Functional d (k+1),
        (∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), integral (Q t) ∧ Euclidean.mass (Q t) ≤ Euclidean.mass S) ∧
        (∫⁻ t in Ioc (0:ℝ) 1, Euclidean.mass (T-bdry (Q t))) ≤ Euclidean.mass S

theorem cylinderSlicing_of_projectedSlices (hs : Intermediate.projectedSlices) : Intermediate.cylinderSlicing := by
  intro d k T hT
  have hn := normal_of_integral hT
  exact ⟨cylinder T (mass_finite hn),cylinder_isCylinder T (mass_finite hn),cylinder_integral hT,
    cylinder_normal_competitor T hn,hs d k T hT⟩

end FIFN
