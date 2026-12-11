module

public import FIFN.Proofs.Slicing.SliceMass

/-! # Flat norm comparison using almost-everywhere rectifiability of slices -/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace FIFN
open FIFN.Euclidean

/-- The geometric rectifiability part of slicing for fillings of a cylinder boundary. -/
def Intermediate.sliceRectifiability : Prop :=
  ∀ (d k : ℕ) (T : Functional d k) (hT : integral T) (S : Functional (d+1) (k+1))
    (hS : integral S), bdry S = bdry (cylinder T (mass_finite (normal_of_integral hT))) →
      ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), integerRectifiable (projectedSlice S hS t)

theorem flat_of_filling_and_rectifiableSlices (h11 : Challenge.theorem1_1) (hr : Intermediate.sliceRectifiability) :
    Challenge.corollary1_2 :=
  flat_of_filling_and_slicing h11 <| cylinderSlicing_of_projectedSlices <|
    projectedSlices_of_sliceBoundary fun d k T hT S hS hb =>
      ⟨hr d k T hT S hS hb, projectedSlice_mass_bound_sharp hS⟩

end FIFN
