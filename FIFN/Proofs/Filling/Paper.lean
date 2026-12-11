module

public import FIFN.Proofs.Cubical.CellularLifts
public import FIFN.Proofs.Currents.GridCoefficients
public import FIFN.Proofs.Slicing.RectifiableSlices
public import FIFN.Proofs.Currents.TopDegree

/-! # Deducing the filling and flat-norm comparisons from their geometric inputs -/
@[expose] public section
noncomputable section
open scoped ENNReal
namespace FIFN

/-- Coefficient identification for the integration current of a real cubical chain. -/
def Intermediate.integerCoefficientsOnGrid : Prop :=
  ∀ (d k : ℕ) (h : ℝ), 0 < h → ∀ P : Chain d k ℝ,
    Euclidean.integral (Euclidean.chainCurrent h P) → ∃ A : Chain d k ℤ, castInt A = P

theorem integerCoefficientsOnGrid : Intermediate.integerCoefficientsOnGrid := by
  intro d k h hh P hP
  apply Euclidean.integerCoefficients_of_rectifiable hh P
  cases k with
  | zero => exact hP.2
  | succ k => exact hP.2.1

theorem cubicalCalculus_of_integerCoefficients (hid : Intermediate.integerCoefficientsOnGrid) :
    Intermediate.cubicalCurrentCalculus := by
  intro d h hh
  refine ⟨fun _ P => Euclidean.chainCurrent h P,fun _ => Euclidean.chainCurrent_represents h,
    fun _ => Euclidean.chainCurrent_mass hh,fun _ => Euclidean.chainCurrent_stokes h,?_⟩
  intro p P
  exact ⟨hid d p h hh P,fun ⟨A,he⟩ => he ▸ Euclidean.chainCurrent_integral hh.le A⟩

theorem cubicalResults_of_youngCellularTwo (hy : Challenge.youngCellularTwo) :
    Challenge.proposition2_2 ∧ Challenge.theorem1_5 ∧ Challenge.theorem1_4 :=
  let h := youngModTwo_of_cellular hy
  ⟨nonBranching_of_young h,lifting_of_young h,cubical_filling_of_young h⟩

theorem proposition2_2 (hy : Challenge.youngCellularTwo) : Challenge.proposition2_2 :=
  (cubicalResults_of_youngCellularTwo hy).1

theorem theorem1_5 (hy : Challenge.youngCellularTwo) : Challenge.theorem1_5 :=
  (cubicalResults_of_youngCellularTwo hy).2.1

theorem theorem1_4 (hy : Challenge.youngCellularTwo) : Challenge.theorem1_4 :=
  (cubicalResults_of_youngCellularTwo hy).2.2

/-- Section 4.1, with each geometric input named. -/
theorem theorem1_1_of_geometric_inputs (hy : Challenge.youngCellularTwo)
    (hdef : Challenge.proposition4_1) (hid : Intermediate.integerCoefficientsOnGrid) :
    Challenge.theorem1_1 :=
  euclidean_filling_of_deformation (cubicalResults_of_youngCellularTwo hy).2.2 hdef
    (cubicalCalculus_of_integerCoefficients hid)

/-- Section 4.2, including the cylinder comparison and averaging over slices. -/
theorem corollary1_2_of_geometric_inputs (hy : Challenge.youngCellularTwo)
    (hdef : Challenge.proposition4_1) (hid : Intermediate.integerCoefficientsOnGrid)
    (hsl : Intermediate.cylinderSlicing) : Challenge.corollary1_2 :=
  flat_of_filling_and_slicing (theorem1_1_of_geometric_inputs hy hdef hid) hsl

theorem cubicalCurrentCalculus : Intermediate.cubicalCurrentCalculus :=
  cubicalCalculus_of_integerCoefficients integerCoefficientsOnGrid

/-- Equation (1.4) in the codimension-one case of the introduction. -/
def Intermediate.codimensionOneFillingEquality : Prop :=
  ∀ (k : ℕ) (T : Euclidean.Functional (k+1) k), Euclidean.integralBoundary T →
    Euclidean.fillingNorm Euclidean.integral T = Euclidean.fillingNorm Euclidean.normal T

theorem codimensionOneFillingEquality : Intermediate.codimensionOneFillingEquality :=
  fun _ T hT => Euclidean.fillingNorm_eq_codimension_one T hT

theorem theorem1_1_of_young_and_deformation (hy : Challenge.youngCellularTwo)
    (hdef : Challenge.proposition4_1) : Challenge.theorem1_1 :=
  theorem1_1_of_geometric_inputs hy hdef integerCoefficientsOnGrid

theorem corollary1_2_of_young_deformation_slicing (hy : Challenge.youngCellularTwo)
    (hdef : Challenge.proposition4_1) (hsl : Intermediate.cylinderSlicing) : Challenge.corollary1_2 :=
  flat_of_filling_and_slicing (theorem1_1_of_young_and_deformation hy hdef) hsl

theorem corollary1_2_of_young_deformation_projectedSlices (hy : Challenge.youngCellularTwo)
    (hdef : Challenge.proposition4_1) (hs : Intermediate.projectedSlices) : Challenge.corollary1_2 :=
  corollary1_2_of_young_deformation_slicing hy hdef (cylinderSlicing_of_projectedSlices hs)

theorem corollary1_2_of_young_deformation_sliceBoundary (hy : Challenge.youngCellularTwo)
    (hdef : Challenge.proposition4_1) (hs : Intermediate.projectedSliceBoundary) : Challenge.corollary1_2 :=
  corollary1_2_of_young_deformation_projectedSlices hy hdef (projectedSlices_of_sliceBoundary hs)

theorem corollary1_2_of_young_deformation_rectifiableSlices (hy : Challenge.youngCellularTwo)
    (hdef : Challenge.proposition4_1) (hs : Intermediate.sliceRectifiability) : Challenge.corollary1_2 :=
  flat_of_filling_and_rectifiableSlices (theorem1_1_of_young_and_deformation hy hdef) hs

theorem corollary1_2_of_young_and_deformation (hy : Challenge.youngCellularTwo)
    (hdef : Challenge.proposition4_1) : Challenge.corollary1_2 :=
  corollary1_2_of_theorem1_1 (theorem1_1_of_young_and_deformation hy hdef)

end FIFN
