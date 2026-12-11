module

public import FIFN.Proofs.Slicing.GraphFubini
public import FIFN.Proofs.Currents.DeterminingTests
public import FIFN.Proofs.Slicing.FlatSliceEstimate
public import FIFN.Proofs.Slicing.SharpProjectedSlice

/-! # Almost-everywhere integer rectifiability of the projected time slices -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open MeasureTheory Set Filter
namespace FIFN.Euclidean

theorem GraphPresentation.ae_section_eval {d k} {S : Functional (d+1) (k+1)} (p : GraphPresentation S)
    (hS : integral S) (ω : Test d k) : ∀ᵐ t ∂volume, projectedSlice S hS t ω = p.sectionCurrent t ω := by
  obtain ⟨H,hH,he,hrep⟩ := p.smooth_disintegration ω
  filter_upwards [timeKernel_ae_limit hH,he] with t hlim ht
  rw [←ht]
  apply tendsto_nhds_unique (smoothSlice_limit hS ω t)
  apply hlim.congr'
  filter_upwards [eventually_stripTest_eval (support_compact (normal_of_integral hS))] with n hn
  exact (hrep t n).symm.trans (hn t ω)

theorem projectedSlice_ae_rectifiable {d k} {S : Functional (d+1) (k+1)} (hS : integral S) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), integerRectifiable (projectedSlice S hS t) := by
  obtain ⟨p⟩ := exists_graphPresentation (rectifiable_of_integral hS)
  obtain ⟨D,hD,h⟩ := exists_countable_determining_tests d k
  have he := (ae_ball_iff hD).mpr (fun ω _ => p.ae_section_eval hS ω)
  filter_upwards [ae_restrict_of_ae he,ae_projectedSlice_mass_finite_sharp hS] with t ht hM
  have hr := p.sectionCurrent_rectifiable t
  exact (h _ _ hM (mass_finite_of_rectifiable hr) ht).symm ▸ hr

end FIFN.Euclidean

namespace FIFN
open FIFN.Euclidean

theorem sliceRectifiability : Intermediate.sliceRectifiability := fun _ _ _ _ _ hS _ => projectedSlice_ae_rectifiable hS

theorem projectedSliceBoundary : Intermediate.projectedSliceBoundary := by
  intro d k T hT S hS hb
  exact ⟨projectedSlice_ae_rectifiable hS, projectedSlice_mass_bound_sharp hS⟩

theorem corollary1_2_of_theorem1_1 (h : Challenge.theorem1_1) : Challenge.corollary1_2 :=
  flat_of_filling_and_slicing h
    (cylinderSlicing_of_projectedSlices
      (projectedSlices_of_sliceBoundary projectedSliceBoundary))

end FIFN
