module

public import FIFN.Proofs.Slicing.ProjectedSlice

/-! # Boundary terms in the spatial projection of a lower time restriction -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open MeasureTheory Filter Set
namespace FIFN.Euclidean

theorem projectedBelow_limit {d k} {S : Functional (d+1) k} (h : integerRectifiable S) (ω : Test d k) (t : ℝ) :
    Tendsto (fun n => S (lowerTimeTest t n ω)) atTop (𝓝 (projectedBelow S h t ω)) := by
  have H := (exists_chartFamily h).choose.lowerTimeTest_limit ω t
  rwa [show (exists_chartFamily h).choose.current = S from (exists_chartFamily h).choose_spec] at H

theorem timeEmbed_lowerTimeTest {d k} (T : Functional d k) (a t : ℝ) (n : ℕ) (ω : Test d k) :
    timeEmbed a T (lowerTimeTest t n ω) = lowerTimeCut t n a * T ω := by
  have e : timeTest (spatialForm d k) a (lowerTimeTest t n ω) = lowerTimeCut t n a • ω := by
    apply Subtype.ext; funext x; ext v; rfl
  change T (timeTest _ a _) = _
  rw [e,map_smul]; rfl

theorem cylinder_lowerTimeTest {d k} (T : Functional d k) (h : mass T ≠ ⊤) (t : ℝ) (n : ℕ) (ω : Test d (k+1)) :
    cylinder T h (lowerTimeTest t n ω) = 0 := by
  have e (a : ℝ) : timeTest (contractedForm d k) a (lowerTimeTest t n ω) = 0 := by
    apply Subtype.ext; funext x; ext v
    change lowerTimeCut t n a * (ω.val x) (fun i => spaceProj d (Fin.cons (α := fun _ => E (d+1)) (timeVec d) (fun j => spaceTime 0 (v j)) i)) = 0
    apply mul_eq_zero.mpr
    right
    apply (ω.val x).toAlternatingMap.map_coord_zero 0
    rfl
  change (∫ a in (0:ℝ)..1, T (timeTest _ a _)) = 0
  simp only [e,map_zero,intervalIntegral.integral_zero]

theorem cylinderBoundary_lowerTimeTest {d k} (T : Functional d k) (h : normal T) (t : ℝ) (n : ℕ) (ω : Test d k) :
    bdry (cylinder T (mass_finite h)) (lowerTimeTest t n ω) =
      (lowerTimeCut t n 1 - lowerTimeCut t n 0) * T ω := by
  cases k with
  | zero => rw [bdry_cylinder_zeroDegree]; simp only [LinearMap.sub_apply,timeEmbed_lowerTimeTest,sub_mul]
  | succ k =>
    rw [bdry_cylinder T h]
    simp only [LinearMap.sub_apply,timeEmbed_lowerTimeTest,cylinder_lowerTimeTest,sub_zero,sub_mul]

theorem projectedBelow_boundary {d k} {T : Functional d k} (hT : integral T)
    {S : Functional (d+1) (k+1)} (hS : integral S)
    (hb : bdry S = bdry (cylinder T (mass_finite (normal_of_integral hT))))
    {t : ℝ} (ht : t ∈ Ioc 0 1) :
    projectedBelow (bdry S) (rectifiable_of_integral (integral_bdry hS)) t = -T := by
  ext ω
  apply tendsto_nhds_unique (projectedBelow_limit _ ω t)
  apply tendsto_const_nhds.congr'
  filter_upwards [lowerTimeCut_eventually t 0,lowerTimeCut_eventually t 1] with n hn0 hn1
  rw [hb,cylinderBoundary_lowerTimeTest T (normal_of_integral hT),hn0,hn1]
  simp [ht.1,not_lt.mpr ht.2]

/-- The projected slice is the boundary of the projected restriction minus the
projected restriction of the boundary. -/
def projectedSlice {d k} (S : Functional (d+1) (k+1)) (hS : integral S) (t : ℝ) : Functional d k :=
  bdry (projectedBelow S (rectifiable_of_integral hS) t) -
    projectedBelow (bdry S) (rectifiable_of_integral (integral_bdry hS)) t

theorem sliceCompetitor_defect {d k} {T : Functional d k} (hT : integral T)
    {S : Functional (d+1) (k+1)} (hS : integral S)
    (hb : bdry S = bdry (cylinder T (mass_finite (normal_of_integral hT))))
    {t : ℝ} (ht : t ∈ Ioc 0 1) :
    T - bdry (sliceCompetitor S hS t) = projectedSlice S hS t := by
  rw [sliceCompetitor,projectedSlice,projectedBelow_boundary hT hS hb ht,bdry_neg]; abel

end FIFN.Euclidean

namespace FIFN
open FIFN.Euclidean

/-- Integer rectifiability and the coarea mass bound for the projected slices
of a filling with the prescribed cylinder boundary. -/
def Intermediate.projectedSliceBoundary : Prop :=
  ∀ (d k : ℕ) (T : Functional d k) (hT : integral T) (S : Functional (d+1) (k+1))
    (hS : integral S), bdry S = bdry (cylinder T (mass_finite (normal_of_integral hT))) →
      (∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), integerRectifiable (projectedSlice S hS t)) ∧
      (∫⁻ t in Ioc (0:ℝ) 1, Euclidean.mass (projectedSlice S hS t)) ≤ Euclidean.mass S

theorem projectedSlices_of_sliceBoundary (h : Intermediate.projectedSliceBoundary) : Intermediate.projectedSlices := by
  intro d k T hT S hS hb
  obtain ⟨hr,hm⟩ := h d k T hT S hS hb
  have he := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))
  refine ⟨sliceCompetitor S hS,?_,?_⟩
  · filter_upwards [hr,he] with t ht hmem
    exact ⟨sliceCompetitor_integral_of_defect hT hS t ((sliceCompetitor_defect hT hS hb hmem).symm ▸ ht),sliceCompetitor_mass hS t⟩
  · apply le_trans (le_of_eq (lintegral_congr_ae ?_)) hm
    filter_upwards [he] with t hmem
    rw [sliceCompetitor_defect hT hS hb hmem]

end FIFN
