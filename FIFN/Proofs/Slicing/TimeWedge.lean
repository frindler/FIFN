module

public import FIFN.Proofs.Slicing.SliceBoundary

/-! # Testing the boundary of a smooth time restriction -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open MeasureTheory Filter Set ContinuousAlternatingMap
namespace FIFN.Euclidean

abbrev timeCoord (d : ℕ) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d+1)) 0

/-- The form dt ∧ π*ω, with time in the first slot. -/
def timeWedge (d k : ℕ) : Covector d k →L[ℝ] Covector (d+1) (k+1) :=
  alternatizeUncurryFinCLM ℝ (E (d+1)) ℝ ∘L
    (ContinuousLinearMap.smulRightL ℝ (E (d+1)) (Covector (d+1) k) (timeCoord d)) ∘L liftSpatialForm d k

theorem timeWedge_bound {d k} (w : Covector d k) : ‖timeWedge d k w‖ ≤ ‖timeWedge d k‖ * ‖w‖ :=
  (timeWedge d k).le_opNorm w

theorem lowerTimeTest_exterior {d k} (t : ℝ) (n : ℕ) (ω : Test d k) (z : E (d+1)) :
    (exterior (lowerTimeTest t n ω)).val z =
      (lowerTimeTest t n (exterior ω)).val z +
      deriv (lowerTimeCut t n) (z 0) • timeWedge d k (ω.val (spaceProj d z)) := by
  let A := liftSpatialForm d k
  let β (y : E (d+1)) := A (ω.val (spaceProj d y))
  let c (y : E (d+1)) := lowerTimeCut t n (y 0)
  have hc := ((lowerTimeCut_smooth t n).differentiable (by simp)).differentiableAt (x := z 0)
  have hd : HasFDerivAt c (deriv (lowerTimeCut t n) (z 0) • timeCoord d) z := by
    have H := hc.hasDerivAt.hasFDerivAt.comp z ((timeCoord d).hasFDerivAt (x := z))
    convert! H using 1
    ext v
    simp [mul_comm]
  have hβ : Differentiable ℝ β := (A.contDiff.comp (ω.property.1.comp (spaceProj d).contDiff)).differentiable (by simp)
  have hf := (hd.smul (hβ.differentiableAt (x := z)).hasFDerivAt).fderiv
  have pull := extDeriv_pullback (r := (⊤:ℕ∞)) (ω := ω.val) (f := spaceProj d) (x := z)
    (ω.property.1.differentiable (by simp)).differentiableAt (spaceProj d).contDiff.contDiffAt (by simp)
  simp only [(spaceProj d).fderiv] at pull
  let L := alternatizeUncurryFinCLM (n := k) ℝ (E (d+1)) ℝ
  change L (fderiv ℝ (c • β) z) = c z • _ + _
  rw [hf,map_add,map_smul]
  congr 1
  · exact congrArg (c z • ·) pull
  · change L (((deriv _ _) • timeCoord d).smulRight _) = _ • L ((timeCoord d).smulRight _)
    rw [← map_smul]; apply congrArg L
    ext v a
    change (deriv (lowerTimeCut t n) (z 0) * v 0) * β z a = deriv (lowerTimeCut t n) (z 0) * (v 0 * β z a)
    ring

/-- A compactly supported test representing a smoothed projected slice. -/
def sliceTest {d k} (t : ℝ) (n : ℕ) (ω : Test d k) : Test (d+1) (k+1) :=
  lowerTimeTest t n (exterior ω) - exterior (lowerTimeTest t n ω)

theorem sliceTest_value {d k} (t : ℝ) (n : ℕ) (ω : Test d k) (z : E (d+1)) :
    (sliceTest t n ω).val z = -(deriv (lowerTimeCut t n) (z 0)) • timeWedge d k (ω.val (spaceProj d z)) := by
  change _ - (exterior (lowerTimeTest t n ω)).val z = _
  rw [lowerTimeTest_exterior,sub_add_cancel_left]; exact (neg_smul _ _).symm

theorem smoothSlice_limit {d k} {S : Functional (d+1) (k+1)} (hS : integral S) (ω : Test d k) (t : ℝ) :
    Tendsto (fun n => S (sliceTest t n ω)) atTop (𝓝 (projectedSlice S hS t ω)) := by
  exact ((projectedBelow_limit (rectifiable_of_integral hS) (exterior ω) t).sub
    (projectedBelow_limit (rectifiable_of_integral (integral_bdry hS)) ω t)).congr
      (fun n => (eval_test_sub S _ _).symm)

end FIFN.Euclidean
