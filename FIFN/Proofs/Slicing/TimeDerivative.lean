module

public import FIFN.Proofs.Slicing.Cylinder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Differentiation in time under a finite-mass current -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal NNReal Topology
open Set MeasureTheory Filter
namespace FIFN.Euclidean

/-- The directional derivative of a test form along the first coordinate. -/
def timeDerivative {d j} (ω : Test (d+1) j) : Test (d+1) j :=
  let A := ContinuousLinearMap.apply ℝ (Covector (d+1) j) (timeVec d)
  ⟨fun z => A (fderiv ℝ ω.val z),A.contDiff.comp (ω.property.1.fderiv_right (by simp)),
    (ω.property.2.fderiv (𝕜 := ℝ)).comp_left (map_zero A)⟩

set_option backward.isDefEq.respectTransparency false in
theorem timeLine_hasDerivAt {d} (t : ℝ) (x : E d) :
    HasDerivAt (fun s => spaceTime s x) (timeVec d) t := by
  simp only [spaceTime_eq]
  convert! (((hasDerivAt_id t).smul_const (timeVec d)).add_const (spaceIncl d x)) using 1
  simp


theorem testLine_hasDerivAt {d j} (ω : Test (d+1) j) (t : ℝ) (x : E d) :
    HasDerivAt (fun s => ω.val (spaceTime s x)) ((timeDerivative ω).val (spaceTime t x)) t :=
  (ω.property.1.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
    (timeLine_hasDerivAt t x)

theorem testLine_remainder {d j} (ω : Test (d+1) j) :
    ∃ L : ℝ≥0, ∀ (s t : ℝ) (x : E d),
    ‖ω.val (spaceTime s x) - ω.val (spaceTime t x) -
      (s-t) • (timeDerivative ω).val (spaceTime t x)‖ ≤ L * |s-t| * |s-t| := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (timeDerivative ω).property.2 (timeDerivative ω).property.1 (by simp)
  refine ⟨L,?_⟩
  intro s t x
  let g (a : ℝ) := (timeDerivative ω).val (spaceTime a x)
  have hg : Continuous g := (timeDerivative ω).property.1.continuous.comp
    (continuous_iff_continuousAt.mpr fun a => (timeLine_hasDerivAt a x).continuousAt)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := s)
    (f := fun a => g a-g t) (C := (L:ℝ)*|s-t|) (fun a ha => by
      rw [←dist_eq_norm]
      apply (hL.dist_le_mul (spaceTime a x) (spaceTime t x)).trans
      rw [spaceTime_dist_time,Real.dist_eq]
      exact mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc ha)) L.coe_nonneg)
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable ..) (continuous_const.intervalIntegrable ..),
    intervalIntegral.integral_const,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => testLine_hasDerivAt ω r x) (hg.intervalIntegrable ..)] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_timeTest_eval {d k j} (T : Functional d k) (hT : mass T ≠ ⊤)
    (A : Covector (d+1) j →L[ℝ] Covector d k) (ω : Test (d+1) j) (t : ℝ) :
    HasDerivAt (fun s => T (timeTest A s ω)) (T (timeTest A t (timeDerivative ω))) t := by
  obtain ⟨L,hL⟩ := testLine_remainder ω
  let C := (mass T).toReal * ‖A‖ * (L:ℝ)
  have hr (s : ℝ) :
      |T (timeTest A s ω) - T (timeTest A t ω) - (s-t) * T (timeTest A t (timeDerivative ω))| ≤
        C * |s-t| * |s-t| := by
    let η : Test d k := timeTest A s ω - timeTest A t ω - (s-t) • timeTest A t (timeDerivative ω)
    have hb (x) : ‖η.val x‖ ≤ ‖A‖ * ((L:ℝ)*|s-t| * |s-t|) := by
      change ‖A _ - A _ - (s-t) • A _‖ ≤ _
      rw [←map_smul,←map_sub,←map_sub]
      exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hL s t x) (norm_nonneg _))
    have H := abs_eval_le hT η (by positivity) hb
    have heval (a b c : Test d k) (r : ℝ) : T (a-b-r • c) = T a - T b - r*T c := by
      have eqTests : a-b-r • c = a + (-1:ℝ) • b + (-r) • c := by
        apply Subtype.ext; funext x; ext v
        change a.val x v - b.val x v - r * c.val x v =
          a.val x v + (-1:ℝ)*b.val x v + (-r)*c.val x v
        ring
      rw [eqTests]
      exact (T.map_add' _ _).trans <| by
        rw [T.map_add',T.map_smul',T.map_smul']
        simp [sub_eq_add_neg]
    rw [←heval]
    simpa only [η,C,mul_assoc] using H
  rw [hasDerivAt_iff_tendsto]
  apply squeeze_zero (fun s => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    (g := fun s => C*|s-t|) (fun s => ?_)
  · simpa using ((continuous_id.sub (continuous_const (y := t))).abs.const_mul C).tendsto t
  · simp only [Real.norm_eq_abs,smul_eq_mul]
    by_cases he : s=t
    · simp [he]
    · have hp := abs_pos.mpr (sub_ne_zero.mpr he)
      exact (inv_mul_le_iff₀ hp).mpr (by simpa only [mul_comm |s-t|,mul_assoc] using hr s)

end FIFN.Euclidean
