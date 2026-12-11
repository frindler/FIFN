module

public import FIFN.Proofs.Currents.Integration
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! # Stokes' identity for coordinate cubes and their finite sums -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
open MeasureTheory Set
namespace FIFN.Euclidean

abbrev Coordinates (k : ℕ) := Fin k → ℝ
def coordBox (k : ℕ) : Set (Coordinates k) := Icc 0 1

def cubeDirections {d k} (Q : Cube d k) : Coordinates k →L[ℝ] E d :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).smulRight (cubeFrame Q i)

theorem cubeDirections_apply {d k} (Q : Cube d k) (t : Coordinates k) :
    cubeDirections Q t = ∑ i, t i • cubeFrame Q i := by
  simp [cubeDirections]

theorem cubeDirections_single {d k} (Q : Cube d k) (i : Fin k) :
    cubeDirections Q (Pi.single i 1) = cubeFrame Q i := by
  rw [cubeDirections_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [Pi.single_eq_of_ne h]
  · simp

def chart {d k} (h : ℝ) (Q : Cube d k) (t : Coordinates k) : E d :=
  cubeChart h Q (WithLp.toLp 2 t)

theorem chart_hasFDerivAt {d k} (h : ℝ) (Q : Cube d k) (t : Coordinates k) :
    HasFDerivAt (chart h Q) (h • cubeDirections Q) t := by
  have he : chart h Q = fun t =>
      h • (WithLp.toLp 2 (fun a => (Q.base a : ℝ)) + cubeDirections Q t) := by
    funext t; simp [chart,cubeChart,cubeDirections_apply]
  rw [he]
  exact (((cubeDirections Q).hasFDerivAt).const_add _).const_smul h

theorem cubeEval_coords {d k} (h : ℝ) (Q : Cube d k) (ω : Test d k) :
    cubeEval h Q ω = h^k * ∫ t in coordBox k, ω.val (chart h Q t) (cubeFrame Q) := by
  rw [cubeEval_eq,unitBox_preimage]
  congr 1
  simpa only [chart,coordBox] using (PiLp.volume_preserving_ofLp (Fin k)).setIntegral_preimage_emb
    (PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).isClosedEmbedding.measurableEmbedding
    (fun t : Coordinates k => ω.val (chart h Q t) (cubeFrame Q)) (coordBox k)

theorem cubeFrame_face {d k} (Q : Cube d (k+1)) (i : Fin (k+1)) (b : Bool) :
    cubeFrame (Q.face i b) = i.removeNth (cubeFrame Q) := rfl

theorem vertex_upper {d k} (Q : Cube d (k+1)) (i : Fin (k+1)) :
    WithLp.toLp 2 (fun a => ((Q.face i true).base a : ℝ)) =
      WithLp.toLp 2 (fun a => (Q.base a : ℝ)) + cubeFrame Q i := by
  ext a
  by_cases h : a = Q.dir i <;> simp [Cube.face,cubeFrame,h]

theorem chart_face {d k} (h : ℝ) (Q : Cube d (k+1)) (i : Fin (k+1)) (b : Bool) (t : Coordinates k) :
    chart h Q (i.insertNth (if b then 1 else 0) t) = chart h (Q.face i b) t := by
  unfold chart cubeChart
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,cubeFrame_face,Fin.removeNth]
  cases b
  · simp [Cube.face]
  · simp [vertex_upper,add_assoc]

private def component {d k} (Q : Cube d (k+1)) (i : Fin (k+1)) (ω : Test d k) (x : E d) : ℝ :=
  ω.val x (i.removeNth (cubeFrame Q))

private theorem component_smooth {d k} (Q : Cube d (k+1)) (i : Fin (k+1)) (ω : Test d k) :
    ContDiff ℝ (⊤ : ℕ∞) (component Q i ω) :=
  (evalFrame (i.removeNth (cubeFrame Q))).contDiff.comp ω.property.1

private def flux {d k} (h : ℝ) (Q : Cube d (k+1)) (i : Fin (k+1)) (ω : Test d k) (t : Coordinates (k+1)) :=
  (-1 : ℝ)^i.val * component Q i ω (chart h Q t)

private def flux' {d k} (h : ℝ) (Q : Cube d (k+1)) (i : Fin (k+1)) (ω : Test d k) (t : Coordinates (k+1)) :=
  (-1 : ℝ)^i.val • (fderiv ℝ (component Q i ω) (chart h Q t)).comp (h • cubeDirections Q)

private theorem flux_hasFDerivAt {d k} (h : ℝ) (Q : Cube d (k+1)) (i : Fin (k+1))
    (ω : Test d k) (t : Coordinates (k+1)) : HasFDerivAt (flux h Q i ω) (flux' h Q i ω t) t :=
  (((component_smooth Q i ω).differentiable (by simp)).differentiableAt.hasFDerivAt.comp t
    (chart_hasFDerivAt h Q t)).const_smul ((-1 : ℝ)^i.val)

private theorem divergence_flux {d k} (h : ℝ) (Q : Cube d (k+1)) (ω : Test d k) (t : Coordinates (k+1)) :
    (∑ i, flux' h Q i ω t (Pi.single i 1)) = h * (exterior ω).val (chart h Q t) (cubeFrame Q) := by
  change _ = h * extDeriv ω.val (chart h Q t) (cubeFrame Q)
  rw [extDeriv_apply (ω.property.1.differentiable (by simp)).differentiableAt,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [flux',cubeDirections_single,zsmul_eq_mul]
  unfold component
  ring

/-- Stokes on the oriented cube, with both faces and all signs explicit. -/
theorem cubeEval_stokes {d k} (h : ℝ) (Q : Cube d (k+1)) (ω : Test d k) :
    cubeEval h Q (exterior ω) =
    ∑ i : Fin (k+1), (-1 : ℝ)^i.val * (cubeEval h (Q.face i true) ω - cubeEval h (Q.face i false) ω) := by
  have hd := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
    (n := k) (0 : Coordinates (k+1)) 1 (by exact fun _ => zero_le_one)
    (fun i => flux h Q i ω) (fun i => flux' h Q i ω) ∅ countable_empty
    (fun i => (continuous_iff_continuousAt.mpr fun t => (flux_hasFDerivAt h Q i ω t).continuousAt).continuousOn)
    (fun t _ i => flux_hasFDerivAt h Q i ω t) (by
      simp only [divergence_flux]
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply Continuous.continuousOn
      apply continuous_const.mul
      exact (evalFrame (cubeFrame Q)).continuous.comp ((exterior ω).property.1.continuous.comp
        (continuous_iff_continuousAt.mpr fun t => (chart_hasFDerivAt h Q t).continuousAt)))
  have faceval (i : Fin (k+1)) (b : Bool) (x : Coordinates k) :
      flux h Q i ω (i.insertNth (if b then 1 else 0) x) =
      (-1 : ℝ)^i.val * ω.val (chart h (Q.face i b) x) (cubeFrame (Q.face i b)) := by
    rw [flux,chart_face,component,cubeFrame_face]
  change (∫ t in coordBox (k+1), ∑ i, flux' h Q i ω t (Pi.single i 1)) =
    ∑ i : Fin (k+1), ((∫ t in coordBox k, flux h Q i ω (i.insertNth 1 t)) -
      ∫ t in coordBox k, flux h Q i ω (i.insertNth 0 t)) at hd
  simp only [divergence_flux,MeasureTheory.integral_const_mul] at hd
  simp only [cubeEval_coords,pow_succ,mul_assoc,hd,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hu := faceval i true
  have hl := faceval i false
  simp only [ite_true,Bool.false_eq_true,ite_false] at hu hl
  simp only [hu,hl,MeasureTheory.integral_const_mul]
  ring

theorem chainCurrent_eq_linearCombination {d k} (h : ℝ) (P : Chain d k ℝ) :
    chainCurrent h P = Finsupp.linearCombination ℝ (cubeCurrent h) P := rfl

@[simp] theorem chainCurrent_add {d k} (h : ℝ) (P R : Chain d k ℝ) :
    chainCurrent h (P+R) = chainCurrent h P + chainCurrent h R := by
  simp [chainCurrent_eq_linearCombination]

@[simp] theorem chainCurrent_zero {d k} (h : ℝ) :
    chainCurrent h (0 : Chain d k ℝ) = 0 := by simp [chainCurrent_eq_linearCombination]

@[simp] theorem chainCurrent_single {d k} (h : ℝ) (Q : Cube d k) (a : ℝ) :
    chainCurrent h (Finsupp.single Q a) = a • cubeCurrent h Q := by simp [chainCurrent_eq_linearCombination]

theorem chainCurrent_stokes {d k} (h : ℝ) (P : Chain d (k+1) ℝ) :
    bdry (chainCurrent h P) = chainCurrent h (boundary P) := by
  induction P using Finsupp.induction_linear with
  | zero => simp [boundary]
  | add X Y hx hy => simp [hx,hy]
  | single Q a =>
    rw [chainCurrent_single,boundary_single,cellBoundary,chainCurrent_eq_linearCombination,map_sum]
    ext ω
    change a * cubeEval h Q (exterior ω) = _
    rw [cubeEval_stokes,Finset.mul_sum,Fintype.sum_prod_type]
    simp only [LinearMap.sum_apply,Finsupp.linearCombination_single,
      Fintype.sum_bool,cubeCurrent]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : Even i.val <;> simp [neg_one_pow_eq_ite,he,signed,← Nat.even_iff] <;> ring

end FIFN.Euclidean
