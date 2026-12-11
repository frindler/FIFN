module

public import FIFN.Proofs.Filling.Deformation

/-! # Integration on an oriented Euclidean cube -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal NNReal
open MeasureTheory Set
namespace FIFN.Euclidean

def unitBox (k : ℕ) : Set (E k) := {t | ∀ i, t i ∈ Icc (0 : ℝ) 1}

theorem unitBox_preimage (k : ℕ) : unitBox k =
    (@WithLp.ofLp 2 (Fin k → ℝ)) ⁻¹' Icc 0 1 := by
  ext x
  change (∀ i, 0 ≤ x i ∧ x i ≤ 1) ↔ (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1)
  exact forall_and

theorem unitBox_compact (k : ℕ) : IsCompact (unitBox k) := by
  rw [unitBox_preimage]
  exact (PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).isCompact_preimage.mpr isCompact_Icc

@[simp] theorem unitBox_volume (k : ℕ) : volume (unitBox k) = 1 := by
  rw [unitBox_preimage,(PiLp.volume_preserving_ofLp (Fin k)).measure_preimage measurableSet_Icc.nullMeasurableSet]
  simp [Real.volume_Icc_pi]

def cubeFrame {d k : ℕ} (Q : Cube d k) (i : Fin k) : E d :=
  EuclideanSpace.single (Q.dir i) 1

def cubeChart {d k : ℕ} (h : ℝ) (Q : Cube d k) (t : E k) : E d :=
  h • (WithLp.toLp 2 (fun a => (Q.base a : ℝ)) + ∑ i, t i • cubeFrame Q i)

theorem cubeChart_continuous {d k : ℕ} (h : ℝ) (Q : Cube d k) : Continuous (cubeChart h Q) := by
  unfold cubeChart
  fun_prop

/-- Evaluation at a fixed frame, with its operator-norm bound. -/
def evalFrame {d k : ℕ} (e : Fin k → E d) : Covector d k →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun w => w e
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (∏ i, ‖e i‖) (fun w => by simpa [mul_comm] using w.le_opNorm e)

theorem cubeIntegrand_continuous {d k : ℕ} (h : ℝ) (Q : Cube d k) (ω : Test d k) :
    Continuous (fun t => ω.val (cubeChart h Q t) (cubeFrame Q)) :=
  (evalFrame (cubeFrame Q)).continuous.comp (ω.property.1.continuous.comp (cubeChart_continuous h Q))

theorem cubeIntegrand_integrableOn {d k : ℕ} (h : ℝ) (Q : Cube d k) (ω : Test d k) :
    IntegrableOn (fun t => ω.val (cubeChart h Q t) (cubeFrame Q)) (unitBox k) :=
  (cubeIntegrand_continuous h Q ω).continuousOn.integrableOn_compact (unitBox_compact k)

theorem cubeEval_eq {d k : ℕ} (h : ℝ) (Q : Cube d k) (ω : Test d k) :
    cubeEval h Q ω = h^k * ∫ t in unitBox k, ω.val (cubeChart h Q t) (cubeFrame Q) := rfl

/-- The linear functional obtained by integration on a single oriented cube. -/
def cubeCurrent {d k : ℕ} (h : ℝ) (Q : Cube d k) : Functional d k where
  toFun ω := cubeEval h Q ω
  map_add' ω η := by
    simp only [cubeEval_eq]
    rw [← mul_add,← MeasureTheory.integral_add (cubeIntegrand_integrableOn h Q ω) (cubeIntegrand_integrableOn h Q η)]
    rfl
  map_smul' c ω := by
    simp only [cubeEval_eq,RingHom.id_apply,smul_eq_mul]
    change h^k * (∫ t in unitBox k, c * ω.val (cubeChart h Q t) (cubeFrame Q)) = _
    rw [MeasureTheory.integral_const_mul,mul_left_comm]

/-- Integration of a finite real cubical chain as a Euclidean current. -/
def chainCurrent {d k : ℕ} (h : ℝ) (P : Chain d k ℝ) : Functional d k :=
  P.sum (fun Q a => a • cubeCurrent h Q)

theorem chainCurrent_represents {d k : ℕ} (h : ℝ) (P : Chain d k ℝ) :
    represents h P (chainCurrent h P) := by
  intro ω
  simp [chainCurrent,Finsupp.sum,LinearMap.sum_apply,cubeCurrent]

theorem cubeEval_bound {d k : ℕ} {h : ℝ} (hh : 0 ≤ h) (Q : Cube d k) (ω : Test d k)
    (hω : ∀ x, ‖ω.val x‖ ≤ 1) : |cubeEval h Q ω| ≤ h^k := by
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := unitBox k)
    (C := 1) (f := fun t => ω.val (cubeChart h Q t) (cubeFrame Q))
    (by simp) (fun t _ => by
      apply ((ω.val (cubeChart h Q t)).le_opNorm (cubeFrame Q)).trans
      simpa [cubeFrame] using hω (cubeChart h Q t))
  rw [cubeEval_eq,abs_mul,abs_of_nonneg (pow_nonneg hh _)]
  simpa [Real.norm_eq_abs,Measure.real] using mul_le_mul_of_nonneg_left hi (pow_nonneg hh k)

theorem chainCurrent_mass_le {d k : ℕ} {h : ℝ} (hh : 0 ≤ h) (P : Chain d k ℝ) :
    mass (chainCurrent h P) ≤ ENNReal.ofReal (FIFN.mass h P) := by
  apply iSup_le fun ω => iSup_le fun hω => ENNReal.ofReal_le_ofReal ?_
  rw [chainCurrent_represents h P ω]
  unfold FIFN.mass weightedMass Finsupp.sum
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro Q _
  rw [abs_mul,mul_comm (h^k)]
  exact mul_le_mul_of_nonneg_left (cubeEval_bound hh Q ω hω) (abs_nonneg _)

end FIFN.Euclidean
