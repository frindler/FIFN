module

public import FIFN.Definitions.Cubical
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Euclidean currents and filling norms

Test forms are smooth and compactly supported. Integer rectifiability uses Lipschitz
parametrizations with integer multiplicities and finite total parametric area. -/

@[expose] public section
noncomputable section
open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open MeasureTheory

namespace FIFN.Euclidean

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Covector (d k : ℕ) := ContinuousAlternatingMap ℝ (E d) ℝ (Fin k)

def testSpace (d k : ℕ) : Submodule ℝ (E d → Covector d k) where
  carrier := {ω | ContDiff ℝ (⊤ : ℕ∞) ω ∧ HasCompactSupport ω}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' := fun h g => ⟨h.1.add g.1, h.2.add g.2⟩
  smul_mem' := fun r _ h => ⟨h.1.const_smul r, h.2.smul_left⟩

abbrev Test (d k : ℕ) := ↥(testSpace d k)

/-- Exterior derivative on the test space. -/
def exterior {d k : ℕ} : Test d k →ₗ[ℝ] Test d (k+1) where
  toFun ω := ⟨extDeriv ω.val, by
    let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ (E d) ℝ
    exact ⟨L.contDiff.comp (ω.property.1.fderiv_right (by simp)),
      (ω.property.2.fderiv (𝕜 := ℝ)).comp_left (map_zero L)⟩⟩
  map_add' ω η := Subtype.ext (funext fun x => extDeriv_add
    (ω.property.1.differentiable (by simp)).differentiableAt
    (η.property.1.differentiable (by simp)).differentiableAt)
  map_smul' c ω := Subtype.ext (funext fun _ => extDeriv_smul c ω.val)

/-- An ambient space of linear functionals. The finite-mass and normal predicates
below impose the continuity bounds required for the currents in the manuscript. -/
abbrev Functional (d k : ℕ) := Test d k →ₗ[ℝ] ℝ

def bdry {d k : ℕ} (T : Functional d (k+1)) : Functional d k := T.comp exterior

@[simp] theorem bdry_bdry {d k : ℕ} (T : Functional d (k+2)) : bdry (bdry T) = 0 := by
  ext ω
  change T (exterior (exterior ω)) = 0
  rw [show exterior (exterior ω) = 0 from Subtype.ext (extDeriv_extDeriv ω.property.1 (by simp))]
  exact map_zero T

def mass {d k : ℕ} (T : Functional d k) : ℝ≥0∞ :=
  ⨆ (ω : Test d k) (_ : ∀ x, ‖ω.val x‖ ≤ 1), ENNReal.ofReal |T ω|

def support {d k : ℕ} (T : Functional d k) : Set (E d) :=
  {x | ∀ U : Set (E d), IsOpen U → x ∈ U → ∃ ω : Test d k, tsupport ω.val ⊆ U ∧ T ω ≠ 0}

def normal {d : ℕ} : {k : ℕ} → Functional d k → Prop
  | 0, T => IsCompact (support T) ∧ mass T ≠ ⊤
  | _+1, T => IsCompact (support T) ∧ mass T ≠ ⊤ ∧ mass (bdry T) ≠ ⊤

def frame {d k : ℕ} (f : E k → E d) (x : E k) (i : Fin k) : E d :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

def jacobian {d k : ℕ} (f : E k → E d) (x : E k) : ℝ :=
  Real.sqrt (Matrix.det (fun i j : Fin k => inner ℝ (frame f x i) (frame f x j)))

def integerRectifiable {d k : ℕ} (T : Functional d k) : Prop :=
  ∃ (f : ℕ → E k → E d) (θ : ℕ → E k → ℤ),
    (∀ n, ∃ L, LipschitzWith L (f n)) ∧
    (∀ n, Integrable (fun x => (θ n x : ℝ))) ∧
    (∀ n, Integrable (fun x => |(θ n x : ℝ)| * jacobian (f n) x)) ∧
    Summable (fun n => ∫ x, |(θ n x : ℝ)| * jacobian (f n) x) ∧
    ∀ ω : Test d k, HasSum
      (fun n => ∫ x, (θ n x : ℝ) * ω.val (f n x) (frame (f n) x)) (T ω)

def integral {d : ℕ} : {k : ℕ} → Functional d k → Prop
  | 0, T => normal T ∧ integerRectifiable T
  | _+1, T => normal T ∧ integerRectifiable T ∧ integerRectifiable (bdry T)

def integralBoundary {d k : ℕ} (T : Functional d k) : Prop :=
  ∃ S : Functional d (k+1), integral S ∧ bdry S = T

def fillingNorm {d k : ℕ} (admissible : Functional d (k+1) → Prop) (T : Functional d k) : ℝ≥0∞ :=
  ⨅ (S : Functional d (k+1)) (_ : admissible S) (_ : bdry S = T), mass S

def flatNorm {d k : ℕ} (admissible : Functional d (k+1) → Prop) (T : Functional d k) : ℝ≥0∞ :=
  ⨅ (S : Functional d (k+1)) (_ : admissible S), mass (T - bdry S) + mass S

/-- Evaluation of a scaled cubical chain on the positively oriented parametrized unit box. -/
def cubeEval {d k : ℕ} (h : ℝ) (Q : Cube d k) (ω : Test d k) : ℝ :=
  let e := fun i : Fin k => EuclideanSpace.single (Q.dir i) (1 : ℝ)
  let vertex : E d := WithLp.toLp 2 (fun a => (Q.base a : ℝ))
  let box : Set (E k) := {t | ∀ i, t i ∈ Set.Icc (0 : ℝ) 1}
  h ^ k * ∫ t in box, ω.val (h • (vertex + ∑ i, t i • e i)) e

def represents {d k : ℕ} (h : ℝ) (P : Chain d k ℝ) (T : Functional d k) : Prop :=
  ∀ ω, T ω = P.sum fun Q a => a * cubeEval h Q ω

end FIFN.Euclidean
