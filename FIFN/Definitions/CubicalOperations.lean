module

public import FIFN.Definitions.Cubical

/-! # Branching, rounding, and dyadic coarsening -/

@[expose] public section
noncomputable section
open scoped BigOperators NNReal

namespace FIFN

/-- The branching weight of §2.3 on the nonnegative half-line. -/
def branchingWeight (t : ℝ≥0) : ℝ :=
  if (t : ℝ) ≤ 1/2 then (t : ℝ) * (1 - (t : ℝ)) else 1/4

/-- Even extension for the real-valued norm sums in the cubical estimates. -/
def V (t : ℝ) : ℝ := branchingWeight ‖t‖₊

theorem V_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    V t = if t ≤ 1/2 then t * (1-t) else 1/4 := by
  simp only [V, branchingWeight, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg ht]

def W (t : ℝ) : ℝ := V ‖(t : Circle)‖

def incident {d p : ℕ} {G : Type*} [Zero G] (R : Chain d (p+1) G) (F : Cube d p) :
    Finset (Cube d (p+1)) := by
  classical exact R.support.filter fun Q => F ∈ Q.faces

def allFaces {d p : ℕ} {G : Type*} [Zero G] (R : Chain d (p+1) G) : Finset (Cube d p) := by
  classical exact R.support.biUnion Cube.faces

def nonBranching {d p : ℕ} {G : Type*} [Zero G] (R : Chain d (p+1) G) : Prop :=
  ∀ F, (incident R F).card = 0 ∨ (incident R F).card = 2

def beta {d p : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (p+1) G) (F : Cube d p)
    (weight : ℝ → ℝ := V) : ℝ :=
  (∑ Q ∈ incident R F, weight ‖R Q‖) / 2 - weight ((∑ Q ∈ incident R F, ‖R Q‖) / 2)

def branching {d p : ℕ} {G : Type*} [NormedAddCommGroup G] (mesh : ℝ) (R : Chain d (p+1) G)
    (weight : ℝ → ℝ := V) : ℝ :=
  mesh ^ p * ∑ F ∈ allFaces R, beta R F weight

/-- The representative in [-1/2,1/2). At the identified endpoints both rounding formulas give zero. -/
def rep (x : Circle) : ℝ := (AddCircle.equivIco 1 (-(1/2 : ℝ)) x).val

def roundAt (s : ℝ) (x : Circle) : ℝ :=
  let t := rep x
  if t < -s then t + 1/2 else if s < t then t - 1/2 else t

@[simp] theorem rep_zero : rep 0 = 0 := by
  have h : (0 : ℝ) ∈ Set.Ico (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1) := by constructor <;> norm_num
  simpa [rep] using (AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) h)

abbrev Threshold := Set.Icc (1/8 : ℝ) (3/8 : ℝ)

/-- The extra zero branch extends chain rounding to all real thresholds for integration.
It agrees with the displayed rounding formula throughout the interval of integration. -/
def rounded {d p : ℕ} (s : ℝ) (R : Chain d p Circle) : Chain d p ℝ := by
  classical exact R.mapRange (fun x => if x = 0 then 0 else roundAt s x) (by simp)

def roundReal {d p : ℕ} (s : ℝ) (R : Chain d p ℝ) : Chain d p ℝ := rounded s (modOne R)

def half : Circle := ((1/2 : ℝ) : Circle)

def halfResidue {d p : ℕ} (R : Chain d p Circle) : Prop := ∀ Q, R Q = 0 ∨ R Q = half

/-- One dyadic coarsening, in units of the output mesh. Only full-dimensional
images contribute to the pushforward of a p-chain. -/
abbrev Shift (d : ℕ) := Fin d → Bool

def coarseIndex (z : ℤ) (b : Bool) : ℤ := (z + if b then 1 else 0) / 2

def survives {d p : ℕ} (δ : Shift d) (Q : Cube d p) : Prop :=
  ∀ i, coarseIndex (Q.base (Q.dir i) + 1) (δ (Q.dir i)) ≠
    coarseIndex (Q.base (Q.dir i)) (δ (Q.dir i))

def coarseCube {d p : ℕ} (δ : Shift d) (Q : Cube d p) : Cube d p :=
  ⟨fun a => coarseIndex (Q.base a) (δ a), Q.dir⟩

def coarsen {d p : ℕ} {G : Type*} [AddCommGroup G] (δ : Shift d) (R : Chain d p G) : Chain d p G := by
  classical exact R.sum (fun Q a => if survives δ Q then Finsupp.single (coarseCube δ Q) a else 0)

def iterCoarsen {d p : ℕ} {G : Type*} [AddCommGroup G] (R : Chain d p G) :
    (j : ℕ) → (Fin j → Shift d) → Chain d p G
  | 0, _ => R
  | j+1, σ => coarsen (σ (Fin.last j)) (iterCoarsen R j (fun i => σ i.castSucc))

def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := (∑ a, f a) / Fintype.card α

def imageWeight {d p : ℕ} (mesh : ℝ) (δ : Shift d) (R : Chain d p ℝ) : ℝ := by
  classical exact R.sum fun Q a => if survives δ Q then (2 * mesh) ^ p * W a else 0

def Challenge.closedLift {d k : ℕ} (C : ℝ) (R : Chain d (k+1) Circle) : Prop :=
  ∃ Z : Chain d (k+1) ℝ, modOne Z = R ∧ boundary Z = 0 ∧ FIFN.mass 1 Z ≤ C * FIFN.mass 1 R

end FIFN
