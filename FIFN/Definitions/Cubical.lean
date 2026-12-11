module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Tactic

/-! # Oriented cubical chains, boundary, mass and changes of coefficients -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace FIFN

/-- The positively oriented cube with lower vertex `base` and ordered active axes `dir`. -/
structure Cube (d p : ℕ) where
  base : Fin d → ℤ
  dir : Fin p ↪o Fin d

abbrev Chain (d p : ℕ) (G : Type*) [Zero G] := Cube d p →₀ G
abbrev Circle := AddCircle (1 : ℝ)

namespace Cube
variable {d p : ℕ}

/-- The face perpendicular to active axis `i`. The positive face lies one lattice step higher. -/
def face (Q : Cube d (p+1)) (i : Fin (p+1)) (upper : Bool) : Cube d p where
  base a := Q.base a + if upper = true ∧ a = Q.dir i then 1 else 0
  dir := i.succAboveOrderEmb.trans Q.dir

def faces (Q : Cube d (p+1)) : Finset (Cube d p) := by
  classical exact Finset.univ.image fun u : Fin (p+1) × Bool => Q.face u.1 u.2

end Cube

/-- Multiplication by the incidence sign of a face. -/
def signed {G : Type*} [AddCommGroup G] {p : ℕ} (i : Fin p) (upper : Bool) (a : G) : G :=
  if (i.val % 2 = 0) = (upper = true) then a else -a

def cellBoundary {d p : ℕ} {G : Type*} [AddCommGroup G] (Q : Cube d (p+1)) (a : G) :
    Chain d p G :=
  ∑ u : Fin (p+1) × Bool, Finsupp.single (Q.face u.1 u.2) (signed u.1 u.2 a)

/-- Formula (2.2). The orientation in one dimension is upper endpoint minus lower endpoint. -/
def boundary {d p : ℕ} {G : Type*} [AddCommGroup G] (R : Chain d (p+1) G) : Chain d p G :=
  R.sum cellBoundary

def weightedMass {d p : ℕ} {G : Type*} [Zero G] (w : G → ℝ) (mesh : ℝ) (R : Chain d p G) : ℝ :=
  mesh ^ p * R.sum (fun _ a => w a)

def mass {d p : ℕ} {G : Type*} [NormedAddCommGroup G] (mesh : ℝ) (R : Chain d p G) : ℝ :=
  weightedMass (‖·‖) mesh R

/-- Coefficient homomorphisms, including the injection of integers and reduction modulo one. -/
def mapCoeff {d p : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) :
    Chain d p G →+ Chain d p H := Finsupp.mapRange.addMonoidHom f

def castInt {d p : ℕ} : Chain d p ℤ →+ Chain d p ℝ := mapCoeff (Int.castAddHom ℝ)
def modOne {d p : ℕ} : Chain d p ℝ →+ Chain d p Circle :=
  mapCoeff (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))

end FIFN
