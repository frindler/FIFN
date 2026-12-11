module

public import FIFN.Definitions.CubicalOperations
public import Mathlib.Data.Finset.Sort

/-! # The coordinate homotopy for a dyadic coarsening (§3.2)

All vertices and displacements are in units of the fine mesh. A surviving
active edge doubles in length. Subdividing the image back onto the fine grid
gives the cells of `partialPush`, on which the next coordinate sweep acts. -/

@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

def activeAxes {d p : ℕ} (Q : Cube d p) := Finset.univ.image Q.dir

theorem card_activeAxes {d p : ℕ} (Q : Cube d p) : (activeAxes Q).card = p := by
  rw [activeAxes,Finset.card_image_of_injective _ Q.dir.injective]; simp

def coordRank {d : ℕ} (s : Finset (Fin d)) (a : Fin d) := (s.filter (· < a)).card

def withBase {d p : ℕ} (Q : Cube d p) (v : Fin d → ℤ) : Cube d p := ⟨v,Q.dir⟩

def extrude {d p : ℕ} (Q : Cube d p) (a : Fin d) (h : a ∉ activeAxes Q) : Cube d (p+1) where
  base := Q.base
  dir := (insert a (activeAxes Q)).orderEmbOfFin (by rw [Finset.card_insert_of_notMem h,card_activeAxes])

def paritySign {G : Type*} [AddCommGroup G] (n : ℕ) (x : G) := if n%2 = 0 then x else -x

def shiftVertex {d : ℕ} (v : Fin d → ℤ) (a : Fin d) (n : ℤ) : Fin d → ℤ :=
  fun b => v b + if a = b then n else 0

/-- Move a cube by an integer number of steps in a fixed ambient coordinate. -/
def slide {d p : ℕ} (Q : Cube d p) (a : Fin d) (n : ℤ) := withBase Q (shiftVertex Q.base a n)

/-- Positive coordinate prism; this is zero on cubes parallel to the sweeping direction. -/
def prismCell {d p : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d) (Q : Cube d p) (x : G) : Chain d (p+1) G :=
  if h : a ∈ activeAxes Q then 0 else Finsupp.single (extrude Q a h) (paritySign (coordRank (activeAxes Q) a) x)

def slideHom {d p : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d) (n : ℤ) : Chain d p G →+ Chain d p G :=
  Finsupp.liftAddHom fun Q => Finsupp.singleAddHom (slide Q a n)

def unitPrismHom {d p : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d) : Chain d p G →+ Chain d (p+1) G :=
  Finsupp.liftAddHom fun Q => {
    toFun := prismCell a Q
    map_zero' := by by_cases h : a ∈ activeAxes Q <;> simp [prismCell,h,paritySign]
    map_add' := by intro x y; by_cases h : a ∈ activeAxes Q <;> by_cases hs : coordRank (activeAxes Q) a % 2 = 0 <;> simp [prismCell,h,paritySign,hs,add_comm] }

/-- Displacement of an integer vertex under one dyadic step, in fine-grid units. -/
def offset (δ : Bool) (z : ℤ) : ℤ := if z%2=0 then 0 else if δ then 1 else -1

/-- At an odd vertex, sweep forward or backward one fine edge according to the shift. -/
def sweepOp {d p : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d) (δ : Bool) (z : ℤ) : Chain d p G →+ Chain d p G :=
  if z%2=0 then 0 else if δ then AddMonoidHom.id _ else -(slideHom a (-1))

def sweep {d p : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d) (δ : Bool) : Chain d p G →+ Chain d (p+1) G :=
  Finsupp.liftAddHom fun Q => (sweepOp a δ (Q.base a)).comp ((unitPrismHom a).comp (Finsupp.singleAddHom Q))

def partialTile {d p : ℕ} (δ : Shift d) (A : Finset (Fin d)) (Q : Cube d p) (U : Finset (Fin d)) : Cube d p :=
  withBase Q fun c => Q.base c + (if c ∈ A then offset (δ c) (Q.base c) else 0) + if c ∈ U then 1 else 0

def survivesAxes {d p : ℕ} (δ : Shift d) (A : Finset (Fin d)) (Q : Cube d p) :=
  ∀ a ∈ A, a ∈ activeAxes Q → coarseIndex (Q.base a+1) (δ a) ≠ coarseIndex (Q.base a) (δ a)

/-- The image of one cube, subdivided along its surviving coarsened axes. -/
def partialCell {d p : ℕ} {G : Type*} [AddCommGroup G] (δ : Shift d) (A : Finset (Fin d)) (Q : Cube d p) :
    G →+ Chain d p G :=
  if survivesAxes δ A Q then ∑ U ∈ (A ∩ activeAxes Q).powerset, Finsupp.singleAddHom (partialTile δ A Q U) else 0

def partialPush {d p : ℕ} {G : Type*} [AddCommGroup G] (δ : Shift d) (A : Finset (Fin d)) : Chain d p G →+ Chain d p G :=
  Finsupp.liftAddHom (partialCell δ A)

/-- The chain swept by the coordinate homotopy. At step `a` the coordinates
strictly preceding `a` have already been coarsened. -/
def coarseningHomotopy {d k : ℕ} {G : Type*} [AddCommGroup G] (δ : Shift d)
    (T : Chain d k G) : Chain d (k+1) G :=
  ∑ a : Fin d, sweep a (δ a) (partialPush δ (Finset.Iio a) T)

end FIFN
