module

public import FIFN.Proofs.Cubical.Subdivision
public import FIFN.Proofs.Cubical.BoundarySquared

/-! # Internal faces cancel under subdivision -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

private def tileSlice {d p : ℕ} (m : ℕ) (Q : Cube d (p+1)) (i : Fin (p+1))
    (t : Fin p → Fin m) (z : ℕ) : Cube d p where
  base a := m * Q.base a + (∑ j : Fin p, if Q.dir (i.succAbove j) = a then (t j : ℤ) else 0) +
    if Q.dir i = a then (z : ℤ) else 0
  dir := i.succAboveOrderEmb.trans Q.dir

private theorem tile_face_inner {d p m : ℕ} (Q : Cube d (p+1)) (i : Fin (p+1))
    (t : Fin p → Fin m) (l : Fin m) (b : Bool) :
    (tile m Q (i.insertNth l t)).face i b = tileSlice m Q i t (l.val + if b then 1 else 0) := by
  apply Cube.ext
  · funext a
    simp only [tile,Cube.face,tileSlice,Fin.sum_univ_succAbove _ i,Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove]
    by_cases h : Q.dir i = a
    · subst a; cases b <;> simp; abel
    · have hn := Ne.symm h; cases b <;> simp [h,hn]
  · rfl

private theorem tile_face_outer {d p m : ℕ} (Q : Cube d (p+1)) (i : Fin (p+1))
    (t : Fin p → Fin m) (b : Bool) :
    tile m (Q.face i b) t = tileSlice m Q i t (if b then m else 0) := by
  apply Cube.ext
  · funext a
    by_cases h : Q.dir i = a
    · subst a; cases b <;> simp [tile,Cube.face,tileSlice,mul_add]
    · have hn := Ne.symm h; cases b <;> simp [tile,Cube.face,tileSlice,h,hn]
  · rfl

theorem signed_lower {G : Type*} [AddCommGroup G] {k : ℕ} (i : Fin k) (a : G) :
    signed i false a = -signed i true a := by unfold signed; by_cases h : i.val%2=0 <;> simp [h]

private theorem tile_axis_cancel {d p m : ℕ} {G : Type*} [AddCommGroup G] (Q : Cube d (p+1)) (i : Fin (p+1)) (a : G) :
    (∑ t : Fin (p+1) → Fin m, ∑ b : Bool, Finsupp.single ((tile m Q t).face i b) (signed i b a)) =
      ∑ b : Bool, ∑ t : Fin p → Fin m, Finsupp.single (tile m (Q.face i b) t) (signed i b a) := by
  let e := Fin.insertNthEquiv (fun _ : Fin (p+1) => Fin m) i
  rw [← e.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin p → Fin m)))]
  apply Finset.sum_congr rfl
  intro t _
  let f := fun z => Finsupp.single (tileSlice m Q i t z) (signed i true a)
  change (∑ l : Fin m, ∑ b : Bool, Finsupp.single ((tile m Q (i.insertNth l t)).face i b) (signed i b a)) = _
  simp only [Fintype.sum_bool,tile_face_inner,tile_face_outer,signed_lower,Finsupp.single_neg,
    ite_true,Bool.false_eq_true,ite_false,add_zero,← sub_eq_add_neg]
  exact (Fin.sum_univ_eq_sum_range (fun n => f (n+1)-f n) m).trans (Finset.sum_range_sub f m)

theorem boundary_subdivide {d p : ℕ} {G : Type*} [AddCommGroup G] (m : ℕ) (R : Chain d (p+1) G) :
    boundary (subdivide m R) = subdivide m (boundary R) := by
  induction R using Finsupp.induction_linear with
  | zero => simp [boundary]
  | add R S hR hS => simp [hR,hS]
  | single Q a =>
    rw [subdivide_single,← boundaryHom_apply,map_sum,boundary_single,cellBoundary,subdivide,map_sum]
    simp only [boundaryHom_apply,boundary_single,cellBoundary,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    change _ = ∑ b : Bool, subdivide m (Finsupp.single (Q.face i b) (signed i b a))
    simp only [subdivide_single]
    exact tile_axis_cancel Q i a

theorem subdivisionBoundary : Intermediate.subdivisionBoundary := fun _ _ m _ R => boundary_subdivide m R

end FIFN
