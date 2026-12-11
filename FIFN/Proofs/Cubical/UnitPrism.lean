module

public import FIFN.Proofs.Cubical.AxisBoundary

/-! # The coordinate prism and its homotopy identity on the unit grid -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

@[simp] theorem slideHom_single {d p : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d) (n : ℤ) (Q : Cube d p) (x : G) :
    slideHom a n (Finsupp.single Q x) = Finsupp.single (slide Q a n) x := by simp [slideHom]

@[simp] theorem slideHom_zero_step {d p : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d) (R : Chain d p G) :
    slideHom a 0 R = R := by
  induction R using Finsupp.induction_linear with
  | zero => simp
  | add X Y hx hy => simp [hx,hy]
  | single Q x => simp

theorem boundary_slideHom {d p : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d) (n : ℤ) (R : Chain d (p+1) G) :
    boundary (slideHom a n R) = slideHom a n (boundary R) := by
  induction R using Finsupp.induction_linear with
  | zero => simp [boundary]
  | add X Y hx hy => simp [hx,hy]
  | single Q x =>
    simp only [slideHom_single,boundary_single,cellBoundary_axes,axes_slide,map_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [axisFaceTerm,dite_eq_left (show b ∈ activeAxes (slide Q a n) from hb),axisFaceTerm,dite_eq_left hb]
    simp only [faceAt_slide,axes_slide,map_sub,slideHom_single]

@[simp] theorem unitPrism_single {d p : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d) (Q : Cube d p) (x : G) :
    unitPrismHom a (Finsupp.single Q x) = prismCell a Q x := by
  apply Finsupp.liftAddHom_apply_single

theorem prism_parallel_face {d p : ℕ} {G : Type*} [AddCommGroup G] (Q : Cube d (p+1)) (a : Fin d)
    (ha : a ∈ activeAxes Q) (b : Bool) (x : G) :
    prismCell a (faceAt Q a ha b) (paritySign (coordRank (activeAxes Q) a) x) =
      Finsupp.single (slide Q a (if b then 1 else 0)) x := by
  have h : a ∉ activeAxes (faceAt Q a ha b) := by simp
  have he : extrude (faceAt Q a ha b) a h = slide Q a (if b then 1 else 0) := by
    apply Cube.eq_of_base_axes
    · exact faceAt_base Q a ha b
    · simp [Finset.insert_erase ha]
  have hr := coordRank_erase ha a
  simp only [lt_irrefl,ite_false,add_zero] at hr
  rw [prismCell,dite_eq_right h,he,faceAt_axes,hr,paritySign_self]

theorem unitPrism_identity {d p : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d) (Q : Cube d (p+1)) (x : G) :
    boundary (prismCell a Q x) + unitPrismHom a (cellBoundary Q x) =
      Finsupp.single (slide Q a 1) x - Finsupp.single Q x := by
  rw [cellBoundary_axes,map_sum]
  by_cases h : a ∈ activeAxes Q
  · rw [prismCell,dite_eq_left h,show boundary (0 : Chain d (p+2) G) = 0 by simp [boundary],zero_add,Finset.sum_eq_single a]
    · rw [axisFaceTerm,dite_eq_left h,map_sub]
      simp [prism_parallel_face]
    · intro b hb hne
      rw [axisFaceTerm,dite_eq_left hb,map_sub]
      simp only [unitPrism_single,prismCell,faceAt_axes]; simp [h,hne.symm]
    · exact fun hn => False.elim (hn h)
  · rw [prismCell,dite_eq_right h,boundary_single,cellBoundary_axes,extrude_axes,Finset.sum_insert h]
    rw [add_assoc,← Finset.sum_add_distrib]
    have hz : (∑ b ∈ activeAxes Q, (axisFaceTerm (extrude Q a h) b (paritySign (coordRank (activeAxes Q) a) x) +
        unitPrismHom a (axisFaceTerm Q b x))) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      rw [prism_extrude_sides Q a b h hb x,axisFaceTerm,dite_eq_left hb,map_sub]
      simp
    rw [hz,add_zero,axisFaceTerm,dite_eq_left (show a ∈ activeAxes (extrude Q a h) by simp)]
    simp only [faceAt_extrude_same,ite_true,Bool.false_eq_true,ite_false,slide_zero,extrude_axes,coordRank_insert h,
      lt_irrefl,add_zero,paritySign_self]

end FIFN
