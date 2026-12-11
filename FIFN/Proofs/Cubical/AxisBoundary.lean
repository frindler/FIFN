module

public import FIFN.Proofs.Cubical.Rectangles

/-! # Boundary signs in ambient-coordinate order and extrusion through one unit edge -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

noncomputable def axisSlot {d p : ℕ} (Q : Cube d p) (a : Fin d) (h : a ∈ activeAxes Q) : Fin p :=
  (axis_index Q h).choose

@[simp] theorem dir_axisSlot {d p : ℕ} (Q : Cube d p) (a : Fin d) (h : a ∈ activeAxes Q) :
    Q.dir (axisSlot Q a h) = a := (axis_index Q h).choose_spec

@[simp] theorem axisSlot_dir {d p : ℕ} (Q : Cube d p) (i : Fin p) (h : Q.dir i ∈ activeAxes Q) :
    axisSlot Q (Q.dir i) h = i := Q.dir.injective (dir_axisSlot Q _ _)

def faceAt {d p : ℕ} (Q : Cube d (p+1)) (a : Fin d) (h : a ∈ activeAxes Q) (b : Bool) := Q.face (axisSlot Q a h) b

@[simp] theorem faceAt_axes {d p : ℕ} (Q : Cube d (p+1)) (a : Fin d) (h : a ∈ activeAxes Q) (b : Bool) :
    activeAxes (faceAt Q a h b) = (activeAxes Q).erase a := by simp [faceAt,Cube.axes_face]

@[simp] theorem faceAt_base {d p : ℕ} (Q : Cube d (p+1)) (a : Fin d) (h : a ∈ activeAxes Q) (b : Bool) :
    (faceAt Q a h b).base = shiftVertex Q.base a (if b then 1 else 0) := by
  funext t; by_cases he : a = t <;> cases b <;> simp [faceAt,Cube.face,shiftVertex,he,Ne.symm,eq_comm]

def axisFaceTerm {d p : ℕ} {G : Type*} [AddCommGroup G] (Q : Cube d (p+1)) (a : Fin d) (x : G) : Chain d p G :=
  if h : a ∈ activeAxes Q then
    Finsupp.single (faceAt Q a h true) (paritySign (coordRank (activeAxes Q) a) x) -
    Finsupp.single (faceAt Q a h false) (paritySign (coordRank (activeAxes Q) a) x) else 0

theorem cellBoundary_axes {d p : ℕ} {G : Type*} [AddCommGroup G] (Q : Cube d (p+1)) (x : G) :
    cellBoundary Q x = ∑ a ∈ activeAxes Q, axisFaceTerm Q a x := by
  rw [cellBoundary,Fintype.sum_prod_type,activeAxes,Finset.sum_image (Set.injOn_of_injective Q.dir.injective)]
  apply Finset.sum_congr rfl
  intro i _
  have hi : Q.dir i ∈ activeAxes Q := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  simp [axisFaceTerm,hi,faceAt,signed_lower,signed_upper,coordRank_dir,sub_eq_add_neg]

@[simp] theorem axes_slide {d p : ℕ} (Q : Cube d p) (a : Fin d) (n : ℤ) : activeAxes (slide Q a n) = activeAxes Q := rfl
@[simp] theorem slide_zero {d p : ℕ} (Q : Cube d p) (a : Fin d) : slide Q a 0 = Q := by apply Cube.ext <;> simp [slide,withBase]
@[simp] theorem slide_slide {d p : ℕ} (Q : Cube d p) (a : Fin d) (m n : ℤ) :
    slide (slide Q a m) a n = slide Q a (m+n) := by apply Cube.ext <;> simp [slide,withBase,shiftVertex_add]

theorem faceAt_slide {d p : ℕ} (Q : Cube d (p+1)) (a b : Fin d) (n : ℤ) (hb : b ∈ activeAxes Q) (u : Bool) :
    faceAt (slide Q a n) b hb u = slide (faceAt Q b hb u) a n := by
  apply Cube.eq_of_base_axes
  · simp only [faceAt_base,slide,withBase]; rw [shiftVertex_comm]
  · exact (faceAt_axes (slide Q a n) b hb u).trans (faceAt_axes Q b hb u).symm

theorem faceAt_extrude_same {d p : ℕ} (Q : Cube d p) (a : Fin d) (h : a ∉ activeAxes Q) (u : Bool) :
    faceAt (extrude Q a h) a (by simp) u = slide Q a (if u then 1 else 0) := by
  apply Cube.eq_of_base_axes
  · simp [slide,withBase,extrude]
  · simp [h]

theorem faceAt_extrude_ne {d p : ℕ} (Q : Cube d (p+1)) (a b : Fin d) (h : a ∉ activeAxes Q)
    (hb : b ∈ activeAxes Q) (u : Bool) :
    faceAt (extrude Q a h) b (by simp [hb]) u =
      extrude (faceAt Q b hb u) a (by simp [h]) := by
  have hne : a ≠ b := fun e => h (e ▸ hb)
  apply Cube.eq_of_base_axes
  · simp [extrude]
  · simp only [faceAt_axes,extrude_axes]
    ext t; simp [Finset.mem_erase,Finset.mem_insert]; grind

theorem prism_extrude_sides {d p : ℕ} {G : Type*} [AddCommGroup G] (Q : Cube d (p+1)) (a b : Fin d)
    (ha : a ∉ activeAxes Q) (hb : b ∈ activeAxes Q) (x : G) :
    axisFaceTerm (extrude Q a ha) b (paritySign (coordRank (activeAxes Q) a) x) =
      -(prismCell a (faceAt Q b hb true) (paritySign (coordRank (activeAxes Q) b) x) -
        prismCell a (faceAt Q b hb false) (paritySign (coordRank (activeAxes Q) b) x)) := by
  have hba : b ≠ a := fun e => ha (e ▸ hb)
  have H (u : Bool) : a ∉ activeAxes (faceAt Q b hb u) := by simp [ha]
  have hs : paritySign (coordRank (insert a (activeAxes Q)) b) (paritySign (coordRank (activeAxes Q) a) x) =
      -paritySign (coordRank ((activeAxes Q).erase b) a) (paritySign (coordRank (activeAxes Q) b) x) := by
    have he := coordRank_erase hb a
    rw [coordRank_insert ha]
    rcases lt_or_gt_of_ne hba with h | h
    · simp only [h,not_lt_of_gt h,ite_false,ite_true,add_zero] at he ⊢
      rw [← he,paritySign_succ,paritySign_neg,paritySign_comm]
    · simp only [h,not_lt_of_gt h,ite_false,ite_true,add_zero] at he ⊢
      rw [paritySign_succ,he,paritySign_comm]
  rw [axisFaceTerm,dite_eq_left (show b ∈ activeAxes (extrude Q a ha) by simp [hb])]
  simp only [prismCell,faceAt_extrude_ne Q a b ha hb,faceAt_axes,extrude_axes,hs,Finsupp.single_neg]
  simp [ha]; abel

end FIFN
