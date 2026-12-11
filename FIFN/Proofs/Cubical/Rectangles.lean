module

public import FIFN.Proofs.Cubical.Axes

/-! # Chains carried by axis-aligned integer rectangles -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

@[simp] theorem shiftVertex_zero {d : ℕ} (v : Fin d → ℤ) (a : Fin d) : shiftVertex v a 0 = v := by funext b; simp [shiftVertex]

theorem shiftVertex_add {d : ℕ} (v : Fin d → ℤ) (a : Fin d) (m n : ℤ) :
    shiftVertex (shiftVertex v a m) a n = shiftVertex v a (m+n) := by
  funext b; by_cases h : a=b <;> simp [shiftVertex,h,add_assoc]

theorem shiftVertex_comm {d : ℕ} (v : Fin d → ℤ) (a b : Fin d) (m n : ℤ) :
    shiftVertex (shiftVertex v a m) b n = shiftVertex (shiftVertex v b n) a m := by
  funext c; simp only [shiftVertex]; abel

def rectTile {d p : ℕ} (Q : Cube d p) (v : Fin d → ℤ) {L : Fin d → ℕ}
    (t : ∀ i, Fin (L (Q.dir i))) : Cube d p :=
  withBase Q (fun a => v a + ∑ i, if Q.dir i = a then (t i : ℤ) else 0)

def rect {d p : ℕ} {G : Type*} [AddCommGroup G] (Q : Cube d p) (v : Fin d → ℤ) (L : Fin d → ℕ) (a : G) : Chain d p G :=
  ∑ t : ∀ i, Fin (L (Q.dir i)), Finsupp.single (rectTile Q v t) a

theorem rect_congr {d p : ℕ} {G : Type*} [AddCommGroup G] {P Q : Cube d p} (hd : P.dir = Q.dir)
    {u v : Fin d → ℤ} (hv : u=v) {L M : Fin d → ℕ} (hl : ∀ i, L (Q.dir i) = M (Q.dir i)) (a : G) :
    rect P u L a = rect Q v M a := by
  obtain ⟨bp,dp⟩ := P; obtain ⟨bq,dq⟩ := Q
  cases hd; subst v
  have he : (fun i => L (dp i)) = (fun i => M (dp i)) := funext hl
  let form := fun (len : Fin p → ℕ) => ∑ t : ∀ i, Fin (len i),
    Finsupp.single (⟨fun b => u b + ∑ i, if dp i = b then (t i : ℤ) else 0,dp⟩ : Cube d p) a
  exact congrArg form he

theorem rect_empty {d p : ℕ} {G : Type*} [AddCommGroup G] (Q : Cube d p) (v : Fin d → ℤ) (L : Fin d → ℕ)
    (i : Fin p) (hi : L (Q.dir i) = 0) (a : G) : rect Q v L a = 0 := by
  let : IsEmpty (∀ j, Fin (L (Q.dir j))) := ⟨fun t => by have h := (t i).isLt; omega⟩
  simp [rect]

@[simp] theorem rect_neg {d p : ℕ} {G : Type*} [AddCommGroup G] (Q : Cube d p) (v) (L) (a : G) :
    rect Q v L (-a) = -rect Q v L a := by simp [rect,Finset.sum_neg_distrib]

@[simp] theorem rect_zero {d p : ℕ} {G : Type*} [AddCommGroup G] (Q : Cube d p) (v) (L) :
    rect Q v L (0:G) = 0 := by simp [rect]

theorem rect_add {d p : ℕ} {G : Type*} [AddCommGroup G] (Q : Cube d p) (v) (L) (a b : G) :
    rect Q v L (a+b) = rect Q v L a + rect Q v L b := by simp [rect,Finset.sum_add_distrib]

theorem l1_rect {d p : ℕ} {G : Type*} [NormedAddCommGroup G] (Q : Cube d p) (v) (L) (a : G) :
    l1 (rect Q v L a) ≤ (∏ i, (L (Q.dir i) : ℝ))*‖a‖ := by
  apply (l1_sum_le _ _).trans_eq
  simp [Fintype.card_pi]

private theorem rectTile_face {d p : ℕ} (Q : Cube d (p+1)) (i : Fin (p+1)) (b : Bool) (v) (L : Fin d → ℕ)
    (t : ∀ j : Fin p, Fin (L (Q.dir (i.succAbove j)))) (l : Fin (L (Q.dir i))) :
    (rectTile Q v (i.insertNth l t)).face i b =
      rectTile (Q.face i b) (shiftVertex v (Q.dir i) ((l:ℤ) + if b then 1 else 0)) t := by
  apply Cube.ext
  · funext a
    simp only [rectTile,withBase,Cube.face,shiftVertex,Fin.sum_univ_succAbove _ i,
      Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,RelEmbedding.trans_apply,Fin.succAboveOrderEmb_apply]
    by_cases h : Q.dir i=a
    · subst a; cases b <;> simp; abel
    · have h' := Ne.symm h; cases b <;> simp [h,h']
  · rfl

/-- Formula for the oriented boundary of an integer rectangle. Zero side lengths
are allowed; the two endpoint faces then cancel. -/
theorem boundary_rect {d p : ℕ} {G : Type*} [AddCommGroup G] (Q : Cube d (p+1)) (v) (L : Fin d → ℕ) (a : G) :
    boundary (rect Q v L a) = ∑ i : Fin (p+1),
      (rect (Q.face i false) (shiftVertex v (Q.dir i) (L (Q.dir i))) L (signed i true a) -
       rect (Q.face i false) v L (signed i true a)) := by
  rw [rect,← boundaryHom_apply,map_sum]
  simp only [boundaryHom_apply,boundary_single,cellBoundary,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let e := Fin.insertNthEquiv (fun j => Fin (L (Q.dir j))) i
  rw [← e.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  unfold rect
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  let f := fun z : ℕ => Finsupp.single (rectTile (Q.face i false) (shiftVertex v (Q.dir i) z) t) (signed i true a)
  change (∑ l : Fin (L (Q.dir i)), ∑ b : Bool, Finsupp.single ((rectTile Q v (i.insertNth l t)).face i b) (signed i b a)) = _
  simp only [Fintype.sum_bool,rectTile_face,signed_lower,Finsupp.single_neg,ite_true,Bool.false_eq_true,
    ite_false,add_zero,← sub_eq_add_neg]
  have he := (Fin.sum_univ_eq_sum_range (fun n => f (n+1)-f n) (L (Q.dir i))).trans (Finset.sum_range_sub f _)
  simpa [f,rectTile,withBase,Cube.face] using he

end FIFN
