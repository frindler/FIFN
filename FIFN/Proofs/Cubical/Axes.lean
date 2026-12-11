module

public import FIFN.Proofs.Cubical.SubdivisionBoundary
public import Mathlib.Data.Finset.Sort

/-! # Cubes described by their vertex and finite set of axes -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

theorem Cube.dir_eq_of_axes {d p : ℕ} {Q P : Cube d p} (h : activeAxes Q = activeAxes P) : Q.dir = P.dir := by
  let s := activeAxes P
  have hs : s.card = p := card_activeAxes P
  have hQ : Q.dir = s.orderEmbOfFin hs := Finset.orderEmbOfFin_unique' hs (fun i => by
    change Q.dir i ∈ activeAxes P; rw [← h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hP : P.dir = s.orderEmbOfFin hs := Finset.orderEmbOfFin_unique' hs (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact hQ.trans hP.symm

theorem Cube.eq_of_base_axes {d p : ℕ} {Q P : Cube d p} (h : Q.base = P.base) (h' : activeAxes Q = activeAxes P) :
    Q = P := Cube.ext h (Cube.dir_eq_of_axes h')

theorem Cube.axes_face {d p : ℕ} (Q : Cube d (p+1)) (i : Fin (p+1)) (b : Bool) :
    activeAxes (Q.face i b) = (activeAxes Q).erase (Q.dir i) := by
  ext a
  simp only [activeAxes,Cube.face,Finset.mem_image,Finset.mem_univ,true_and,RelEmbedding.trans_apply,
    Fin.succAboveOrderEmb_apply,Finset.mem_erase]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨fun e => Fin.succAbove_ne i j (Q.dir.injective e),⟨i.succAbove j,rfl⟩⟩
  · rintro ⟨hne,j,rfl⟩
    obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq (show j ≠ i from fun e => hne (congrArg Q.dir e))
    exact ⟨l,congrArg Q.dir hl⟩

theorem coordRank_dir {d p : ℕ} (Q : Cube d p) (i : Fin p) : coordRank (activeAxes Q) (Q.dir i) = i.val := by
  have he : ((activeAxes Q).filter (· < Q.dir i)) = (Finset.Iio i).image Q.dir := by
    ext a
    simp only [activeAxes,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_Iio]
    constructor
    · rintro ⟨⟨j,rfl⟩,hj⟩
      exact ⟨j,Q.dir.lt_iff_lt.mp hj,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,rfl⟩,Q.dir.strictMono hj⟩
  rw [coordRank,he,Finset.card_image_of_injective _ Q.dir.injective,Fin.card_Iio]

@[simp] theorem axes_withBase {d p : ℕ} (Q : Cube d p) (v) : activeAxes (withBase Q v) = activeAxes Q := rfl

@[simp] theorem extrude_axes {d p : ℕ} (Q : Cube d p) (a : Fin d) (h : a ∉ activeAxes Q) :
    activeAxes (extrude Q a h) = insert a (activeAxes Q) := Finset.image_orderEmbOfFin_univ _ _

theorem axis_index {d p : ℕ} (Q : Cube d p) {a : Fin d} (h : a ∈ activeAxes Q) : ∃ i, Q.dir i = a := by
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h; exact ⟨i,hi⟩

theorem coordRank_insert {d : ℕ} {s : Finset (Fin d)} {a : Fin d} (h : a ∉ s) (b : Fin d) :
    coordRank (insert a s) b = coordRank s b + if a < b then 1 else 0 := by
  by_cases hab : a < b <;> simp [coordRank,Finset.filter_insert,h,hab]

theorem coordRank_erase {d : ℕ} {s : Finset (Fin d)} {a : Fin d} (h : a ∈ s) (b : Fin d) :
    coordRank (s.erase a) b + (if a < b then 1 else 0) = coordRank s b := by
  simpa [Finset.insert_erase h] using (coordRank_insert (s := s.erase a) (a := a) (by simp) b).symm

@[simp] theorem paritySign_succ {G : Type*} [AddCommGroup G] (n : ℕ) (x : G) :
    paritySign (n+1) x = -paritySign n x := by
  have he : (n+1)%2=0 ↔ ¬n%2=0 := by omega
  by_cases h : n%2=0 <;> simp [paritySign,he,h]

@[simp] theorem paritySign_self {G : Type*} [AddCommGroup G] (n : ℕ) (x : G) :
    paritySign n (paritySign n x) = x := by by_cases h : n%2=0 <;> simp [paritySign,h]

@[simp] theorem paritySign_neg {G : Type*} [AddCommGroup G] (n : ℕ) (x : G) :
    paritySign n (-x) = -paritySign n x := by by_cases h : n%2=0 <;> simp [paritySign,h]

theorem paritySign_comm {G : Type*} [AddCommGroup G] (m n : ℕ) (x : G) :
    paritySign m (paritySign n x) = paritySign n (paritySign m x) := by
  by_cases hm : m%2=0 <;> by_cases hn : n%2=0 <;> simp [paritySign,hm,hn]

theorem signed_upper {G : Type*} [AddCommGroup G] {k : ℕ} (i : Fin k) (a : G) :
    signed i true a = paritySign i.val a := by simp [signed,paritySign]

end FIFN
