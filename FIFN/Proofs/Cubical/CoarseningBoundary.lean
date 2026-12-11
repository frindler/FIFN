module

public import FIFN.Proofs.Cubical.Commutator

/-! # Coarsening as a chain map on the integer lattice -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

def coarseCell {d p : ℕ} {G : Type*} [AddCommGroup G] (δ : Shift d) (Q : Cube d p) : G →+ Chain d p G :=
  if survives δ Q then Finsupp.singleAddHom (coarseCube δ Q) else 0

def coarsenHom {d p : ℕ} {G : Type*} [AddCommGroup G] (δ : Shift d) : Chain d p G →+ Chain d p G :=
  Finsupp.liftAddHom (coarseCell δ)

theorem coarsenHom_apply {d p : ℕ} {G : Type*} [AddCommGroup G] (δ : Shift d) (R : Chain d p G) :
    coarsenHom δ R = coarsen δ R := by
  change R.sum _ = R.sum _
  apply Finset.sum_congr rfl
  intro Q _
  by_cases h : survives δ Q <;> simp [coarseCell,h]

@[simp] theorem coarsen_add {d p : ℕ} {G : Type*} [AddCommGroup G] (δ : Shift d) (R S : Chain d p G) :
    coarsen δ (R+S) = coarsen δ R + coarsen δ S := by simp only [← coarsenHom_apply,map_add]

@[simp] theorem coarsen_zero {d p : ℕ} {G : Type*} [AddCommGroup G] (δ : Shift d) :
    coarsen δ (0 : Chain d p G) = 0 := by rw [← coarsenHom_apply,map_zero]

def stepActive {d p : ℕ} (δ : Shift d) (Q : Cube d p) (i : Fin p) : Prop :=
  coarseIndex (Q.base (Q.dir i)+1) (δ (Q.dir i)) ≠ coarseIndex (Q.base (Q.dir i)) (δ (Q.dir i))

theorem coarse_step (z : ℤ) (b : Bool) :
    coarseIndex (z+1) b = coarseIndex z b +
      if coarseIndex (z+1) b ≠ coarseIndex z b then 1 else 0 := by
  cases b <;> simp only [coarseIndex,Bool.false_eq_true,ite_false,ite_true] <;> split_ifs <;> omega

theorem survives_face_iff {d p : ℕ} (δ : Shift d) (Q : Cube d (p+1)) (i : Fin (p+1)) (b : Bool) :
    survives δ (Q.face i b) ↔ ∀ j, j ≠ i → stepActive δ Q j := by
  have he j : stepActive δ (Q.face i b) j ↔ stepActive δ Q (i.succAbove j) := by
    have hne : Q.dir (i.succAbove j) ≠ Q.dir i := fun h => Fin.succAbove_ne _ _ (Q.dir.injective h)
    simp [stepActive,Cube.face,hne]
  constructor
  · intro h j hj
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
    exact (he l).mp (h l)
  · intro h j
    exact (he j).mpr (h _ (Fin.succAbove_ne i j))

@[ext] theorem Cube.ext {d p : ℕ} {Q P : Cube d p} (hb : Q.base = P.base) (hd : Q.dir = P.dir) : Q = P := by
  cases Q; cases P; congr

theorem coarse_face {d p : ℕ} (δ : Shift d) (Q : Cube d (p+1)) (i : Fin (p+1)) (b : Bool) :
    coarseCube δ (Q.face i b) = (coarseCube δ Q).face i (if stepActive δ Q i then b else false) := by
  apply Cube.ext
  · funext a
    by_cases ha : a = Q.dir i
    · subst a
      cases b
      · by_cases h : stepActive δ Q i <;> simp [Cube.face,coarseCube,h]
      · have he := coarse_step (Q.base (Q.dir i)) (δ (Q.dir i))
        change coarseIndex (Q.base (Q.dir i) + (if true = true ∧ Q.dir i = Q.dir i then 1 else 0)) _ = _
        by_cases h : stepActive δ Q i
        · simp [Cube.face,coarseCube,h]; unfold stepActive at h; simpa only [ite_eq_left h] using he
        · simp [Cube.face,coarseCube,h]; exact not_ne_iff.mp h
    · simp [Cube.face,coarseCube,ha]
  · rfl

private theorem sign_pair {G : Type*} [AddCommGroup G] {p} (i : Fin p) (a : G) :
    signed i false a = -signed i true a := by unfold signed; by_cases h : i.val%2=0 <;> simp [h]

theorem boundary_coarsen {d k : ℕ} {G : Type*} [AddCommGroup G] (δ : Shift d) (R : Chain d (k+1) G) :
    boundary (coarsen δ R) = coarsen δ (boundary R) := by
  induction R using Finsupp.induction_linear with
  | zero => simp [boundary]
  | add X Y hx hy => simp [hx,hy]
  | single Q a =>
    rw [coarsen_single,boundary_single,cellBoundary,← coarsenHom_apply,map_sum]
    simp only [coarsenHom_apply,coarsen_single]
    by_cases hQ : survives δ Q
    · rw [ite_eq_left hQ,boundary_single,cellBoundary]
      apply Finset.sum_congr rfl
      intro u _
      have hu := (survives_face_iff δ Q u.1 u.2).mpr (fun j _ => hQ j)
      have ha : stepActive δ Q u.1 := hQ u.1
      simp only [ite_eq_left hu,coarse_face,ite_eq_left ha]
    · rw [ite_eq_right hQ,show boundary (0 : Chain d (k+1) G) = 0 by simp [boundary],Fintype.sum_prod_type]
      symm
      apply Finset.sum_eq_zero
      intro i _
      rw [Fintype.sum_bool]
      by_cases hi : ∀ j, j ≠ i → stepActive δ Q j
      · have hbad : ¬stepActive δ Q i := fun h => hQ (fun j => by by_cases e : j=i; subst j; exact h; exact hi j e)
        rw [ite_eq_left ((survives_face_iff δ Q i true).mpr hi),ite_eq_left ((survives_face_iff δ Q i false).mpr hi)]
        simp only [coarse_face,ite_eq_right hbad,sign_pair,Finsupp.single_neg,add_neg_cancel]
      · simp [survives_face_iff,hi]

theorem iterCoarsen_cycle {d k : ℕ} {G : Type*} [AddCommGroup G] {R : Chain d (k+1) G}
    (hb : boundary R = 0) (n : ℕ) (σ : Fin n → Shift d) : boundary (iterCoarsen R n σ) = 0 := by
  induction n with
  | zero => exact hb
  | succ j ih => rw [iterCoarsen,boundary_coarsen,ih,coarsen_zero]

theorem coarsen_mapCoeff {d p : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (δ : Shift d) (R : Chain d p G) :
    coarsen δ (mapCoeff f R) = mapCoeff f (coarsen δ R) := by
  induction R using Finsupp.induction_linear with
  | zero => simp
  | add X Y hx hy => simp [hx,hy]
  | single Q a => by_cases h : survives δ Q <;> simp [h]

end FIFN
