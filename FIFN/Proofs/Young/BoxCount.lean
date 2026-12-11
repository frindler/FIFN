module

public import FIFN.Proofs.Young.Slicing
public import FIFN.Proofs.Cubical.CoarseningBoundary

/-! # Counting cells after dyadic coarsening

Round the centre with the same shifts as the cubes. A bound of twice an
integer on the distance of each lower corner from the centre halves at
the next step, independently of the shift and of any cancellations. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p : ℕ} {G : Type*} [AddCommGroup G]

/-- Count lower corners and overestimate the number of orientations by
the number of all functions from the active indices to the ambient axes. -/
def boxCount (d p L : ℕ) : ℕ := (2*L+1)^d * d^p

private def Near (x : Fin d → ℤ) (L : ℕ) (A : Chain d p G) : Prop :=
  ∀ Q ∈ A.support, ∀ a, x a - Q.base a ≤ L ∧ Q.base a - x a ≤ L

/-- Any family of faces with lower corners in one lattice ball. Distinct
directions at the same corner are counted separately. -/
theorem card_le_boxCount {x : Fin d → ℤ} {L : ℕ} {F : Finset (Cube d p)}
    (h : ∀ Q ∈ F, ∀ a, x a - Q.base a ≤ L ∧ Q.base a - x a ≤ L) :
    F.card ≤ boxCount d p L := by
  let idx (Q : F) (a : Fin d) : Fin (2*L+1) :=
    ⟨(Q.val.base a - x a + L).toNat, by have := h Q Q.property a; omega⟩
  let code (Q : F) : (Fin d → Fin (2*L+1)) × (Fin p → Fin d) :=
    (idx Q, Q.val.dir)
  have hi : Function.Injective code := by
    intro Q P he
    apply Subtype.ext
    apply Cube.ext
    · funext a
      have e := congrArg (fun t => ((Prod.fst t) a).val) he
      change (Q.val.base a - x a + L).toNat = (P.val.base a - x a + L).toNat at e
      have hq := h Q Q.property a
      have hp := h P P.property a
      omega
    · exact DFunLike.ext _ _ (congrFun (congrArg Prod.snd he))
  simpa [boxCount, Fintype.card_fun] using Fintype.card_le_of_injective code hi

private theorem Near.coarse {x : Fin d → ℤ} {L : ℕ} {A : Chain d p G}
    (h : Near x (2*L) A) (δ : Shift d) :
    Near (fun a => coarseIndex (x a) (δ a)) L (coarsen δ A) := by
  intro P hp a
  have hn := Finsupp.mem_support_iff.mp hp
  rw [coarsen_coeff_over δ A (Finset.Subset.refl _) P] at hn
  obtain ⟨Q,hQ,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hq,_,rfl⟩ := Finset.mem_filter.mp hQ
  have := h Q hq a
  simp only [coarseCube, coarseIndex]
  omega

private theorem near_iter {x : Fin d → ℤ} {L : ℕ} {A : Chain d p G}
    (n : ℕ) (h : Near x (L * 2^n) A) (σ : Fin n → Shift d) :
    ∃ y, Near y L (iterCoarsen A n σ) := by
  induction n generalizing L with
  | zero => exact ⟨x, by simpa [iterCoarsen] using h⟩
  | succ n ih =>
    rw [pow_succ', ← mul_assoc, mul_comm L 2] at h
    obtain ⟨y,hy⟩ := ih h (fun i => σ i.castSucc)
    exact ⟨_, hy.coarse (σ (Fin.last n))⟩

/-- Uniform in the entire history of shifts, including the empty history. -/
theorem iter_ball_card (A : Chain d p G) (x : Fin d → ℤ) (r L n : ℕ)
    (hr : r ≤ L * 2^n) (σ : Fin n → Shift d) :
    (iterCoarsen (inBall x r A) n σ).support.card ≤ boxCount d p L := by
  have h : Near x (L * 2^n) (inBall x r A) := by
    intro Q hQ a
    rw [inBall, Finsupp.support_filter, Finset.mem_filter] at hQ
    exact ((entryRadius_le_iff x Q _).mp (hQ.2.trans hr)).1 a
  obtain ⟨_,hy⟩ := near_iter n h σ
  exact card_le_boxCount hy

theorem ball_card (A : Chain d p G) (x : Fin d → ℤ) (r L : ℕ) (hr : r ≤ L) :
    (inBall x r A).support.card ≤ boxCount d p L :=
  iter_ball_card A x r L 0 (by simpa using hr) Fin.elim0

end FIFN.Young
