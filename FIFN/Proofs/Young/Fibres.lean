module

public import FIFN.Proofs.Young.Survival

/-! # Coordinates of iterated dyadic coarsening

Each axis has its own offset. The inverse image of a coarse vertex is
a half-open interval of length `2^n`. A fine cube contributes precisely
when its active edges cross the corresponding interval endpoints.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p n : ℕ}

/-- The coordinate of a vertex after a history of shifts. -/
def idx : {n : ℕ} → (Fin n → Shift d) → Fin d → ℤ → ℤ
  | 0, _, _, z => z
  | n+1, σ, a, z =>
    coarseIndex (idx (fun i : Fin n => σ i.castSucc) a z) (σ (Fin.last n) a)

theorem idx_congr {σ τ : Fin n → Shift d} {a : Fin d}
    (h : ∀ i, σ i a = τ i a) (z : ℤ) : idx σ a z = idx τ a z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [idx, idx, h, ih (σ := fun i => σ i.castSucc)
      (τ := fun i => τ i.castSucc) (fun i => h i.castSucc)]

theorem idx_step (σ : Fin n → Shift d) (a : Fin d) (z : ℤ) :
    idx σ a (z+1) = idx σ a z ∨ idx σ a (z+1) = idx σ a z + 1 := by
  induction n with
  | zero => exact Or.inr rfl
  | succ n ih =>
    have := ih (fun i => σ i.castSucc)
    simp only [idx, coarseIndex]
    omega

/-- The shift at level `j` contributes its bit with weight `2^j`. -/
def idxOffset : {n : ℕ} → (Fin n → Shift d) → Fin d → ℤ
  | 0, _, _ => 0
  | n+1, σ, a => idxOffset (fun i : Fin n => σ i.castSucc) a +
      2^n * (if σ (Fin.last n) a then 1 else 0)

theorem idx_lt_iff (σ : Fin n → Shift d) (a : Fin d) (z y : ℤ) :
    idx σ a z < y ↔ z < 2^n * y - idxOffset σ a := by
  induction n generalizing y with
  | zero => simp [idx, idxOffset]
  | succ n ih =>
    rw [idx, coarseIndex, idxOffset, pow_succ]
    rw [show (2:ℤ)^n * 2 * y - (idxOffset (fun i : Fin n => σ i.castSucc) a +
        2^n * (if σ (Fin.last n) a then 1 else 0)) =
        2^n * (2*y - (if σ (Fin.last n) a then 1 else 0)) -
          idxOffset (fun i : Fin n => σ i.castSucc) a by ring, ← ih]
    omega

theorem idx_eq_iff (σ : Fin n → Shift d) (a : Fin d) (z y : ℤ) :
    idx σ a z = y ↔
      2^n * y - idxOffset σ a ≤ z ∧ z < 2^n * y - idxOffset σ a + 2^n := by
  have h := idx_lt_iff σ a z y
  have g := idx_lt_iff σ a z (y+1)
  rw [mul_add, mul_one] at g
  omega

theorem idx_near (σ : Fin n → Shift d) (a : Fin d) {x z : ℤ} {L : ℕ}
    (h : x-z ≤ (L:ℤ)*2^n ∧ z-x ≤ (L:ℤ)*2^n) :
    idx σ a x - idx σ a z ≤ L ∧ idx σ a z - idx σ a x ≤ L := by
  have bound (u v : ℤ) (hu : u-v ≤ (L:ℤ)*2^n) :
      idx σ a u - idx σ a v ≤ L := by
    have hv := ((idx_eq_iff σ a v _).mp rfl).2
    have ht : idx σ a u < idx σ a v + L + 1 :=
      (idx_lt_iff σ a u _).mpr (by linarith)
    omega
  exact ⟨bound x z h.1, bound z x h.2⟩

theorem idx_rep (σ : Fin n → Shift d) (a : Fin d) (z : ℤ) :
    idx σ a ((2:ℤ)^n * z) = z := by
  induction n generalizing z with
  | zero => simp [idx]
  | succ n ih =>
    rw [idx, pow_succ, mul_assoc, ih, coarseIndex]
    split <;> omega

/-- The candidate image, even when an active edge collapses. -/
def target (σ : Fin n → Shift d) (Q : Cube d p) : Cube d p :=
  ⟨fun a => idx σ a (Q.base a), Q.dir⟩

/-- All active edges have distinct image endpoints. -/
def live (σ : Fin n → Shift d) (Q : Cube d p) : Prop :=
  ∀ i, idx σ (Q.dir i) (Q.base (Q.dir i)+1) ≠ idx σ (Q.dir i) (Q.base (Q.dir i))

theorem live_succ (σ : Fin (n+1) → Shift d) (Q : Cube d p) :
    live σ Q ↔ live (fun i : Fin n => σ i.castSucc) Q ∧
      survives (σ (Fin.last n)) (target (fun i : Fin n => σ i.castSucc) Q) := by
  let τ := fun i : Fin n => σ i.castSucc
  have step (h : live τ Q) (i : Fin p) :=
    (idx_step τ (Q.dir i) (Q.base (Q.dir i))).resolve_left (h i)
  change (∀ i, coarseIndex (idx τ (Q.dir i) (Q.base (Q.dir i)+1)) (σ (Fin.last n) (Q.dir i)) ≠
    coarseIndex (idx τ (Q.dir i) (Q.base (Q.dir i))) (σ (Fin.last n) (Q.dir i))) ↔ _
  constructor
  · intro h
    have hl : live τ Q := fun i e => h i (congrArg (fun z => coarseIndex z _) e)
    exact ⟨hl, fun i => step hl i ▸ h i⟩
  · rintro ⟨hl, hs⟩ i
    rw [step hl i]
    exact hs i

theorem iter_zero (σ : Fin n → Shift d) :
    iterCoarsen (0 : Chain d p (ZMod 2)) n σ = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterCoarsen, ih, coarsen_zero]

theorem iter_add (σ : Fin n → Shift d) (A B : Chain d p (ZMod 2)) :
    iterCoarsen (A+B) n σ = iterCoarsen A n σ + iterCoarsen B n σ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterCoarsen, ih, coarsen_add, iterCoarsen, iterCoarsen]

theorem iter_single (σ : Fin n → Shift d) (Q : Cube d p) (v : ZMod 2) :
    iterCoarsen (Finsupp.single Q v) n σ =
      if live σ Q then Finsupp.single (target σ Q) v else 0 := by
  induction n with
  | zero =>
    rw [ite_eq_left (show live σ Q by simp [live, idx])]
    rfl
  | succ n ih =>
    rw [iterCoarsen, ih, live_succ]
    by_cases h : live (fun i : Fin n => σ i.castSucc) Q
    · rw [ite_eq_left h, coarsen_single, and_iff_right h]
      rfl
    · rw [ite_eq_right h, coarsen_zero, ite_eq_right (fun e => h e.1)]

/-- The existing support estimate on one edge bounds the probability
of a cut, without counting shift histories. -/
theorem idx_average (d n : ℕ) (a : Fin d) (z : ℤ) :
    average (fun σ : Fin n → Shift d =>
      if idx σ a (z+1) ≠ idx σ a z then (1:ℝ) else 0) ≤ 1 / (2:ℝ)^n := by
  let Q : Cube d 1 := ⟨fun _ => z,
    OrderEmbedding.ofStrictMono (fun _ => a) (by intro i j hij; omega)⟩
  have h := avg_support_iter (show 1 ≤ d from Nat.zero_lt_of_lt a.isLt)
    (Finsupp.single Q (1 : ZMod 2)) n
  simp only [Finsupp.support_single _ one_ne_zero, Finset.card_singleton,
    Nat.cast_one, pow_one] at h
  refine le_trans (average_mono (fun σ => ?_)) h
  rw [iter_single]
  have eq : live σ Q ↔ idx σ a (z+1) ≠ idx σ a z :=
    ⟨fun g => g 0, fun g _ => g⟩
  rw [eq]
  split <;> simp

end FIFN.Young
