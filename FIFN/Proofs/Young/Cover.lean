module

public import FIFN.Proofs.Young.Slicing

/-! # Doubling a lattice box

Each unit cube lies on one side of each integer midplane, possibly touching
it. Choose the side from the lower corner, taking the positive side at a tie.
Thus the smaller boxes cover even the cubes required to lie wholly inside.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN.Young

variable {G : Type*} [AddCommGroup G]

theorem ball_double_le {d p : ℕ} (A : Chain d p G) (r : ℕ) (x : Fin d → ℤ)
    {K : ℝ} (h : ∀ y, ((inBall y r A).support.card : ℝ) ≤ K) :
    ((inBall x (2*r) A).support.card : ℝ) ≤ (2:ℝ)^d * K := by
  let centre (δ : Shift d) (a : Fin d) := if δ a then x a + r else x a - r
  let tiles (δ : Shift d) := (inBall (centre δ) r A).support
  have hs : (inBall x (2*r) A).support ⊆ Finset.univ.biUnion tiles := by
    intro Q hQ
    obtain ⟨ha,he⟩ := Finset.mem_filter.mp hQ
    obtain ⟨hb,ht⟩ := (entryRadius_le_iff x Q (2*r)).mp he
    let δ : Shift d := fun a => decide (x a ≤ Q.base a)
    refine Finset.mem_biUnion.mpr ⟨δ, Finset.mem_univ _, Finset.mem_filter.mpr ⟨ha, ?_⟩⟩
    apply (entryRadius_le_iff (centre δ) Q r).mpr
    constructor
    · intro a
      have := hb a
      simp only [centre, δ, decide_eq_true_eq]
      split <;> omega
    · intro i
      have := ht i
      simp only [centre, δ, decide_eq_true_eq]
      split <;> omega
  calc
    _ ≤ ∑ δ : Shift d, ((tiles δ).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hs).trans Finset.card_biUnion_le
    _ ≤ ∑ _δ : Shift d, K := Finset.sum_le_sum fun δ _ => h (centre δ)
    _ = _ := by simp [Shift]

theorem ball_expand_le {d p : ℕ} (A : Chain d p G) (r n : ℕ) (x : Fin d → ℤ)
    {K : ℝ} (h : ∀ y, ((inBall y r A).support.card : ℝ) ≤ K) :
    ((inBall x (2^n*r) A).support.card : ℝ) ≤ ((2:ℝ)^d)^n * K := by
  induction n generalizing x with
  | zero => simpa using h x
  | succ n ih =>
    rw [pow_succ' (2:ℕ), mul_assoc, pow_succ' ((2:ℝ)^d), mul_assoc]
    exact ball_double_le A _ x ih

end FIFN.Young
