module

public import FIFN.Proofs.Young.Descent

/-! # The two local comparisons

These estimates apply to any subchain T and any replacement F with the same
boundary. The caller supplies the gain bound for the resulting cycle T + F.
This separates the counting argument from locating the replacement in a box. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p k : ℕ}

theorem mem_support_add (A D : Chain d p (ZMod 2)) (Q : Cube d p) :
    Q ∈ (A + D).support ↔
      (Q ∈ A.support ∧ Q ∉ D.support) ∨ (Q ∈ D.support ∧ Q ∉ A.support) := by
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply]
  exact (show ∀ x y : ZMod 2, x + y ≠ 0 ↔
    (x ≠ 0 ∧ ¬ y ≠ 0) ∨ (y ≠ 0 ∧ ¬ x ≠ 0) by decide) _ _

theorem gain_eq (A D : Chain d p (ZMod 2)) :
    gain A D = 2 * ((A.support ∩ D.support).card : ℝ) - D.support.card := by
  have hs : (A + D).support = (A.support ∪ D.support) \ (A.support ∩ D.support) := by
    ext Q
    rw [mem_support_add, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  have hsub : A.support ∩ D.support ⊆ A.support ∪ D.support :=
    Finset.inter_subset_left.trans Finset.subset_union_left
  have h := Finset.card_sdiff_add_card_eq_card hsub
  have hu := Finset.card_union_add_card_inter A.support D.support
  rw [gain, hs]
  have he : ((A.support ∪ D.support) \ (A.support ∩ D.support)).card +
      2 * (A.support ∩ D.support).card = A.support.card + D.support.card := by omega
  have hr := congrArg (fun n : ℕ => (n : ℝ)) he
  push_cast at hr
  linarith

theorem gain_add_lower (A T F : Chain d p (ZMod 2)) :
    gain A T - F.support.card ≤ gain A (T + F) := by
  have hc : (A + T + F).support.card ≤ (A + T).support.card + F.support.card :=
    (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)
  have hr : ((A + T + F).support.card : ℝ) ≤ (A + T).support.card + (F.support.card : ℝ) :=
    by exact_mod_cast hc
  unfold gain
  rw [← add_assoc]
  linarith

theorem replacement_cycle {T F : Chain d (k+1) (ZMod 2)}
    (hb : boundary F = boundary T) : boundary (T + F) = 0 := by
  rw [boundary_add, hb, add_self]

/-- Comparison for the original chain below the stopping scale. -/
theorem compare_input {A T F : Chain d p (ZMod 2)} {err : ℝ}
    (ht : T.support ⊆ A.support) (h : gain A (T + F) ≤ err) :
    (T.support.card : ℝ) ≤ F.support.card + err := by
  have hg := (gain_add_lower A T F).trans h
  rw [gain_eq, Finset.inter_eq_right.mpr ht] at hg
  linarith

/-- Comparison for the maximizing chain. Only the input faces actually shared
with T need to be charged. -/
theorem compare_maximizer {A D T F : Chain d p (ZMod 2)}
    (ht : T.support ⊆ D.support) (h : gain A (D + (T + F)) ≤ gain A D) :
    (T.support.card : ℝ) ≤ F.support.card + 2 * ((A.support ∩ T.support).card : ℝ) := by
  have hs : (A + D).support ∩ T.support = T.support \ (A.support ∩ T.support) := by
    ext Q
    rw [Finset.mem_inter, mem_support_add, Finset.mem_sdiff, Finset.mem_inter]
    have hq : Q ∈ T.support → Q ∈ D.support := fun h => ht h
    tauto
  have hc := Finset.card_sdiff_add_card_eq_card
    (show A.support ∩ T.support ⊆ T.support from Finset.inter_subset_right)
  have hr := congrArg (fun n : ℕ => (n : ℝ)) hc
  push_cast at hr
  have hn : gain (A + D) (T + F) ≤ 0 := by
    unfold gain at h ⊢
    rw [← add_assoc] at h
    linarith
  have hg := (gain_add_lower (A + D) T F).trans hn
  rw [gain_eq, hs] at hg
  linarith

end FIFN.Young
