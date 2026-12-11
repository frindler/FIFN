module

public import Mathlib.Data.Finset.Max

/-! # Earliest covering labels

Choose a least remaining item and give its label to everything it covers.
Recurse on the uncovered items. For distinct priorities this is exactly
the rule that visits items in order and takes the earliest eligible label.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {α β : Type} [LinearOrder β]

/-- Labels are the items that created them. A smaller key means earlier
priority. The last field records the failed tests against earlier labels. -/
structure Greedy (S : Finset α) (key : α → β) (covers : α → α → Prop)
    (assign : α → α) : Prop where
  mem : ∀ x ∈ S, assign x ∈ S
  fixed : ∀ x ∈ S, assign (assign x) = assign x
  earlier : ∀ x ∈ S, key (assign x) ≤ key x
  hit : ∀ x ∈ S, covers (assign x) x
  miss : ∀ x ∈ S, ∀ y ∈ S, key (assign y) < key (assign x) → ¬ covers (assign y) x

theorem exists_greedy (S : Finset α) (key : α → β) (covers : α → α → Prop)
    (hrefl : ∀ x ∈ S, covers x x) : ∃ assign, Greedy S key covers assign := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact ⟨id, by constructor <;> simp⟩
    obtain ⟨a,ha,hmin⟩ := S.exists_min_image key hs
    let R := S.filter fun x => ¬ covers a x
    have hleft : a ∉ R := fun h => (Finset.mem_filter.mp h).2 (hrefl a ha)
    have hsub : R ⊂ S :=
      (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨a,ha,hleft⟩
    obtain ⟨f,hf⟩ := ih R hsub (fun x hx => hrefl x (hsub.1 hx))
    let g x := if x ∈ R then f x else a
    have hmem (x) : g x ∈ S := by
      unfold g
      split
      next hx => exact hsub.1 (hf.mem x hx)
      next => exact ha
    refine ⟨g, fun x _ => hmem x, ?_, ?_, ?_, ?_⟩
    · intro x _
      by_cases hx : x ∈ R
      · simp only [g, ite_eq_left hx, ite_eq_left (hf.mem x hx), hf.fixed x hx]
      · simp only [g, ite_eq_right hx, ite_eq_right hleft]
    · intro x hx
      unfold g
      split
      next hr => exact hf.earlier x hr
      next => exact hmin x hx
    · intro x hx
      unfold g
      split
      next hr => exact hf.hit x hr
      next hr => exact of_not_not (fun hn => hr (Finset.mem_filter.mpr ⟨hx,hn⟩))
    · intro x _ y _ hlt
      have hx : x ∈ R := by
        by_contra hn
        rw [show g x = a from ite_eq_right hn] at hlt
        exact (hmin _ (hmem y)).not_gt hlt
      by_cases hy : y ∈ R
      · simp only [g, ite_eq_left hx, ite_eq_left hy] at hlt ⊢
        exact hf.miss x hx y hy hlt
      · rw [show g y = a from ite_eq_right hy]
        exact (Finset.mem_filter.mp hx).2

end FIFN.Young
