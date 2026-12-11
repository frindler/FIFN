module

public import FIFN.Proofs.Cubical.Prism

/-! # Prism bounds for a subset of the coordinate axes -/

public section
namespace FIFN

/-- The prism induction with optional coefficient constraints. The predicates
U and V describe the pushed cycle and the accumulated prism respectively.
It suffices that a single sweep preserves both. -/
theorem partial_prism_with {d k : ℕ} {G : Type*} [NormedAddCommGroup G]
    (δ : Shift d) (A : Finset (Fin d)) {B : Chain d k G} (hb : isCycle B)
    (U : Chain d k G → Prop) (V : Chain d (k+1) G → Prop)
    (hi : U B) (hz : V 0)
    (step : ∀ (a : Fin d) (Y : Chain d k G) (P : Chain d (k+1) G), U Y → V P →
      U (axisPush a (δ a) Y) ∧ V (P + sweep a (δ a) Y)) :
    U (partialPush δ A B) ∧ ∃ P : Chain d (k+1) G, V P ∧
      boundary P = partialPush δ A B - B ∧ l1 P ≤ (2^A.card-1)*l1 B := by
  induction A using Finset.induction_on with
  | empty =>
    rw [partialPush_empty]
    exact ⟨hi, 0, hz, by simp [boundary], by simp⟩
  | insert a A ha ih =>
    obtain ⟨hY,P,hP,hbP,hmP⟩ := ih
    rw [← partialPush_insert δ ha]
    let Y := partialPush δ A B
    have hc : isCycle Y := cycle_of_difference hb hbP
    have hS := sweep_cycle a (δ a) hc
    obtain ⟨hy,hp⟩ := step a Y P hY hP
    refine ⟨hy,P+sweep a (δ a) Y,hp,?_,?_⟩
    · rw [boundary_add,hbP,hS]; change Y-B+(axisPush a (δ a) Y-Y) = _; abel
    · rw [Finset.card_insert_of_notMem ha,pow_succ']
      have hY' : l1 Y ≤ 2^A.card*l1 B := l1_partialPush δ A B
      linarith [l1_add_le P (sweep a (δ a) Y),l1_sweep a (δ a) Y]

/-- The same estimate without coefficient constraints. -/
theorem partial_prism_bound {d k : ℕ} {G : Type*} [NormedAddCommGroup G]
    (δ : Shift d) (A : Finset (Fin d)) {B : Chain d k G} (hb : isCycle B) :
    ∃ P : Chain d (k+1) G, boundary P = partialPush δ A B - B ∧
      l1 P ≤ (2^A.card-1)*l1 B := by
  obtain ⟨_,P,_,hp,hm⟩ := partial_prism_with δ A hb (fun _ => True) (fun _ => True)
    trivial trivial (fun _ _ _ _ _ => ⟨trivial,trivial⟩)
  exact ⟨P,hp,hm⟩

end FIFN
