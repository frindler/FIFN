module

public import FIFN.Proofs.Cubical.Prism

/-! # A common additive prism for one dyadic step

Sweep the axes in their natural order, with the sign giving identity
minus subdivided coarsening. Fixing the order makes the same operator
available on all label groups, including chains with nonzero boundary.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p : ℕ} {G : Type*} [AddCommGroup G] (δ : Shift d)

/-- Before sweeping an axis, push just the smaller axes in the set. -/
def axisHomotopy (A : Finset (Fin d)) : Chain d p G →+ Chain d (p+1) G :=
  -(∑ a ∈ A, (sweep a (δ a)).comp (partialPush δ (A.filter (· < a))))

theorem axisHomotopy_insert {A : Finset (Fin d)} {a : Fin d}
    (ha : ∀ x ∈ A, x < a) (T : Chain d p G) :
    axisHomotopy δ (insert a A) T =
      axisHomotopy δ A T - sweep a (δ a) (partialPush δ A T) := by
  have hn : a ∉ A := fun h => lt_irrefl _ (ha a h)
  have htop : (insert a A).filter (· < a) = A := by
    rw [Finset.filter_insert, ite_eq_right (lt_irrefl _), Finset.filter_true_of_mem ha]
  have hprev (x) (hx : x ∈ A) : (insert a A).filter (· < x) = A.filter (· < x) := by
    rw [Finset.filter_insert, ite_eq_right (ha x hx).not_gt]
  unfold axisHomotopy
  rw [Finset.sum_insert hn, htop, neg_add_rev, AddMonoidHom.add_apply, sub_eq_add_neg]
  congr 3
  apply Finset.sum_congr rfl
  intro x hx
  rw [hprev x hx]

/-- The common prism on the whole grid. -/
def dyadicHomotopy : Chain d p G →+ Chain d (p+1) G := axisHomotopy δ Finset.univ

/-- The coordinate homotopy of the manuscript, with the sign used for
replacing a chain by its coarsening. The bundled map also acts on
chains with nonzero boundary. -/
theorem dyadicHomotopy_eq (T : Chain d p G) :
    dyadicHomotopy δ T = -coarseningHomotopy δ T := by
  have earlier (a : Fin d) : Finset.univ.filter (· < a) = Finset.Iio a := by ext; simp
  simp only [dyadicHomotopy, axisHomotopy, AddMonoidHom.neg_apply,
    AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, earlier, coarseningHomotopy]

theorem dyadicHomotopy_identity (T : Chain d (p+1) G) :
    boundary (dyadicHomotopy δ T) + dyadicHomotopy δ (boundary T) =
      T - subdivide 2 (coarsen δ T) := by
  rw [← partialPush_univ, dyadicHomotopy, dyadicHomotopy]
  generalize (Finset.univ : Finset (Fin d)) = A
  induction A using Finset.induction_on_max with
  | empty => simp [axisHomotopy, partialPush_empty, boundary]
  | insert a A ha ih =>
    rw [axisHomotopy_insert δ ha, axisHomotopy_insert δ ha, boundary_sub,
      ← partialPush_insert δ (fun h => lt_irrefl _ (ha a h)),
      ← boundary_partialPush]
    linear_combination (norm := abel) ih - dyadic_prism_homotopy a (δ a) (partialPush δ A T)

theorem dyadicHomotopy_cycle {T : Chain d p G} (ht : isCycle T) :
    boundary (dyadicHomotopy δ T) = T - subdivide 2 (coarsen δ T) := by
  rw [dyadicHomotopy_eq, ← boundaryHom_apply, map_neg, boundaryHom_apply,
    boundary_coarseningHomotopy_cycle δ ht, neg_sub]

theorem dyadicHomotopy_vertices (T : Chain d 0 G) :
    boundary (dyadicHomotopy δ T) = T - subdivide 2 (coarsen δ T) :=
  dyadicHomotopy_cycle δ (by intro q e; omega)

theorem l1_dyadicHomotopy {E : Type*} [NormedAddCommGroup E] (T : Chain d p E) :
    l1 (dyadicHomotopy δ T) ≤ (2^d - 1) * l1 T := by
  have bound (A : Finset (Fin d)) : l1 (axisHomotopy δ A T) ≤ (2^A.card - 1) * l1 T := by
    induction A using Finset.induction_on_max with
    | empty => simp [axisHomotopy]
    | insert a A ha ih =>
      rw [axisHomotopy_insert δ ha, sub_eq_add_neg,
        Finset.card_insert_of_notMem (fun h => lt_irrefl _ (ha a h)), pow_succ']
      apply (l1_add_le _ _).trans
      rw [l1_neg]
      linarith [(l1_sweep a (δ a) (partialPush δ A T)).trans (l1_partialPush δ A T)]
  simpa only [dyadicHomotopy, Finset.card_univ, Fintype.card_fin] using bound Finset.univ

end FIFN.Young
