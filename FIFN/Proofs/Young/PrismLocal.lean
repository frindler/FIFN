module

public import FIFN.Proofs.Young.Homotopy

/-! # Locality of the downward dyadic homotopy

Before an axis is swept, only the preceding coordinates have moved.
Each of these changes by at most one, and the sweep moves only its own
coordinate. Thus the bound on the displacement is independent of d.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p : ℕ} {G : Type*} [AddCommGroup G] {F : Cube d (p+1)}

private theorem sweep_base {a : Fin d} {P : Cube d p} {x : G}
    (hf : sweep a false (Finsupp.single P x) F ≠ 0) :
    F.base = shiftVertex P.base a (-1) := by
  by_cases hp : a ∈ activeAxes P
  · simp [prismCell,hp] at hf
  by_cases he : P.base a % 2 = 0
  · simp [sweepOp,he] at hf
  simp [sweepOp, he, prismCell, hp] at hf
  have eq : slide (extrude P a hp) a (-1) = F := by
    by_contra hn
    exact hf (Finsupp.single_eq_of_ne' hn)
  rw [← eq]
  rfl

/-- Every output face has an occupied source within one mesh unit in
each coordinate, even if many sweeps contribute to the same face. -/
theorem dyadicHomotopy_source {T : Chain d p G}
    (hf : F ∈ (dyadicHomotopy (fun _ => false) T).support) :
    ∃ Q ∈ T.support, ∀ a, Q.base a - 1 ≤ F.base a ∧ F.base a ≤ Q.base a + 1 := by
  rw [Finsupp.mem_support_iff, dyadicHomotopy, axisHomotopy, AddMonoidHom.neg_apply,
    Finsupp.neg_apply, neg_ne_zero, AddMonoidHom.finsetSum_apply, Finsupp.finsetSum_apply] at hf
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  let A := Finset.univ.filter (· < a)
  have hn : a ∉ A := by simp [A]
  have decomp : T = ∑ Q ∈ T.support, Finsupp.single Q (T Q) := T.sum_single.symm
  rw [decomp, map_sum, Finsupp.finsetSum_apply] at ha
  obtain ⟨Q,hq,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  refine ⟨Q,hq,?_⟩
  change sweep a false (partialPush (fun _ => false) A (Finsupp.single Q (T Q))) F ≠ 0 at h
  rw [partialPush_single,partialCell] at h
  split at h
  case isFalse => simp at h
  rw [AddMonoidHom.finsetSum_apply, map_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨U,hu,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hsub := (Finset.mem_powerset.mp hu).trans Finset.inter_subset_left
  rw [Finsupp.singleAddHom_apply] at h
  rw [sweep_base h]
  intro c
  simp only [shiftVertex,partialTile,withBase,offset,Bool.false_eq_true,↓reduceIte]
  by_cases he : a = c
  · subst c
    simp [hn, show a ∉ U from fun h => hn (hsub h)]
  · simp only [he,↓reduceIte]
    split_ifs <;> omega

end FIFN.Young
