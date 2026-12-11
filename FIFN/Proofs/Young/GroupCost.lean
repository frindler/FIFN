module

public import FIFN.Proofs.Young.GroupLocal

/-! # Total cost of closing the label groups

Each changed face pays only for its own label and at most two levels.
At either level the possible correction faces fit in one box of radius
two. Count them before subdivision, retaining their physical weight.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young.GraphLabels

variable {d k R : ℕ} {A D : Chain d (k+1) (ZMod 2)} {b : Fin d → ℤ}
  (L : GraphLabels A D b R) {ε : ℝ}

private def pays (u : LevelFace d (k+1) × ℕ) (a : LevelFace d (k+1)) : Prop :=
  L.assign a = u.1 ∧ (a.1 = u.2 ∨ a.1 = u.2+1)

private theorem pays_at_most_twice (S : Finset (LevelFace d (k+1) × ℕ)) (a : LevelFace d (k+1)) :
    (S.filter (fun u => L.pays u a)).card ≤ 2 := by
  have sub : S.filter (fun u => L.pays u a) ⊆ {(L.assign a,a.1), (L.assign a,a.1-1)} := by
    rintro ⟨i,n⟩ h
    obtain ⟨_,rfl,h | h⟩ := Finset.mem_filter.mp h
    all_goals simp [h]
  exact (Finset.card_le_card sub).trans Finset.card_le_two

private theorem correction_cost (hd : fits b R D) (hc : boundary D = 0)
    {i : LevelFace d (k+1)} (hi : i ∈ L.created) (n : ℕ) :
    ((2:ℝ)^n)^(k+1) * (L.groupCorrection i n).support.card ≤
      ∑ a ∈ L.changedFaces.filter (L.pays (i,n)),
        (boxCount d (k+1) 2 : ℝ) * (faceMesh a : ℝ)^(k+1) := by
  let S := L.changedFaces.filter (L.pays (i,n))
  let T := (L.groupCorrection i n).support
  let B (a : LevelFace d (k+1)) := T.filter fun Q => nearVertex (sourceBase n a) 2 Q.base
  have sub : T ⊆ S.biUnion B := by
    intro Q hq
    obtain ⟨a,ha,he,hn,hx⟩ := L.correction_source hd hc hi hq
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,he,hn⟩,
      Finset.mem_filter.mpr ⟨hq,hx⟩⟩
  have card : T.card ≤ S.card * boxCount d (k+1) 2 :=
    (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul S B _
      (fun a _ => card_le_boxCount (x := sourceBase n a) (fun _ h => (Finset.mem_filter.mp h).2)))
  calc
    _ ≤ ((2:ℝ)^n)^(k+1) * ((S.card * boxCount d (k+1) 2 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card) (by positivity)
    _ = ∑ _a ∈ S, (boxCount d (k+1) 2 : ℝ) * ((2:ℝ)^n)^(k+1) := by
      rw [Nat.cast_mul, Finset.sum_const, nsmul_eq_mul]
      rw [mul_comm, mul_assoc]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨_,_,hn⟩ := Finset.mem_filter.mp ha
      have h : n ≤ a.1 := by
        change a.1 = n ∨ a.1 = n+1 at hn
        omega
      have hm : (2:ℝ)^n ≤ faceMesh a := by
        simpa [faceMesh] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) (by positivity)

/-- Bound the weighted corrections at every truncation by the distinct
faces that meet a change of label. -/
theorem weighted_groupCorrection (hd : fits b R D) (hc : boundary D = 0) (N : ℕ) :
    (∑ i ∈ L.created, ∑ n ∈ Finset.range N,
      ((2:ℝ)^n)^(k+1) * (L.groupCorrection i n).support.card) ≤
      2 * (boxCount d (k+1) 2 : ℝ) * ∑ a ∈ L.changedFaces, (faceMesh a : ℝ)^(k+1) := by
  let S := L.created ×ˢ Finset.range N
  calc
    _ ≤ ∑ u ∈ S, ∑ a ∈ L.changedFaces.filter (L.pays u),
        (boxCount d (k+1) 2 : ℝ) * (faceMesh a : ℝ)^(k+1) := by
      rw [Finset.sum_product]
      exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun n _ =>
        L.correction_cost hd hc hi n
    _ ≤ _ := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast L.pays_at_most_twice S a) (by positivity)

/-- The base and the first N corrections, counted before cancellation. -/
def groupCost (i : LevelFace d (k+1)) (N : ℕ) : ℝ :=
  ((L.groupLevel i 0).support.card : ℝ) + ∑ n ∈ Finset.range N,
    ((2:ℝ)^n)^(k+1) * (L.groupCorrection i n).support.card

theorem groupCost_nonneg (i : LevelFace d (k+1)) (N : ℕ) : 0 ≤ L.groupCost i N := by
  unfold groupCost
  positivity

def groupCostConstant (d k : ℕ) : ℝ :=
  selectedUpper d k + 2 * (boxCount d (k+1) 2 : ℝ) * seamConstant d k

theorem groupCostConstant_pos (d k : ℕ) : 0 < groupCostConstant d k := by
  have := labelChangeConstant_nonneg d k
  have := packingConstant_pos d k
  exact add_pos_of_pos_of_nonneg (selectedUpper_pos d k) (by unfold seamConstant; positivity)

/-- The bottom faces occur once in total. All extra cost comes from changes of label. -/
theorem sum_groupCost (hs : Stop A ε b R D) (ha : boundary A = 0)
    (he : ε ≤ patchThreshold d k) (N : ℕ) :
    ∑ i ∈ L.created, L.groupCost i N ≤ groupCostConstant d k * (R:ℝ)^(k+1) := by
  have hε := he.trans ((patchThreshold_le d k).trans (stopThreshold_le_one d k))
  simp only [groupCost, Finset.sum_add_distrib]
  rw [← Nat.cast_sum, L.sum_card_groupLevel hs.contained, dyadicLevel_zero, card_moveChain,
    groupCostConstant, add_mul, mul_assoc]
  exact add_le_add (hs.selected_card ha hε) ((L.weighted_groupCorrection hs.contained hs.closed N).trans
    (mul_le_mul_of_nonneg_left (L.weighted_changedFaces hs ha he) (by positivity)))

/-- Subdivision gives each correction face exactly its physical weight.
Cancellation on the unit lattice can only reduce the final count. -/
theorem card_closedGroup (i : LevelFace d (k+1)) :
    ((L.closedGroup i).support.card : ℝ) ≤ L.groupCost i (Nat.log 2 R + 1) := by
  rw [closedGroup, card_moveChain, groupCost]
  generalize Nat.log 2 R + 1 = N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ← add_assoc]
    apply (card_add_le _ _).trans
    rw [card_subdivide_dyadic]
    exact add_le_add_left ih _

theorem sum_card_closedGroup (hs : Stop A ε b R D) (ha : boundary A = 0)
    (he : ε ≤ patchThreshold d k) :
    (∑ i ∈ L.created, ((L.closedGroup i).support.card : ℝ)) ≤
      groupCostConstant d k * (R:ℝ)^(k+1) :=
  (Finset.sum_le_sum fun i _ => L.card_closedGroup i).trans (L.sum_groupCost hs ha he _)

end FIFN.Young.GraphLabels

namespace FIFN.Young

/-- One mod-two cycle per graph, with a budget for all the whole mesh
faces used to represent these cycles. -/
theorem Stop.closed_groups {d k R : ℕ} {A D : Chain d (k+1) (ZMod 2)}
    {b : Fin d → ℤ} {ε : ℝ} (hs : Stop A ε b R D) (ha : boundary A = 0)
    (he : ε ≤ patchThreshold d k) :
    ∃ L : GraphLabels A D b R,
      (∀ i ∈ L.created, boundary (L.closedGroup i) = 0) ∧
      (∑ i ∈ L.created, L.closedGroup i) = D ∧
      (∑ i ∈ L.created, L.groupCost i (Nat.log 2 R + 1)) ≤
        GraphLabels.groupCostConstant d k * (R:ℝ)^(k+1) := by
  obtain ⟨L⟩ := hs.exists_graph_labels ha he
  exact ⟨L,fun i _ => L.boundary_closedGroup hs.contained i,
    L.sum_closedGroup hs.contained hs.closed,L.sum_groupCost hs ha he _⟩

end FIFN.Young
