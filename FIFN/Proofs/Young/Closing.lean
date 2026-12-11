module

public import FIFN.Proofs.Young.Groups

/-! # Closing the groups with a single dyadic homotopy

Collect each correction in its own mesh. Its boundary telescopes up the
levels, and its sum over labels vanishes before changing mesh. The latter
cancellation gives a second label at every surviving correction face.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young.GraphLabels

variable {d k R : ℕ} {A D : Chain d (k+1) (ZMod 2)} {b : Fin d → ℤ}
  (L : GraphLabels A D b R)

/-- The correction lives on the level n grid. The boundary term makes
closure transparent and keeps the possible sources local. -/
def groupCorrection (i : LevelFace d (k+1)) (n : ℕ) : Chain d (k+1) (ZMod 2) :=
  boundary (dyadicHomotopy (fun _ => false) (L.groupLevel i n)) +
    (subdivide 2 (L.groupLevel i (n+1)) - L.groupLevel i n)

/-- Equivalently, correct the discrepancy between adjacent levels and
sweep the boundary left by restricting to this label. -/
theorem groupCorrection_eq (i : LevelFace d (k+1)) (n : ℕ) :
    L.groupCorrection i n =
      subdivide 2 (L.groupLevel i (n+1) - coarsen (fun _ => false) (L.groupLevel i n)) -
        dyadicHomotopy (fun _ => false) (boundary (L.groupLevel i n)) := by
  rw [groupCorrection, subdivide_sub]
  linear_combination (norm := abel) dyadicHomotopy_identity (fun _ => false) (L.groupLevel i n)

theorem boundary_groupCorrection (i : LevelFace d (k+1)) (n : ℕ) :
    boundary (L.groupCorrection i n) =
      subdivide 2 (boundary (L.groupLevel i (n+1))) - boundary (L.groupLevel i n) := by
  rw [groupCorrection, boundary_add, boundary_boundary, zero_add, boundary_sub, boundary_subdivide]

/-- Cancellation holds separately on every grid, even when coarsening
changes the label of a surviving face. -/
theorem sum_groupCorrection (hd : fits b R D) (hc : boundary D = 0) (n : ℕ) :
    ∑ i ∈ L.created, L.groupCorrection i n = 0 := by
  simp only [groupCorrection_eq, Finset.sum_sub_distrib, subdivide, ← coarsenHom_apply,
    ← boundaryHom_apply, ← map_sum, L.sum_groupLevel hd]
  rw [boundaryHom_apply, coarsenHom_apply, dyadicLevel_closed hc, dyadicLevel_succ,
    sub_self, map_zero, map_zero, sub_self]

/-- Every surviving correction face occurs for at least one other label. -/
theorem other_label (hd : fits b R D) (hc : boundary D = 0)
    {i : LevelFace d (k+1)} (hi : i ∈ L.created) {n : ℕ} {Q : Cube d (k+1)}
    (hq : Q ∈ (L.groupCorrection i n).support) :
    ∃ j ∈ L.created, j ≠ i ∧ Q ∈ (L.groupCorrection j n).support := by
  by_contra! h
  have hz := DFunLike.congr_fun (L.sum_groupCorrection hd hc n) Q
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem i hi
    (fun j hj ne => Finsupp.notMem_support_iff.mp (h j hj ne))] at hz
  exact Finsupp.mem_support_iff.mp hq hz

/-- Restore the original origin once, after subdividing the corrections.
The last coarsening has mesh strictly larger than the box. -/
def closedGroup (i : LevelFace d (k+1)) : Chain d (k+1) (ZMod 2) :=
  moveChain b (L.groupLevel i 0 + ∑ n ∈ Finset.range (Nat.log 2 R + 1),
    subdivide (2^n) (L.groupCorrection i n))

/-- In fact the closed group has an explicit filling. Only its boundary
is used, so the size of this filling never enters the estimate. -/
theorem closedGroup_eq_boundary (hd : fits b R D) (i : LevelFace d (k+1)) :
    L.closedGroup i = boundary (moveChain b (∑ n ∈ Finset.range (Nat.log 2 R + 1),
      subdivide (2^n) (dyadicHomotopy (fun _ => false) (L.groupLevel i n)))) := by
  let T (n : ℕ) := subdivide (2^n) (L.groupLevel i n)
  have step (n : ℕ) :
      subdivide (2^n) (L.groupCorrection i n) =
        boundary (subdivide (2^n) (dyadicHomotopy (fun _ => false) (L.groupLevel i n))) +
          (T (n+1) - T n) := by
    rw [groupCorrection, subdivide_add, subdivide_sub, subdivide_comp, boundary_subdivide]
    simp only [T, pow_succ']
  have last : T (Nat.log 2 R + 1) = 0 := by
    unfold T
    rw [L.groupLevel_eq_zero hd i (Nat.lt_pow_succ_log_self (by decide) R), subdivide_zero]
  have first : T 0 = L.groupLevel i 0 := by simp [T]
  rw [closedGroup, boundary_moveChain]
  congr 1
  simp_rw [step, Finset.sum_add_distrib, Finset.sum_range_sub, last, first,
    ← boundaryHom_apply, map_sum]
  abel

theorem boundary_closedGroup (hd : fits b R D) (i : LevelFace d (k+1)) :
    boundary (L.closedGroup i) = 0 := by
  rw [L.closedGroup_eq_boundary hd, boundary_boundary]

theorem sum_closedGroup (hd : fits b R D) (hc : boundary D = 0) :
    ∑ i ∈ L.created, L.closedGroup i = D := by
  simp only [closedGroup, ← map_sum, Finset.sum_add_distrib, L.sum_groupLevel hd]
  rw [Finset.sum_comm]
  simp only [subdivide, ← map_sum, L.sum_groupCorrection hd hc, map_zero, Finset.sum_const_zero,
    add_zero, moveChain_level_zero]

end FIFN.Young.GraphLabels
