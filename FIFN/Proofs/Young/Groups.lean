module

public import FIFN.Proofs.Young.Seams

/-! # Group each dyadic level by graph label

Each occupied face contributes its original coefficient to exactly one
group. No coarsening step is required to preserve that assignment.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young.GraphLabels

variable {d k R : ℕ} {A D : Chain d (k+1) (ZMod 2)} {b : Fin d → ℤ}
  (L : GraphLabels A D b R) {i j : LevelFace d (k+1)} {n : ℕ} {Q : Cube d (k+1)}

/-- The part assigned to label i, still in units of the level n mesh. -/
def groupLevel (i : LevelFace d (k+1)) (n : ℕ) : Chain d (k+1) (ZMod 2) :=
  (dyadicLevel b D n).filter fun Q => L.assign (n,Q) = i

theorem mem_groupLevel :
    Q ∈ (L.groupLevel i n).support ↔
      Q ∈ (dyadicLevel b D n).support ∧ L.assign (n,Q) = i := by
  rw [groupLevel, Finsupp.support_filter, Finset.mem_filter]

theorem disjoint_groupLevel (hne : i ≠ j) (n : ℕ) :
    Disjoint (L.groupLevel i n).support (L.groupLevel j n).support :=
  Finset.disjoint_left.mpr fun _ hi hj =>
    hne ((L.mem_groupLevel.mp hi).2.symm.trans (L.mem_groupLevel.mp hj).2)

theorem sum_groupLevel (hd : fits b R D) (n : ℕ) :
    ∑ i ∈ L.created, L.groupLevel i n = dyadicLevel b D n := by
  ext Q
  rw [Finsupp.finsetSum_apply]
  by_cases h : Q ∈ (dyadicLevel b D n).support
  · have hi := L.assigned ((hd.mem_levelFaces (i := (n,Q))).mpr h)
    simp [groupLevel, Finsupp.filter_apply, hi]
  · simp [groupLevel, Finsupp.filter_apply, Finsupp.notMem_support_iff.mp h]

theorem sum_card_groupLevel (hd : fits b R D) (n : ℕ) :
    ∑ i ∈ L.created, (L.groupLevel i n).support.card = (dyadicLevel b D n).support.card := by
  simp only [groupLevel, Finsupp.support_filter]
  exact (Finset.card_eq_sum_card_fiberwise (f := fun Q => L.assign (n,Q))
    (fun Q h => L.assigned ((hd.mem_levelFaces (i := (n,Q))).mpr h))).symm

theorem groupLevel_eq_zero (hd : fits b R D) (i : LevelFace d (k+1)) (hr : R < 2^n) :
    L.groupLevel i n = 0 := by
  rw [groupLevel, hd.dyadicLevel_eq_zero hr, Finsupp.filter_zero]

/-- Each group stops already at the mesh of its own label. -/
theorem groupLevel_eq_zero_of_mesh (hd : fits b R D) (hi : faceMesh i < 2^n) :
    L.groupLevel i n = 0 := by
  by_contra hn
  obtain ⟨Q,h⟩ := Finsupp.support_nonempty_iff.mpr hn
  obtain ⟨hq,rfl⟩ := L.mem_groupLevel.mp h
  exact hi.not_ge (L.mesh_le ((hd.mem_levelFaces (i := (n,Q))).mpr hq))

end FIFN.Young.GraphLabels
