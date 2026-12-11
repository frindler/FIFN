module

public import FIFN.Proofs.Young.Alignment

/-! # Comparing two first-odd descents

At every mesh large enough to protect a rectangle, the selected cells
meet exactly the same odd rectangles. Their labels may differ. A missing
rectangle would force a split, at which point the margins identify the
labels and the first-child rule gives a contradiction.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

theorem ParityPartition.symm {ι : Type} [DecidableEq (ι → ℤ)]
    {X Y : Finset (ι → ℤ)} {b m : ℕ} {P : Finset (HeightBox ι)}
    (hp : ParityPartition X Y b m P) : ParityPartition Y X b m P :=
  ⟨by rw [Finset.union_comm]; exact hp.toGapPartition, fun R hr => (hp.same R hr).symm⟩

variable {d p N j M b m : ℕ} {J : Fin p ↪o Fin d} {σ : Fin N → Shift d}
  {X Y : Finset (Height J)} {P : Finset (HeightBox {a // a ∉ axes J})} {u v : Height J}

/-- Under alignment, the selected child in X is also an odd candidate in Y. -/
private theorem compare_child (hy : Descends J σ Y v) (hj : j < N)
    (ha : Aligned J σ j X Y P u)
    (he : traceBoxes J σ (j+1) X P (cell J σ (j+1) u) =
          traceBoxes J σ (j+1) Y P (cell J σ (j+1) v))
    (ho : Odd (traceBoxes J σ j X P (cell J σ j u)).card)
    (parity : ∀ c, Odd (cellPart J σ j Y c).card ↔ Odd (traceBoxes J σ j Y P c).card) :
    labelLE J (cell J σ j v) (cell J σ j u) ∧
      traceBoxes J σ j X P (cell J σ j u) = traceBoxes J σ j Y P (cell J σ j u) := by
  obtain ⟨eq,z,hz,hpar,hc⟩ := ha.transport he (Finset.card_pos.mp ho.pos)
  refine ⟨?_,eq⟩
  rw [← hc]
  apply hy.first j hj z hz hpar
  rw [hc, parity, ← eq]
  exact ho

private theorem trace_subset (hp : ParityPartition X Y b m P)
    (hx : Descends J σ X u) (hy : Descends J σ Y v)
    (my : Margins J σ M Y) (hm : 0 < M) (hj : j < N) (hs : m*M ≤ 2^j)
    (he : traceBoxes J σ (j+1) X P (cell J σ (j+1) u) =
          traceBoxes J σ (j+1) Y P (cell J σ (j+1) v))
    (px : ∀ c, Odd (cellPart J σ j X c).card ↔ Odd (traceBoxes J σ j X P c).card)
    (py : ∀ c, Odd (cellPart J σ j Y c).card ↔ Odd (traceBoxes J σ j Y P c).card) :
    traceBoxes J σ j X P (cell J σ j u) ⊆ traceBoxes J σ j Y P (cell J σ j v) := by
  by_contra hn
  have ha := aligned_of_missing hp he my hm hj hs hy.mem hn
  obtain ⟨hvu,eq⟩ := compare_child hy hj ha he ((px _).mp (hx.odd j hj.le)) py
  have huv := (compare_child hx hj (ha.symm he) he.symm ((py _).mp (hy.odd j hj.le)) px).1
  have e := labelLE_antisymm huv hvu
  exact hn (by rw [eq,e])

/-- The invariant holds down to and including mesh `m*M`. No agreement
of the actual cell labels is required, even at the top. -/
theorem Descends.common_trace (hx : Descends J σ X u) (hy : Descends J σ Y v)
    (hp : ParityPartition X Y b m P) (hm : 0 < M)
    (mx : Margins J σ M X) (my : Margins J σ M Y)
    (tx : ∀ x ∈ X, cell J σ N x = cell J σ N u)
    (ty : ∀ y ∈ Y, cell J σ N y = cell J σ N v)
    (hj : j ≤ N) (hs : m*M ≤ 2^j) :
    traceBoxes J σ j X P (cell J σ j u) = traceBoxes J σ j Y P (cell J σ j v) ∧
    Odd (traceBoxes J σ j X P (cell J σ j u)).card := by
  have px (i : ℕ) (hi : m*M ≤ 2^i) (c : Height J) :=
    hp.toGapPartition.cell_odd Finset.subset_union_left hm mx
      (fun x h y h' => (tx x h).trans (tx y h').symm) (c := c) hi
  induction hj using Nat.decreasingInduction with
  | self =>
    refine ⟨?_, (px N hs _).mp (hx.odd N le_rfl)⟩
    rw [traceBoxes_top J σ X P u tx, traceBoxes_top J σ Y P v ty, hp.oddBoxes_eq]
  | of_succ j hj ih =>
    have py (c : Height J) :=
      hp.toGapPartition.cell_odd Finset.subset_union_right hm my
        (fun x h y h' => (ty x h).trans (ty y h').symm) (c := c) hs
    have he := (ih (hs.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)))).1
    exact ⟨Finset.Subset.antisymm (trace_subset hp hx hy my hm hj hs he (px j hs) py)
      (trace_subset hp.symm hy hx mx hm hj hs he.symm py (px j hs)),
      (px j hs _).mp (hx.odd j hj.le)⟩

/-- Use the smallest protected mesh. The subtraction covers the unit
mesh exactly, including rectangles of width zero. -/
private theorem protected_mesh (h : m*M ≤ 2^N) :
    ∃ j ≤ N, m*M ≤ 2^j ∧ 2^j - 1 ≤ 2*(m*M) := by
  have ex : ∃ j : ℕ, m*M ≤ 2^j := ⟨N,h⟩
  refine ⟨Nat.find ex, Nat.find_min' ex h, Nat.find_spec ex, ?_⟩
  cases he : Nat.find ex with
  | zero => simp
  | succ i =>
    have := Nat.find_min ex (show i < Nat.find ex by omega)
    rw [pow_succ]
    omega

private theorem cell_coord (he : cell J σ j u = cell J σ j v) (a) :
    |u a - v a| ≤ ((2^j - 1 : ℕ) : ℤ) := by
  have h := (rectEntry_le_iff ..).mp (Nat.le_sub_one_of_lt (cell_close he)) a
  rw [abs_le]
  omega

/-- A pairwise partition of width m controls two independently selected
heights. The estimate is uniform in the grid depth and the column sizes. -/
theorem Descends.distance (hx : Descends J σ X u) (hy : Descends J σ Y v)
    (hp : ParityPartition X Y b m P) (hm : 0 < M)
    (mx : Margins J σ M X) (my : Margins J σ M Y)
    {c : Height J} (tx : ∀ x ∈ X, cell J σ N x = c) (ty : ∀ y ∈ Y, cell J σ N y = c)
    (a) : |u a - v a| ≤ (((4*M+1)*m : ℕ) : ℤ) := by
  rw [show (4*M+1)*m = 4*(m*M)+m by ring]
  by_cases h : m*M ≤ 2^N
  · obtain ⟨j,hj,hs,hs'⟩ := protected_mesh h
    obtain ⟨he,ho⟩ := hx.common_trace hy hp hm mx my
      (fun x h => (tx x h).trans (tx u hx.mem).symm)
      (fun y h => (ty y h).trans (ty v hy.mem).symm) hj hs
    obtain ⟨R,hr⟩ := Finset.card_pos.mp ho.pos
    obtain ⟨hr',x,hx',ex⟩ := mem_traceBoxes.mp hr
    obtain ⟨_,y,hy',ey⟩ := mem_traceBoxes.mp (he ▸ hr)
    have hd := hp.toGapPartition.diameter (Finset.mem_filter.mp hr').1
      (HeightBox.mem_part.mp hx').2 (HeightBox.mem_part.mp hy').2 a
    have du := abs_le.mp (cell_coord ex a)
    have dv := abs_le.mp (cell_coord ey a)
    rw [abs_le] at hd ⊢
    omega
  · have := cell_coord ((tx u hx.mem).trans (ty v hy.mem).symm) a
    omega

end FIFN.Young
