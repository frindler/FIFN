module

public import FIFN.Proofs.Young.Rectangles
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! # Matching rectangle parities for two good columns

At short distances use the isolated rectangle test. At larger distances
the common transverse block fits within the gap, so only one rectangle
can meet the two columns. The resulting partition works at every scale. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {ι : Type} {X Y : Finset (ι → ℤ)} {P Q : Finset (HeightBox ι)} {b m : ℕ}

theorem GapPartition.disjoint_parts (hp : GapPartition X b m P) (Y : Finset (ι → ℤ)) :
    (P : Set (HeightBox ι)).PairwiseDisjoint (fun R => R.part Y) := by
  intro R hr T ht hne
  exact Finset.disjoint_left.mpr fun _ hz hz' =>
    hne (hp.unique hr ht (HeightBox.mem_part.mp hz).2 (HeightBox.mem_part.mp hz').2)

section
variable [DecidableEq (ι → ℤ)]

theorem GapPartition.union_parts (hp : GapPartition X b m P) (hy : Y ⊆ X) :
    P.biUnion (fun R => R.part Y) = Y := by
  ext z
  simp only [Finset.mem_biUnion, HeightBox.mem_part]
  refine ⟨fun ⟨_,_,hz,_⟩ => hz, fun hz => ?_⟩
  obtain ⟨R,hr,hz'⟩ := hp.cover z (hy hz)
  exact ⟨R,hr,hz,hz'⟩

def oddBoxes (P : Finset (HeightBox ι)) (Y : Finset (ι → ℤ)) :=
  P.filter fun R => Odd (R.part Y).card

/-- In any subfamily, the even parts can be ignored when counting parity. -/
theorem GapPartition.odd_subfamily_iff (hp : GapPartition X b m P) (hq : Q ⊆ P)
    (Y : Finset (ι → ℤ)) :
    Odd (oddBoxes Q Y).card ↔ Odd (Q.biUnion fun R => R.part Y).card := by
  rw [Finset.card_biUnion ((hp.disjoint_parts Y).subset hq)]
  exact (Finset.odd_sum_iff_odd_card_odd _).symm

theorem GapPartition.odd_boxes_iff (hp : GapPartition X b m P) (hy : Y ⊆ X) :
    Odd (oddBoxes P Y).card ↔ Odd Y.card := by
  rw [hp.odd_subfamily_iff (Finset.Subset.refl P), hp.union_parts hy]

/-- The same rectangles partition both columns, with empty parts allowed
in either column. Their occupied union meets every rectangle. -/
structure ParityPartition (X Y : Finset (ι → ℤ)) (b m : ℕ) (P : Finset (HeightBox ι)) : Prop
    extends GapPartition (X ∪ Y) b m P where
  same : ∀ R ∈ P, Odd (R.part X).card ↔ Odd (R.part Y).card

theorem ParityPartition.oddBoxes_eq (hp : ParityPartition X Y b m P) :
    oddBoxes P X = oddBoxes P Y :=
  Finset.filter_congr hp.same

/-- In particular, an odd column gives an odd number of common odd boxes. -/
theorem ParityPartition.odd_count (hp : ParityPartition X Y b m P) (hx : Odd X.card) :
    Odd (oddBoxes P X).card :=
  (hp.toGapPartition.odd_boxes_iff Finset.subset_union_left).mpr hx

/-- There is a rectangle meeting both columns oddly. Its diameter bound
then applies to every choice of a height from each of its two parts. -/
theorem ParityPartition.common_odd (hp : ParityPartition X Y b m P) (hx : Odd X.card) :
    ∃ R ∈ P, Odd (R.part X).card ∧ Odd (R.part Y).card := by
  have hn : 0 < (oddBoxes P X).card := by
    obtain ⟨n,hn⟩ := hp.odd_count hx
    omega
  obtain ⟨R,hr⟩ := Finset.card_pos.mp hn
  obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hr
  exact ⟨R,hr,ho,(hp.same R hr).mp ho⟩

/-- Equal parity persists when regrouping any subfamily of the rectangles. -/
theorem ParityPartition.same_union (hp : ParityPartition X Y b m P) (hq : Q ⊆ P) :
    Odd (Q.biUnion fun R => R.part X).card ↔ Odd (Q.biUnion fun R => R.part Y).card := by
  have he : oddBoxes Q X = oddBoxes Q Y :=
    Finset.filter_congr fun R hr => hp.same R (hq hr)
  rw [← hp.toGapPartition.odd_subfamily_iff hq, ← hp.toGapPartition.odd_subfamily_iff hq, he]

end

theorem GapPartition.sum_parts (hp : GapPartition X b m P) (hy : Y ⊆ X) :
    ∑ R ∈ P, (R.part Y).card = Y.card := by
  rw [← Finset.card_biUnion (hp.disjoint_parts Y), hp.union_parts hy]

theorem GapPartition.card_le (hp : GapPartition X b m P) : P.card ≤ X.card := by
  simpa only [hp.union_parts (Finset.Subset.refl X)] using
    Finset.card_le_card_biUnion (hp.disjoint_parts X) hp.hits

/-- If all occupied heights are within the gap, every occupied rectangle
contains them all. This covers the case where the score test is too short. -/
private theorem GapPartition.part_eq_of_close (hp : GapPartition X b m P)
    (close : ∀ z ∈ X, ∀ z' ∈ X, ∀ a, |z a - z' a| ≤ (b:ℤ))
    {R : HeightBox ι} (hr : R ∈ P) (hy : Y ⊆ X) : R.part Y = Y := by
  obtain ⟨u,hu⟩ := hp.hits R hr
  obtain ⟨hu,hru⟩ := HeightBox.mem_part.mp hu
  apply Finset.filter_true_of_mem
  intro z hz
  obtain ⟨T,ht,htz⟩ := hp.cover z (hy hz)
  by_cases he : R = T
  · exact he.symm ▸ htz
  obtain ⟨a,ha⟩ := hp.separated R hr T ht he
  have := abs_le.mp (close u hu z (hy hz) a)
  have := hru a
  have := htz a
  omega

variable {d k h K D : ℕ} {J : Fin (k+1) ↪o Fin d}
  {V : Chain d (k+1) (ZMod 2)} {S : Finset (Fin (k+1) → ℤ)}
  {x y : Fin (k+1) → ℤ}

theorem rectParity_zero_iff (J : Fin (k+1) ↪o Fin d) (x : Fin (k+1) → ℤ)
    (V : Chain d (k+1) (ZMod 2)) (R : HeightBox {a // a ∉ axes J}) :
    rectParity J x V R.lo R.hi 0 = true ↔ Odd (R.part (heights J V x)).card := by
  rw [rectParity_iff]
  apply iff_of_eq
  apply congrArg Odd
  apply congrArg Finset.card
  ext z
  simp [HeightBox.mem_part, HeightBox.Contains]

/-- Build the rectangles once. Below the mesh the score bound gives
equal parity in each. Otherwise it suffices that all heights are close. -/
private theorem GoodSites.partition_of_close (hs : GoodSites J V h K D S)
    (hx : x ∈ S) (hy : y ∈ S) (close : h ≤ D * gridDist x y →
      ∀ z ∈ heights J V x ∪ heights J V y, ∀ z' ∈ heights J V x ∪ heights J V y,
        ∀ a, |z a - z' a| ≤ ((D * gridDist x y : ℕ) : ℤ)) :
    ∃ P, ParityPartition (heights J V x) (heights J V y)
      (D * gridDist x y) ((2*K - 1) * (D * gridDist x y)) P := by
  have hc : (heights J V x ∪ heights J V y).card ≤ 2*K := by
    rw [two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hs.few x hx) (hs.few y hy))
  obtain ⟨P,hp⟩ := exists_gap_partition _ (D * gridDist x y) _
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hc 1))
  refine ⟨P,hp,fun R hr => ?_⟩
  rcases lt_or_ge (D * gridDist x y) h with hb | hb
  · rw [← rectParity_zero_iff, ← rectParity_zero_iff,
      hs.isolated hx hy R.lo R.hi hb (fun _ hz => hp.isolated hr hz)]
  · rw [hp.part_eq_of_close (close hb) hr Finset.subset_union_left,
      hp.part_eq_of_close (close hb) hr Finset.subset_union_right]
    exact iff_of_true (mem_oddSites_iff_heights.mp (hs.odd hx))
      (mem_oddSites_iff_heights.mp (hs.odd hy))

/-- Two good columns below the mesh admit a common partition without
any restriction on where their heights lie. -/
theorem GoodSites.rectangle_partition (hs : GoodSites J V h K D S)
    (hx : x ∈ S) (hy : y ∈ S) (hb : D * gridDist x y < h) :
    ∃ P, ParityPartition (heights J V x) (heights J V y)
      (D * gridDist x y) ((2*K - 1) * (D * gridDist x y)) P :=
  hs.partition_of_close hx hy (fun he => (not_le_of_gt hb he).elim)

/-- For the extracted block the partition works for every pair of good
sites. Its gap is strictly greater than b and its width is at most
(2K−1)b, where b is the integer score bound for this pair. -/
theorem GoodSites.block_partition {n : ℕ} {σ : Fin n → Shift d} {w : Fin d → ℤ}
    {T : Chain d (k+1) (ZMod 2)}
    (hs : GoodSites J (blockChain σ (axes J) w T) (2^n) K D S)
    (hx : x ∈ S) (hy : y ∈ S) :
    let V := blockChain σ (axes J) w T
    ∃ P, ParityPartition (heights J V x) (heights J V y)
      (D * gridDist x y) ((2*K - 1) * (D * gridDist x y)) P := by
  apply hs.partition_of_close hx hy
  intro hb z hz z' hz' a
  have bounds (u) (hu : u ∈ heights J (blockChain σ (axes J) w T) x ∪
      heights J (blockChain σ (axes J) w T) y) :
      2^n * w a - idxOffset σ a ≤ u a ∧ u a < 2^n * w a - idxOffset σ a + 2^n := by
    rcases Finset.mem_union.mp hu with h | h <;> exact height_in_block h a
  have := bounds z hz
  have := bounds z' hz'
  have hi : (2:ℤ)^n ≤ ((D * gridDist x y : ℕ) : ℤ) := by exact_mod_cast hb
  rw [abs_le]
  omega

end FIFN.Young
