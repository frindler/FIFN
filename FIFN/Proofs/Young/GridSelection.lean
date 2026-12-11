module

public import FIFN.Proofs.Young.Margins

/-! # A single translated grid for many good columns

Choose the extra depth using only the ambient dimension and the height
count. Charge a failed top cell more than the loss of every site. The
mean charge leaves at least half the sites and forces a common top cell.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

/-- One global condition and a family of local conditions. The extra
unit in the global penalty also handles an empty family. -/
private theorem choose_common {α β : Type} [Fintype α] [Nonempty α]
    (S : Finset β) (top : α → Prop) (good : α → β → Prop)
    (ht : average (fun a => if ¬ top a then (1:ℝ) else 0) ≤ 1/4)
    (hg : ∀ x ∈ S, average (fun a => if ¬ good a x then (1:ℝ) else 0) ≤ 1/4) :
    ∃ a, top a ∧ ∃ U ⊆ S, S.card ≤ 2 * U.card ∧ ∀ x ∈ U, good a x := by
  let loss (a : α) := ((S.card:ℝ)+1) * (if ¬ top a then (1:ℝ) else 0) +
    ∑ x ∈ S, if ¬ good a x then (1:ℝ) else 0
  obtain ⟨a,_,ha⟩ := Finset.univ.exists_min_image loss Finset.univ_nonempty
  have hm := average_mono (fun t => ha t (Finset.mem_univ t))
  rw [average_const] at hm
  have bound : loss a ≤ ((S.card:ℝ)+1) * (1/4) + S.card * (1/4) := by
    apply hm.trans
    unfold loss
    rw [average_add, average_mul, mean_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left ht (by positivity))
      ((Finset.sum_le_sum hg).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  rw [show loss a = ((S.card:ℝ)+1) * (if ¬ top a then (1:ℝ) else 0) +
      (S.filter fun x => ¬ good a x).card by unfold loss; rw [Finset.sum_boole]] at bound
  have ht' : top a := by
    by_contra hn
    rw [ite_eq_left hn] at bound
    linarith [Nat.cast_nonneg (α := ℝ) (S.filter fun x => ¬ good a x).card]
  refine ⟨a,ht',S.filter (good a),Finset.filter_subset _ _,?_,fun _ hx => (Finset.mem_filter.mp hx).2⟩
  rw [ite_eq_right (not_not.mpr ht')] at bound
  have hb : 2 * (S.filter fun x => ¬ good a x).card < S.card + 1 := by
    apply (Nat.cast_lt (α := ℝ)).mp
    push_cast
    linarith
  have := S.card_filter_add_card_filter_not (good a)
  omega

/-- The grid has this many levels above the original transverse mesh. -/
def extraLevels (d K : ℕ) : ℕ := Nat.clog 2 (32 * (d*K^2 + d + 1))

/-- At a split of side s we protect lattice balls of radius floor(s/M). -/
def marginDenom (d K : ℕ) : ℕ := (2^(extraLevels d K))^2

theorem marginDenom_pos (d K : ℕ) : 0 < marginDenom d K := by
  unfold marginDenom
  positivity

private theorem extraLevels_bound (d K : ℕ) :
    32 * ((d:ℝ)*K^2 + d + 1) ≤ (2:ℝ)^(extraLevels d K) := by
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (32 * (d*K^2 + d + 1))

variable {d p n k K D : ℕ}

/-- With probability greater than nine tenths a single top cell contains
even the radius-2^n ball around the chosen corner. -/
theorem top_failure (J : Fin p ↪o Fin d) (n K : ℕ) (o : Height J) :
    average (fun σ : Fin (n + extraLevels d K) → Shift d =>
      if ¬ Fits J σ (n + extraLevels d K) o (2^n) then (1:ℝ) else 0) < 1/10 := by
  apply lt_of_le_of_lt (average_not_fits J le_rfl o _)
  rw [pow_add, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  linarith [extraLevels_bound d K, show 0 ≤ (d:ℝ)*K^2 by positivity]

/-- Any finite family of columns of size at most K and diameter at most
2^n admits one history, with a prescribed top ball and margins on half
the columns. The top ball can be chosen independently of the family. -/
theorem exists_margin_grid {β : Type} (J : Fin p ↪o Fin d) (o : Height J)
    (S : Finset β) (X : β → Finset (Height J))
    (few : ∀ x ∈ S, (X x).card ≤ K)
    (diam : ∀ x ∈ S, ∀ z ∈ X x, ∀ z' ∈ X x, rectEntry z z z' ≤ 2^n) :
    ∃ σ : Fin (n + extraLevels d K) → Shift d,
      Fits J σ (n + extraLevels d K) o (2^n) ∧
      ∃ U ⊆ S, S.card ≤ 2 * U.card ∧ ∀ x ∈ U, Margins J σ (marginDenom d K) (X x) := by
  refine choose_common S _ _ ((top_failure J n K o).le.trans (by norm_num)) ?_
  intro x hx
  apply (average_margin_failure J (extraLevels d K) (X x) (diam x hx)).trans
  have hc : ((X x).card:ℝ) ≤ K := Nat.cast_le.mpr (few x hx)
  calc
    _ ≤ (K:ℝ)^2 * (6 * d / (2:ℝ)^(extraLevels d K)) := by gcongr
    _ ≤ 1/4 := by
      field_simp
      linarith [extraLevels_bound d K, show 0 ≤ (d:ℝ)*K^2 by positivity]

variable {J : Fin (k+1) ↪o Fin d} {τ : Fin n → Shift d} {w : Fin d → ℤ}
  {T : Chain d (k+1) (ZMod 2)} {S : Finset (Fin (k+1) → ℤ)}

/-- Lower corner of the original transverse block. -/
def blockOrigin (J : Fin (k+1) ↪o Fin d) (τ : Fin n → Shift d) (w : Fin d → ℤ) : Height J :=
  fun a => 2^n * w a - idxOffset τ a

/-- The original block is itself a cell, in the earlier history τ. -/
theorem height_cell {x : Fin (k+1) → ℤ} {z : Height J}
    (hz : z ∈ heights J (blockChain τ (axes J) w T) x) :
    cell J τ n z = fun a : {a // a ∉ axes J} => w a := by
  funext a
  rw [cell_interval, history_self]
  exact height_in_block hz a

/-- The new top cell contains the entire original block, including
unoccupied heights. -/
theorem top_contains_block {N : ℕ} {σ : Fin N → Shift d}
    (ht : Fits J σ N (blockOrigin J τ w) (2^n)) {z : Height J}
    (hz : cell J τ n z = fun a : {a // a ∉ axes J} => w a) :
    cell J σ N z = cell J σ N (blockOrigin J τ w) := by
  have ho : cell J τ n (blockOrigin J τ w) = fun a : {a // a ∉ axes J} => w a := by
    funext a
    rw [cell_interval, history_self]
    exact ⟨le_rfl,lt_add_of_pos_right _ (by positivity)⟩
  exact ht z (cell_close (ho.trans hz.symm)).le

theorem block_top_cell {N : ℕ} {σ : Fin N → Shift d}
    (ht : Fits J σ N (blockOrigin J τ w) (2^n)) {x : Fin (k+1) → ℤ} {z : Height J}
    (hz : z ∈ heights J (blockChain τ (axes J) w T) x) :
    cell J σ N z = cell J σ N (blockOrigin J τ w) :=
  top_contains_block ht (height_cell hz)

/-- Apply the grid selection to the very same good sites used for the
rectangle parity tests. The new shifts σ are common to all retained sites. -/
theorem GoodSites.margin_grid
    (hs : GoodSites J (blockChain τ (axes J) w T) (2^n) K D S) :
    ∃ σ : Fin (n + extraLevels d K) → Shift d,
      Fits J σ (n + extraLevels d K) (blockOrigin J τ w) (2^n) ∧
      ∃ U ⊆ S, S.card ≤ 2 * U.card ∧
        ∀ x ∈ U, Margins J σ (marginDenom d K) (heights J (blockChain τ (axes J) w T) x) := by
  refine exists_margin_grid _ _ _ _ hs.few ?_
  intro x _ z hz z' hz'
  exact (cell_close ((height_cell hz).trans (height_cell hz').symm)).le

/-- Convert a rectangle width directly into the distance bound used by
`Margins.stable` and `Margins.same_cell`. -/
theorem GapPartition.entry_le {ι : Type} [Fintype ι] {X : Finset (ι → ℤ)}
    {P : Finset (HeightBox ι)} {b m : ℕ} (hp : GapPartition X b m P)
    {R : HeightBox ι} (hr : R ∈ P) {u v : ι → ℤ} (hu : R.Contains u) (hv : R.Contains v) :
    rectEntry u u v ≤ m := by
  apply (rectEntry_le_iff ..).mpr
  intro a
  have := abs_le.mp (hp.diameter hr hu hv a)
  omega

end FIFN.Young
