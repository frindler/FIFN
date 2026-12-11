module

public import FIFN.Proofs.Young.HeightParity

/-! # One translated dyadic grid from a history of shifts

The first j shifts determine the cells of side 2^j. Appending one shift
merges neighbouring cells in pairs along each axis. The offsets agree
modulo the finer mesh, so all partitions use a single translation.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p N : ℕ}

/-- Use the first j shifts, extending the history by zeros if needed. -/
def history (σ : Fin N → Shift d) (j : ℕ) : Fin j → Shift d :=
  fun i => if h : i.val < N then σ ⟨i.val,h⟩ else fun _ => false

def gridIndex (σ : Fin N → Shift d) (j : ℕ) (a : Fin d) (z : ℤ) : ℤ :=
  idx (history σ j) a z

/-- Label of the height cell of side 2^j containing z. -/
def cell (J : Fin p ↪o Fin d) (σ : Fin N → Shift d) (j : ℕ) (z : Height J) : Height J :=
  fun a => gridIndex σ j a (z a)

/-- The entire lattice ball of radius r stays in the same cell. -/
def Fits (J : Fin p ↪o Fin d) (σ : Fin N → Shift d) (j : ℕ) (x : Height J) (r : ℕ) : Prop :=
  ∀ y : Height J, rectEntry x x y ≤ r → cell J σ j y = cell J σ j x

theorem history_self (σ : Fin N → Shift d) : history σ N = σ := by
  funext i
  simp [history,i.isLt]

theorem cell_zero (J : Fin p ↪o Fin d) (σ : Fin N → Shift d) (z : Height J) :
    cell J σ 0 z = z := rfl

theorem cell_parent (J : Fin p ↪o Fin d) (σ : Fin N → Shift d) (j : ℕ) (z : Height J)
    (a : {a // a ∉ axes J}) :
    cell J σ (j+1) z a = coarseIndex (cell J σ j z a) (history σ (j+1) (Fin.last j) a) := rfl

variable {J : Fin p ↪o Fin d} {σ : Fin N → Shift d} {i j : ℕ} {x y : Height J}

theorem cell_nested (hle : i ≤ j) (he : cell J σ i x = cell J σ i y) :
    cell J σ j x = cell J σ j y := by
  induction hle with
  | refl => exact he
  | step _ ih =>
    funext a
    rw [cell_parent, cell_parent, ih]

theorem cell_interval (J : Fin p ↪o Fin d) (σ : Fin N → Shift d) (j : ℕ) (z : Height J)
    (a : {a // a ∉ axes J}) (q : ℤ) :
    cell J σ j z a = q ↔
      2^j * q - idxOffset (history σ j) a ≤ z a ∧
      z a < 2^j * q - idxOffset (history σ j) a + 2^j :=
  idx_eq_iff _ _ _ _

theorem cell_close (he : cell J σ j x = cell J σ j y) : rectEntry x x y < 2^j := by
  have hp : 0 < (2:ℕ)^j := by positivity
  suffices rectEntry x x y ≤ 2^j - 1 by omega
  apply (rectEntry_le_iff ..).mpr
  intro a
  have hx := (cell_interval J σ j x a _).mp (congrFun he a)
  have hy := (cell_interval J σ j y a _).mp rfl
  have hn : (2:ℤ)^j = ((2^j : ℕ) : ℤ) := by norm_cast
  omega

/-- Later shifts change an offset only by multiples of the earlier mesh. -/
theorem offset_dvd (σ : Fin N → Shift d) (a : Fin d) (hle : i ≤ j) :
    (2:ℤ)^i ∣ idxOffset (history σ j) a - idxOffset (history σ i) a := by
  induction hle with
  | refl => simp
  | @step j hj ih =>
    change (2:ℤ)^i ∣ idxOffset (history σ j) a +
      2^j * (if history σ (j+1) (Fin.last j) a then 1 else 0) - idxOffset (history σ i) a
    rw [add_sub_right_comm]
    exact dvd_add ih (dvd_mul_of_dvd_left (pow_dvd_pow 2 hj) _)

/-- At every level up to N the same translation by the full offset
gives the grid, up to an integer relabelling of the cells. -/
theorem translated_grid (σ : Fin N → Shift d) (a : Fin d) (hj : j ≤ N) :
    ∃ k : ℤ, ∀ z q : ℤ, gridIndex σ j a z = q ↔
      2^j * (q+k) - idxOffset σ a ≤ z ∧ z < 2^j * (q+k) - idxOffset σ a + 2^j := by
  obtain ⟨k,hk⟩ := offset_dvd σ a hj
  rw [history_self] at hk
  refine ⟨k,fun z q => ?_⟩
  rw [gridIndex, idx_eq_iff, mul_add]
  omega

/-- Descending from the top, j is the first level where the labels differ. -/
def FirstSplit (J : Fin p ↪o Fin d) (σ : Fin N → Shift d) (j : ℕ) (x y : Height J) : Prop :=
  cell J σ j x ≠ cell J σ j y ∧ cell J σ (j+1) x = cell J σ (j+1) y

theorem FirstSplit.symm (h : FirstSplit J σ j x y) : FirstSplit J σ j y x :=
  ⟨Ne.symm h.1,h.2.symm⟩

/-- A ball contained at one level remains contained at every coarser level. -/
theorem Fits.mono {r s : ℕ} (h : Fits J σ i x r) (hle : i ≤ j) (hs : s ≤ r) :
    Fits J σ j x s :=
  fun _ hy => cell_nested hle (h _ (hy.trans hs))

variable {M : ℕ}

/-- Distinct heights in one top cell split at exactly one level on descent. -/
theorem exists_unique_firstSplit (hne : x ≠ y) (ht : cell J σ N x = cell J σ N y) :
    ∃! j, j < N ∧ FirstSplit J σ j x y := by
  have h : ∃ i, cell J σ i x = cell J σ i y := ⟨N,ht⟩
  have he := Nat.find_spec h
  have hn := Nat.find_min' h ht
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find h ≠ 0 by intro e; rw [e, cell_zero, cell_zero] at he; exact hne he)
  rw [hj] at he
  have hd := Nat.find_min h (show j < Nat.find h by omega)
  refine ⟨j, ⟨by omega, hd, he⟩, ?_⟩
  rintro i ⟨_,hi,hi'⟩
  have := Nat.find_min' h hi'
  by_contra hne'
  exact hi (cell_nested (by omega : j+1 ≤ i) he)

/-- Put the walls halfway between consecutive integer vertices. Then even
the unit cells have positive clearance. The margin as a fraction of the
side length is 1/(2M). -/
def WallMargin (J : Fin p ↪o Fin d) (σ : Fin N → Shift d) (j : ℕ) (x : Height J)
    (M : ℕ) : Prop :=
  ∀ a : {a // a ∉ axes J},
    let lo := (2:ℤ)^j * cell J σ j x a - idxOffset (history σ j) a
    let margin := (2:ℝ)^j / (2*M)
    margin ≤ (x a : ℝ) - (lo - 1/2 : ℝ) ∧
    margin ≤ (lo + (2:ℝ)^j - 1/2) - x a

theorem Fits.wall_margin (h : Fits J σ j x (2^j / M)) (hm : 0 < M) :
    WallMargin J σ j x M := by
  let r : ℕ := 2^j / M
  change Fits J σ j x r at h
  have hr : 0 ≤ (r:ℤ) := Nat.cast_nonneg _
  have hl := h (fun a => x a - r) ((rectEntry_le_iff ..).mpr fun _ => by omega)
  have hu := h (fun a => x a + r) ((rectEntry_le_iff ..).mpr fun _ => by omega)
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hm
  have hd : (2:ℝ)^j / (2*M) ≤ (r:ℝ) + 1/2 := by
    have he : (2:ℝ)^j < M * ((r:ℝ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ (2^j) hm
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [he, mul_nonneg hm'.le (Nat.cast_nonneg (α := ℝ) r)]
  intro a
  let lo := (2:ℤ)^j * cell J σ j x a - idxOffset (history σ j) a
  have h₁ : (lo:ℝ) ≤ (x a : ℝ) - r := by
    exact_mod_cast ((cell_interval J σ j _ a _).mp (congrFun hl a)).1
  have h₂ : (x a : ℝ) + r + 1 ≤ lo + (2:ℝ)^j := by
    have := ((cell_interval J σ j _ a _).mp (congrFun hu a)).2
    exact_mod_cast (show x a + (r:ℤ) + 1 ≤ lo + 2^j by unfold lo; omega)
  exact ⟨by linarith only [h₁,hd], by linarith only [h₂,hd]⟩

end FIFN.Young
