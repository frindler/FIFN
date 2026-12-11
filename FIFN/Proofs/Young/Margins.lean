module

public import FIFN.Proofs.Young.Grid

/-! # Margins at the first split

Only two fixed levels need testing for each ordered pair. A coarse cell
keeps the pair together and a fine cell protects a neighbourhood of the
first point. Nesting transfers that protection to the actual split.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p j N : ℕ}

/-- Finite union bound for the same uniform average as dyadic coarsening. -/
theorem average_exists_le {α β : Type} [Fintype α] (S : Finset β) (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] :
    average (fun a => if ∃ b ∈ S, P a b then (1:ℝ) else 0) ≤
      ∑ b ∈ S, average (fun a => if P a b then (1:ℝ) else 0) := by
  rw [← mean_sum S (fun a b => if P a b then (1:ℝ) else 0)]
  apply average_mono
  intro a
  have hn (b) (_ : b ∈ S) : 0 ≤ if P a b then (1:ℝ) else 0 := by split <;> norm_num
  split
  next h =>
    obtain ⟨b,hb,hp⟩ := h
    simpa [hp] using Finset.single_le_sum hn hb
  next => exact Finset.sum_nonneg hn

/-- The first j shifts of a uniform longer history are uniform. -/
theorem average_history (hj : j ≤ N) (f : (Fin j → Shift d) → ℝ) :
    average (fun σ : Fin N → Shift d => f (history σ j)) = average f := by
  induction hj with
  | refl => simp only [history_self]
  | @step n hn ih =>
    have he (σ : Fin (n+1) → Shift d) :
        history σ j = history (fun i : Fin n => σ i.castSucc) j := by
      funext i
      have h : i.val < n := i.isLt.trans_le hn
      simp only [history, dite_eq_left h, dite_eq_left (Nat.lt_succ_of_lt h)]
      rfl
    simp_rw [he]
    rw [average_snoc (fun τ _ => f (history τ j))]
    simpa only [average_const] using ih

private theorem constant_interval (f : ℤ → ℤ) {l u : ℤ}
    (h : ∀ z ∈ Finset.Ico l u, f (z+1) = f z) {x : ℤ} (hl : l ≤ x) (hu : x ≤ u) :
    f x = f l := by
  induction x, hl using Int.leInduction with
  | base => rfl
  | succ x hx ih =>
    rw [h x (Finset.mem_Ico.mpr ⟨hx, by omega⟩), ih (by omega)]

/-- Probability that the radius-r ball of heights meets a cell wall at
level j. This vanishes for radius zero, including at the unit mesh. -/
theorem average_not_fits (J : Fin p ↪o Fin d) (hj : j ≤ N) (x : Height J) (r : ℕ) :
    average (fun σ : Fin N → Shift d => if ¬ Fits J σ j x r then (1:ℝ) else 0) ≤
      2 * (d:ℝ) * r / (2:ℝ)^j := by
  let I := fun a => Finset.Ico (x a - r) (x a + r)
  let cut := fun (σ : Fin N → Shift d) (a : {a // a ∉ axes J}) (z : ℤ) =>
    gridIndex σ j a (z+1) ≠ gridIndex σ j a z
  let bad := fun σ a => ∃ z ∈ I a, cut σ a z
  have witness (σ) (hn : ¬ Fits J σ j x r) : ∃ a ∈ Finset.univ, bad σ a := by
    by_contra! h
    apply hn
    intro y hy
    funext a
    have hc : ∀ z ∈ I a, gridIndex σ j a (z+1) = gridIndex σ j a z := by
      intro z hz
      exact of_not_not fun e => h a (Finset.mem_univ _) ⟨z,hz,e⟩
    obtain ⟨hl,hu⟩ := (rectEntry_le_iff ..).mp hy a
    exact (constant_interval _ hc hl hu).trans (constant_interval _ hc (by omega) (by omega)).symm
  have axis (a : {a // a ∉ axes J}) :
      average (fun σ => if bad σ a then (1:ℝ) else 0) ≤ 2 * (r:ℝ) / (2:ℝ)^j := by
    refine (average_exists_le (I a) (fun σ z => cut σ a z)).trans ?_
    have hc : (I a).card = 2*r := by unfold I; rw [Int.card_Ico]; omega
    calc
      _ ≤ ∑ _z ∈ I a, 1 / (2:ℝ)^j := by
        apply Finset.sum_le_sum
        intro z _
        unfold cut gridIndex
        rw [average_history (d := d) hj (fun τ => if idx τ a (z+1) ≠ idx τ a z then (1:ℝ) else 0)]
        exact idx_average d j a z
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hc]; push_cast; ring
  have hcard : (Fintype.card {a // a ∉ axes J} : ℝ) ≤ d := by
    exact_mod_cast (Fintype.card_subtype_le (fun a => a ∉ axes J)).trans_eq (Fintype.card_fin d)
  refine le_trans (average_mono ?_) ((average_exists_le Finset.univ bad).trans ?_)
  · intro σ
    by_cases h : ¬ Fits J σ j x r
    · rw [ite_eq_left h, ite_eq_left (witness σ h)]
    · rw [ite_eq_right h]
      split <;> norm_num
  · refine (Finset.sum_le_sum (fun a _ => axis a)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)

variable {n l : ℕ} {J : Fin p ↪o Fin d} {σ : Fin N → Shift d}
  {x y : Height J}

/-- At the first split, every lattice point within side/M of x stays
in its child. We test ordered pairs to protect both endpoints. -/
def SplitSafe (J : Fin p ↪o Fin d) (σ : Fin N → Shift d) (M : ℕ) (x y : Height J) : Prop :=
  ∀ j < N, FirstSplit J σ j x y → Fits J σ j x (2^j / M)

def Margins (J : Fin p ↪o Fin d) (σ : Fin N → Shift d) (M : ℕ) (X : Finset (Height J)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, SplitSafe J σ M x y

/-- If the pair is together at side Lt and x has room t/L at side t,
then x has room s/L² at the split side s. Here t is the largest power
of two at most the distance, with t = 1 for coincident points. -/
theorem splitSafe_of_two_levels {i : ℕ} (hi : i = Nat.log 2 (rectEntry x x y))
    (coarse : Fits J σ (i+l) x (2^(i+1))) (fine : Fits J σ i x (2^i / 2^l)) :
    SplitSafe J σ ((2^l)^2) x y := by
  subst i
  intro j _ hs
  have hlo := Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero j) (cell_close hs.2)
  have hhi : j < Nat.log 2 (rectEntry x x y) + l := by
    by_contra! h
    exact hs.1 (cell_nested h (coarse y (Nat.lt_pow_succ_log_self (by decide) _).le).symm)
  apply fine.mono (by omega)
  rw [sq, ← Nat.div_div_eq_div_mul]
  apply Nat.div_le_div_right
  apply (Nat.div_le_div_right (Nat.pow_le_pow_right (by decide : 0 < 2) hhi.le)).trans
  rw [pow_add, Nat.mul_div_cancel _ (by positivity)]

/-- Uniform in the top depth. The two failure probabilities are at most
4d/L and 2d/L respectively, with L = 2^l. -/
theorem average_split_failure (J : Fin p ↪o Fin d) (l : ℕ) (x y : Height J)
    (hxy : rectEntry x x y ≤ 2^n) :
    average (fun σ : Fin (n+l) → Shift d =>
      if ¬ SplitSafe J σ ((2^l)^2) x y then (1:ℝ) else 0) ≤ 6 * d / (2:ℝ)^l := by
  let i := Nat.log 2 (rectEntry x x y)
  have hi : i ≤ n := (Nat.log_mono_right hxy).trans_eq (Nat.log_pow (by decide) _)
  have hf : ((2^i / 2^l : ℕ) : ℝ) * 2^l ≤ (2:ℝ)^i := by
    exact_mod_cast Nat.div_mul_le_self (2^i) (2^l)
  calc
    _ ≤ average (fun σ : Fin (n+l) → Shift d =>
        (if ¬ Fits J σ (i+l) x (2^(i+1)) then (1:ℝ) else 0) +
        (if ¬ Fits J σ i x (2^i / 2^l) then (1:ℝ) else 0)) := by
      apply average_mono
      intro σ
      have hs := splitSafe_of_two_levels (J := J) (σ := σ) (x := x) (y := y)
        (i := i) (l := l) rfl
      split_ifs <;> first | norm_num; done | tauto
    _ ≤ 2 * (d:ℝ) * ((2^(i+1) : ℕ) : ℝ) / 2^(i+l) +
        2 * (d:ℝ) * ((2^i / 2^l : ℕ) : ℝ) / 2^i := by
      rw [average_add]
      exact add_le_add (average_not_fits J (by omega) _ _) (average_not_fits J (by omega) _ _)
    _ ≤ _ := by
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ, pow_add]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) d)]

/-- All pairs in one column share the same history. The estimate needs
no independence between the pairs or between the two tested levels. -/
theorem average_margin_failure (J : Fin p ↪o Fin d) (l : ℕ) (X : Finset (Height J))
    (hd : ∀ x ∈ X, ∀ y ∈ X, rectEntry x x y ≤ 2^n) :
    average (fun σ : Fin (n+l) → Shift d =>
      if ¬ Margins J σ ((2^l)^2) X then (1:ℝ) else 0) ≤
      (X.card:ℝ)^2 * (6 * d / (2:ℝ)^l) := by
  let bad (σ : Fin (n+l) → Shift d) (e : Height J × Height J) :=
    ¬ SplitSafe J σ ((2^l)^2) e.1 e.2
  calc
    _ ≤ ∑ e ∈ X ×ˢ X, average (fun σ => if bad σ e then (1:ℝ) else 0) := by
      apply le_trans _ (average_exists_le _ bad)
      apply average_mono
      intro σ
      simp only [Margins, bad, Finset.mem_product, Prod.exists, not_forall]
      split
      next h =>
        obtain ⟨x, hx, y, hy, hbad⟩ := h
        rw [ite_eq_left ⟨x,y,⟨hx,hy⟩,hbad⟩]
      next => split <;> norm_num
    _ ≤ ∑ _e ∈ X ×ˢ X, 6 * d / (2:ℝ)^l := by
      apply Finset.sum_le_sum
      intro e he
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp he
      exact average_split_failure J l _ _ (hd _ hx _ hy)
    _ = _ := by simp [sq]

variable {M : ℕ} {X : Finset (Height J)}

/-- At the first split both heights have physical clearance of at least
the side divided by 2M, even for unit cells. -/
theorem Margins.walls (h : Margins J σ M X) (hm : 0 < M) (hx : x ∈ X) (hy : y ∈ X)
    (hj : j < N) (hs : FirstSplit J σ j x y) :
    WallMargin J σ j x M ∧ WallMargin J σ j y M :=
  ⟨(h x hx y hy j hj hs).wall_margin hm, (h y hy x hx j hj hs.symm).wall_margin hm⟩

/-- A nearby height, even one from another column, follows x into its child. -/
theorem Margins.stable (h : Margins J σ M X) (hm : 0 < M) (hx : x ∈ X) (hy : y ∈ X)
    (hj : j < N) (hs : FirstSplit J σ j x y) {z : Height J}
    (hz : rectEntry x x z * M ≤ 2^j) : cell J σ j z = cell J σ j x :=
  h x hx y hy j hj hs z ((Nat.le_div_iff_mul_le hm).mpr hz)

/-- Two close heights of the same column cannot have split by level j. -/
theorem Margins.same_cell (h : Margins J σ M X) (hm : 0 < M) (hx : x ∈ X) (hy : y ∈ X)
    (ht : cell J σ N x = cell J σ N y) (hd : rectEntry x x y * M ≤ 2^j) :
    cell J σ j x = cell J σ j y := by
  by_contra hn
  have hne : x ≠ y := fun e => hn (congrArg _ e)
  obtain ⟨i,⟨hi,hs⟩,_⟩ := exists_unique_firstSplit hne ht
  have hji : j ≤ i := by
    by_contra! hlt
    exact hn (cell_nested hlt hs.2)
  exact hs.1 (h.stable hm hx hy hi hs
    (hd.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hji))).symm

end FIFN.Young
