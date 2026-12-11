module

public import FIFN.Proofs.Young.GridSelection

/-! # Descent through the first odd child

Order the child labels lexicographically, using the same order for all
columns. Count each child in the full column. Nesting shows that this
agrees with counting it inside its parent.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p N : ℕ}

def cellPart (J : Fin p ↪o Fin d) (σ : Fin N → Shift d) (j : ℕ)
    (X : Finset (Height J)) (c : Height J) : Finset (Height J) :=
  X.filter fun z => cell J σ j z = c

/-- Use the lexicographic order only for breaking ties between odd children. -/
def labelLE (J : Fin p ↪o Fin d) (a b : Height J) : Prop := toLex a ≤ toLex b

theorem labelLE_antisymm {J : Fin p ↪o Fin d} {a b : Height J}
    (hab : labelLE J a b) (hba : labelLE J b a) : a = b :=
  toLex.injective (le_antisymm hab hba)

/-- The occupied height reached by taking the first odd child at every step.
By default start at the top of the history. -/
structure Descends (J : Fin p ↪o Fin d) (σ : Fin N → Shift d)
    (X : Finset (Height J)) (u : Height J) (depth : ℕ := N) : Prop where
  mem : u ∈ X
  odd : ∀ j, j ≤ depth → Odd (cellPart J σ j X (cell J σ j u)).card
  first : ∀ j, j < depth → ∀ z ∈ X, cell J σ (j+1) z = cell J σ (j+1) u →
    Odd (cellPart J σ j X (cell J σ j z)).card →
    labelLE J (cell J σ j u) (cell J σ j z)

variable {J : Fin p ↪o Fin d} {σ : Fin N → Shift d} {X : Finset (Height J)}

private theorem odd_child {j : ℕ} {c : Height J}
    (h : Odd (cellPart J σ (j+1) X c).card) :
    ∃ z ∈ cellPart J σ (j+1) X c, Odd (cellPart J σ j X (cell J σ j z)).card := by
  let P := cellPart J σ (j+1) X c
  rw [Finset.card_eq_sum_card_fiberwise (f := cell J σ j)
    (t := P.image (cell J σ j)) (fun _ hx => Finset.mem_image_of_mem _ hx)] at h
  by_contra! hn
  apply Nat.not_even_iff_odd.mpr h
  apply Finset.even_sum
  intro b hb
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
  have he : cellPart J σ j P (cell J σ j z) = cellPart J σ j X (cell J σ j z) := by
    ext w
    simp only [P, cellPart, Finset.mem_filter]
    exact ⟨fun ⟨⟨hw,_⟩,e⟩ => ⟨hw,e⟩, fun ⟨hw,e⟩ =>
      ⟨⟨hw,(cell_nested (Nat.le_succ j) e).trans (Finset.mem_filter.mp hz).2⟩,e⟩⟩
  change Even (cellPart J σ j P (cell J σ j z)).card
  rw [he]
  exact Nat.not_odd_iff_even.mp (hn z hz)

/-- Start at any odd cell and descend to a singleton. -/
private theorem descend_from (n : ℕ) (c : Height J) (h : Odd (cellPart J σ n X c).card) :
    ∃ u, cell J σ n u = c ∧ Descends J σ X u n := by
  induction n generalizing c with
  | zero =>
    obtain ⟨u,hu⟩ := Finset.card_pos.mp h.pos
    obtain ⟨hu,he⟩ := Finset.mem_filter.mp hu
    refine ⟨u,he,hu,?_,by simp⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    rwa [he]
  | succ n ih =>
    let A := (cellPart J σ (n+1) X c).filter fun z =>
      Odd (cellPart J σ n X (cell J σ n z)).card
    obtain ⟨w,hw,ho⟩ := odd_child h
    obtain ⟨v,hv,hmin⟩ := A.exists_min_image (fun z => toLex (cell J σ n z))
      ⟨w,Finset.mem_filter.mpr ⟨hw,ho⟩⟩
    obtain ⟨hp,ho'⟩ := Finset.mem_filter.mp hv
    obtain ⟨u,he,hu⟩ := ih _ ho'
    have ep := (cell_nested (Nat.le_succ n) he).trans (Finset.mem_filter.mp hp).2
    refine ⟨u,ep,hu.mem,?_,?_⟩
    · intro j hj
      rcases hj.eq_or_lt with rfl | hj
      · rwa [ep]
      · exact hu.odd j (by omega)
    · intro j hj z hz ez oz
      rcases (show j ≤ n by omega).eq_or_lt with rfl | hj
      · rw [he]
        exact hmin z (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hz,ez.trans ep⟩,oz⟩)
      · exact hu.first j hj z hz ez oz

theorem exists_descent (J : Fin p ↪o Fin d) (σ : Fin N → Shift d) (X : Finset (Height J))
    (hodd : Odd X.card) {c : Height J} (ht : ∀ z ∈ X, cell J σ N z = c) :
    ∃ u, Descends J σ X u := by
  have he : cellPart J σ N X c = X := Finset.filter_eq_self.mpr ht
  obtain ⟨u,_,hu⟩ := descend_from N c (by rwa [he])
  exact ⟨u,hu⟩

/-- The top cell determines the entire descent, including the final height. -/
theorem Descends.unique {u v : Height J} (hu : Descends J σ X u) (hv : Descends J σ X v)
    (ht : cell J σ N u = cell J σ N v) : u = v := by
  suffices ∀ j, j ≤ N → cell J σ j u = cell J σ j v from this 0 (Nat.zero_le _)
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => exact ht
  | of_succ j hj ih =>
    exact labelLE_antisymm (hu.first j hj v hv.mem ih.symm (hv.odd j hj.le))
      (hv.first j hj u hu.mem ih (hu.odd j hj.le))

/-- A function of the grid and one column alone. On an odd column in one
top cell, existence and uniqueness force its value. Elsewhere it is unspecified. -/
def firstOddHeight (J : Fin p ↪o Fin d) (σ : Fin N → Shift d) (X : Finset (Height J)) :
    Height J :=
  Classical.epsilon (fun u => Descends J σ X u)

theorem firstOddHeight_spec (hodd : Odd X.card) {c : Height J}
    (ht : ∀ z ∈ X, cell J σ N z = c) :
    Descends J σ X (firstOddHeight J σ X) :=
  Classical.epsilon_spec (exists_descent J σ X hodd ht)

end FIFN.Young
