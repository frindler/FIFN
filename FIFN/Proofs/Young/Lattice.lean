module

public import FIFN.Proofs.Young.Variation

/-! # Centred lattice cubes and bounds for their averages -/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {p : ℕ} {x y z : Fin p → ℤ} {s : ℕ}

/-- The finite set of vertices in a closed sup-norm ball. -/
def latticeBox (x : Fin p → ℤ) (s : ℕ) :=
  Fintype.piFinset fun a => Finset.Icc (x a - s) (x a + s)

theorem mem_latticeBox : z ∈ latticeBox x s ↔ ∀ a, x a - z a ≤ s ∧ z a - x a ≤ s := by
  simp only [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc]
  exact forall_congr' fun _ => by omega

theorem card_latticeBox (x : Fin p → ℤ) (s : ℕ) :
    (latticeBox x s).card = (2*s+1)^p := by
  have h (a : Fin p) : (Finset.Icc (x a - s) (x a + s)).card = 2*s+1 := by
    rw [Int.card_Icc]
    omega
  simp [latticeBox, Fintype.card_piFinset, h]

theorem latticeBox_zero (x : Fin p → ℤ) : latticeBox x 0 = {x} := by
  ext z
  rw [mem_latticeBox, Finset.mem_singleton, funext_iff]
  exact forall_congr' fun _ => by omega

theorem latticeBox_expand (x : Fin p → ℤ) (s m : ℕ) (hm : 0 < m) :
    ((latticeBox x (m*s)).card : ℝ) ≤ (m:ℝ)^p * (latticeBox x s).card := by
  rw [card_latticeBox, card_latticeBox]
  have h : 2*(m*s)+1 ≤ m*(2*s+1) := by
    rw [mul_add, mul_one, mul_left_comm m 2]
    omega
  exact_mod_cast (pow_le_pow_left₀ (Nat.zero_le _) h p).trans_eq (mul_pow m _ p)

/-- Sup distance is the entry time for a singleton rectangle. -/
def gridDist (x y : Fin p → ℤ) : ℕ := rectEntry x x y

theorem gridDist_le_iff : gridDist x y ≤ s ↔ y ∈ latticeBox x s := by
  rw [gridDist, rectEntry_le_iff, mem_latticeBox]
  exact forall_congr' fun _ => by omega

theorem gridDist_eq_zero : gridDist x y = 0 ↔ x = y := by
  rw [← Nat.le_zero, gridDist_le_iff, latticeBox_zero, Finset.mem_singleton, eq_comm]

theorem gridDist_comm (x y : Fin p → ℤ) : gridDist x y = gridDist y x := by
  suffices ∀ a b : Fin p → ℤ, gridDist a b ≤ gridDist b a from le_antisymm (this x y) (this y x)
  intro a b
  apply gridDist_le_iff.mpr
  exact mem_latticeBox.mpr fun i =>
    (mem_latticeBox.mp (gridDist_le_iff.mp (le_refl (gridDist b a))) i).symm

theorem gridDist_triangle (x y z : Fin p → ℤ) :
    gridDist x z ≤ gridDist x y + gridDist y z := by
  apply gridDist_le_iff.mpr
  apply mem_latticeBox.mpr
  intro i
  have hxy := mem_latticeBox.mp (gridDist_le_iff.mp (le_refl (gridDist x y))) i
  have hyz := mem_latticeBox.mp (gridDist_le_iff.mp (le_refl (gridDist y z))) i
  omega

/-- A bound for the centred maximal function, expressed without a supremum.
Radius zero includes the value at the centre. -/
def atMost (v : (Fin p → ℤ) → ℝ) (L : ℝ) (x : Fin p → ℤ) : Prop :=
  ∀ s : ℕ, (∑ y ∈ latticeBox x s, v y) ≤ L * (latticeBox x s).card

theorem atMost.point {v : (Fin p → ℤ) → ℝ} {L : ℝ} (h : atMost v L x) : v x ≤ L := by
  simpa [latticeBox_zero] using h 0

/-! ## Finite weak maximal inequality

Choose a largest witnessing box and remove the centres within twice its radius. All remaining
witnesses miss that box, so induction charges their union only once.
-/

private theorem charge_boxes (v : (Fin p → ℤ) → ℝ) (hv : ∀ y, 0 ≤ v y)
    {L : ℝ} (hl : 0 < L) (r : (Fin p → ℤ) → ℕ) (S : Finset (Fin p → ℤ))
    (hr : ∀ x ∈ S, L * (latticeBox x (r x)).card ≤ ∑ y ∈ latticeBox x (r x), v y) :
    L * S.card ≤ (2:ℝ)^p * ∑ y ∈ S.biUnion (fun x => latticeBox x (r x)), v y := by
  let B := fun x => latticeBox x (r x)
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨x,hx,hmax⟩ := S.exists_max_image r hs
    let D := latticeBox x (2 * r x)
    let R := S \ D
    have hsub : R ⊂ S := by
      refine (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr ⟨x,hx,?_⟩
      exact fun h => (Finset.mem_sdiff.mp h).2 (mem_latticeBox.mpr fun a => by omega)
    have hd : Disjoint (R.biUnion B) (B x) := by
      apply Finset.disjoint_left.mpr
      intro z hz hxz
      obtain ⟨y,hy,hyz⟩ := Finset.mem_biUnion.mp hz
      have hle := hmax y (hsub.1 hy)
      apply (Finset.mem_sdiff.mp hy).2
      apply mem_latticeBox.mpr
      intro a
      have := mem_latticeBox.mp hyz a
      have := mem_latticeBox.mp hxz a
      omega
    have hu : R.biUnion B ∪ B x ⊆ S.biUnion B :=
      Finset.union_subset (Finset.biUnion_subset_biUnion_of_subset_left B hsub.1)
        (fun _ hz => Finset.mem_biUnion.mpr ⟨x,hx,hz⟩)
    have hD : L * D.card ≤ (2:ℝ)^p * ∑ y ∈ B x, v y := by
      have ha : (D.card : ℝ) ≤ (2:ℝ)^p * (B x).card := by
        simpa using latticeBox_expand x (r x) 2 (by decide)
      calc
        _ ≤ L * (2^p * (B x).card) := mul_le_mul_of_nonneg_left ha hl.le
        _ = (2:ℝ)^p * (L * (B x).card) := mul_left_comm _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hr x hx) (by positivity)
    have hc : (S.card : ℝ) ≤ R.card + (D.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := S) (t := D))
    apply (mul_le_mul_of_nonneg_left hc hl.le).trans
    rw [mul_add]
    apply (add_le_add (ih R hsub (fun y hy => hr y (hsub.1 hy))) hD).trans
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Finset.sum_union hd]
    exact Finset.sum_le_sum_of_subset_of_nonneg hu (fun y _ _ => hv y)

/-- A bound on total mass controls the number of sites with some
centred box average exceeding L, uniformly over all finite samples. -/
theorem weak_maximal (v : (Fin p → ℤ) → ℝ) (hv : ∀ y, 0 ≤ v y) {M L : ℝ}
    (hm : ∀ S : Finset (Fin p → ℤ), ∑ y ∈ S, v y ≤ M) (hl : 0 < L)
    (S : Finset (Fin p → ℤ)) :
    L * ((S.filter (fun x => ¬ atMost v L x)).card : ℝ) ≤ (2:ℝ)^p * M := by
  let T := S.filter fun x => ¬ atMost v L x
  have bad : ∀ x ∈ T, ∃ s, L * (latticeBox x s).card ≤ ∑ y ∈ latticeBox x s, v y := by
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    unfold atMost at h
    push Not at h
    exact h.imp fun _ he => he.le
  choose! r hr using bad
  exact (charge_boxes v hv hl r T hr).trans (mul_le_mul_of_nonneg_left (hm _) (by positivity))

end FIFN.Young
