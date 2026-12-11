module

public import FIFN.Proofs.Young.CodimensionOne
public import FIFN.Proofs.Young.GroupCost

/-! # Reduction of Young's estimate to lifting one closed graph group

Stopping boxes exist uniformly by lower density. In codimension at least
two it suffices to lift each closed group within its mesh budget. -/

@[expose] public section
noncomputable section
namespace FIFN.Young

/-- The original two-part hypothesis, retained for the general reduction. -/
def HigherCodimensionBounds : Prop :=
  ∀ d k : ℕ, k+2 < d → ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ BoxBounds d k ε K

/-- Discharge the top two dimensions and recover the repository's exact
Young hypothesis from the remaining stopping-box bounds. -/
theorem youngCellularTwo_of_boxBounds (h : HigherCodimensionBounds) :
    Challenge.youngCellularTwo := by
  intro d k hd
  by_cases ht : d = k+1
  · subst d
    refine ⟨1, one_pos, ?_⟩
    intro A ha
    rw [top_cycle_zero A ha]
    exact ⟨0, by simp [boundary], map_zero _, by simp [mass_eq]⟩
  by_cases hc : d = k+2
  · subst d
    refine ⟨1, one_pos, ?_⟩
    intro A ha
    obtain ⟨Z,hz,he,hm⟩ := lift_codimension_one A ha
    exact ⟨Z,hz,he,by rw [hm, one_mul]⟩
  obtain ⟨ε,K,hε,hK,hb⟩ := h d k (by omega)
  exact ⟨K / ε, div_pos hK hε, lift_of_extraction (hb.extraction hε hK)⟩

/-- The scale field now follows from the dimensional threshold alone. -/
theorem BoxBounds.of_lift {d k : ℕ} {ε K : ℝ} (he : ε ≤ stopThreshold d k)
    (hl : LiftBound d k ε K) : BoxBounds d k ε K :=
  ⟨fun _ ha hn => exists_goodScale ha hn he, hl⟩

/-- A sufficient geometric estimate. The proof of the lift can impose further
smallness conditions on ε, provided they depend only on the dimensions. -/
def HigherCodimensionLift : Prop :=
  ∀ d k : ℕ, k+2 < d → ∃ ε K : ℝ, 0 < ε ∧ ε ≤ stopThreshold d k ∧ 0 < K ∧ LiftBound d k ε K

theorem youngCellularTwo_of_lift (h : HigherCodimensionLift) : Challenge.youngCellularTwo := by
  apply youngCellularTwo_of_boxBounds
  intro d k hd
  obtain ⟨ε,K,hε,he,hK,hl⟩ := h d k hd
  exact ⟨ε,K,hε,hK,BoxBounds.of_lift he hl⟩

/-- The integral estimate for a single graph, proved in GroupLift.
The budget counts whole mesh faces before subdivision and cancellation. -/
def GroupLiftBound (d k : ℕ) (K : ℝ) : Prop :=
  ∀ {A D : Chain d (k+1) (ZMod 2)} {b : Fin d → ℤ} {R : ℕ},
    Stop A (patchThreshold d k) b R D → boundary A = 0 →
    ∀ (L : GraphLabels A D b R) (i), i ∈ L.created →
      ∃ Z : Chain d (k+1) ℤ, boundary Z = 0 ∧
        mapCoeff (Int.castAddHom (ZMod 2)) Z = L.closedGroup i ∧
        mass 1 Z ≤ K * L.groupCost i (Nat.log 2 R + 1)

/-- Integral lifts add, and the total budget has already been bounded. -/
theorem GroupLiftBound.lift {d k : ℕ} {K : ℝ} (h : GroupLiftBound d k K) (hk : 0 ≤ K) :
    LiftBound d k (patchThreshold d k) (K * GraphLabels.groupCostConstant d k) := by
  intro A ha _ b R D hs
  obtain ⟨L,_,hsum,cost⟩ := hs.closed_groups ha le_rfl
  choose! Z hz hr hm using h hs ha L
  refine ⟨∑ i ∈ L.created, Z i, ?_, ?_, ?_⟩
  · rw [← boundaryHom_apply, map_sum]
    exact Finset.sum_eq_zero hz
  · rw [map_sum, Finset.sum_congr rfl hr, hsum]
  · calc
      _ ≤ ∑ i ∈ L.created, mass 1 (Z i) := by
        simpa only [mass_eq, one_pow, one_mul] using l1_sum_le L.created Z
      _ ≤ ∑ i ∈ L.created, K * L.groupCost i (Nat.log 2 R + 1) := Finset.sum_le_sum hm
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_assoc]
        exact mul_le_mul_of_nonneg_left cost hk

theorem youngCellularTwo_of_group_lifts
    (h : ∀ d k : ℕ, k+2 < d → ∃ K : ℝ, 0 < K ∧ GroupLiftBound d k K) :
    Challenge.youngCellularTwo := by
  apply youngCellularTwo_of_lift
  intro d k hd
  obtain ⟨K,hk,hl⟩ := h d k hd
  exact ⟨_,_,patchThreshold_pos d k,patchThreshold_le d k,
    mul_pos hk (GraphLabels.groupCostConstant_pos d k),hl.lift hk.le⟩

end FIFN.Young
