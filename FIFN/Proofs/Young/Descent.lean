module

public import FIFN.Proofs.Cubical.Cubical
public import FIFN.Statements.Young

/-! # Descent for the mod-two lifting estimate

The gain is signed. A useful move may introduce new faces, provided it removes
more faces than it introduces. The cost of its closed integral lift is charged
to this net decrease. -/

@[expose] public section
noncomputable section
namespace FIFN.Young

variable {d p k : ℕ}

def gain (A D : Chain d p (ZMod 2)) : ℝ :=
  (A.support.card : ℝ) - (A + D).support.card

theorem add_self (D : Chain d p (ZMod 2)) : D + D = 0 := by
  ext Q
  exact (show ∀ x : ZMod 2, x + x = 0 by decide) (D Q)

theorem cancel (A D : Chain d p (ZMod 2)) : A + D + D = A := by
  rw [add_assoc, add_self, add_zero]

theorem gain_pos_iff (A D : Chain d p (ZMod 2)) :
    0 < gain A D ↔ (A + D).support.card < A.support.card := by
  rw [gain, sub_pos, Nat.cast_lt]

/-- The local geometric task, with one constant for all residual cycles. -/
def Extraction (d k : ℕ) (C : ℝ) : Prop :=
  ∀ A : Chain d (k+1) (ZMod 2), boundary A = 0 → A ≠ 0 →
    ∃ Z : Chain d (k+1) ℤ, boundary Z = 0 ∧
      let D := mapCoeff (Int.castAddHom (ZMod 2)) Z
      0 < gain A D ∧ mass 1 Z ≤ C * gain A D

/-- Iterate the extraction with no loss in the constant. Closure of each
remainder follows from commutation of boundary with coefficient reduction. -/
theorem lift_of_extraction {C : ℝ} (extract : Extraction d k C)
    (A : Chain d (k+1) (ZMod 2)) (hA : boundary A = 0) :
    ∃ Z : Chain d (k+1) ℤ, boundary Z = 0 ∧
      mapCoeff (Int.castAddHom (ZMod 2)) Z = A ∧ mass 1 Z ≤ C * A.support.card := by
  induction A using (measure (fun B : Chain d (k+1) (ZMod 2) => B.support.card)).wf.induction with
  | h A ih =>
    by_cases ha : A = 0
    · subst A
      exact ⟨0, by simp [boundary], map_zero _, by simp [mass_eq]⟩
    obtain ⟨Z, hz, hdrop, hcost⟩ := extract A hA ha
    let D := mapCoeff (Int.castAddHom (ZMod 2)) Z
    have hd : boundary D = 0 := by simp [D, boundary_mapCoeff, hz]
    obtain ⟨W, hw, hred, hmass⟩ := ih (A + D) ((gain_pos_iff A D).mp hdrop)
      (by rw [boundary_add, hA, hd, zero_add])
    refine ⟨W + Z, by rw [boundary_add, hw, hz, zero_add], ?_, ?_⟩
    · rw [map_add, hred]
      exact cancel A D
    · calc
        mass 1 (W + Z) ≤ mass 1 W + mass 1 Z := by
          simpa only [mass_eq, one_pow, one_mul] using l1_add_le W Z
        _ ≤ C * (A + D).support.card + C * gain A D := add_le_add hmass hcost
        _ = C * A.support.card := by unfold gain; ring

/-- This is exactly the proposition consumed by the existing comparison proof. -/
theorem youngCellularTwo_of_extraction
    (h : ∀ d k : ℕ, k+1 ≤ d → ∃ C : ℝ, 0 < C ∧ Extraction d k C) :
    Challenge.youngCellularTwo := by
  intro d k hdk
  obtain ⟨C, hc, he⟩ := h d k hdk
  exact ⟨C, hc, lift_of_extraction he⟩

end FIFN.Young
