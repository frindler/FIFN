module

public import FIFN.Proofs.Young.Homotopy
public import FIFN.Proofs.Cubical.TileLookup
public import FIFN.Proofs.Cubical.NestedSubdivision
public import FIFN.Proofs.Cubical.Young

/-! # One dyadic step with binary coefficients

Pull back the circle norm along the existing embedding of the two-element
group. Locally this makes the l¹ norm half the occupied face count, so the
usual sweep, partial push and subdivision estimates apply unchanged.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p k : ℕ}

theorem card_add_le (A B : Chain d p (ZMod 2)) :
    ((A+B).support.card : ℝ) ≤ (A.support.card : ℝ) + B.support.card := by
  have h : (A+B).support.card ≤ A.support.card + B.support.card :=
    (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)
  exact_mod_cast h

/-- Count nonzero coefficients using the weighted subdivision identity. -/
theorem card_subdivide_two_eq {G : Type*} [AddCommGroup G] (T : Chain d p G) :
    ((subdivide 2 T).support.card : ℝ) = (2:ℝ)^p * T.support.card := by
  let w : G → ℝ := fun a => if a = 0 then 0 else 1
  have hw (S : Chain d p G) : weightedMass w 1 S = S.support.card := by
    rw [weightedMass, one_pow, one_mul, Finsupp.sum]
    calc
      _ = ∑ _ ∈ S.support, (1:ℝ) :=
        Finset.sum_congr rfl fun Q hQ => ite_eq_right (Finsupp.mem_support_iff.mp hQ)
      _ = _ := by simp
  simpa only [hw] using weighted_subdivide w (by simp [w]) T

theorem card_subdivide_dyadic {G : Type*} [AddCommGroup G] (n : ℕ) (T : Chain d p G) :
    ((subdivide (2^n) T).support.card : ℝ) = ((2:ℝ)^n)^p * T.support.card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (2:ℕ), ← subdivide_comp, card_subdivide_two_eq, ih,
      pow_succ' (2:ℝ) n, mul_pow, mul_assoc]

local instance : NormedAddCommGroup (ZMod 2) :=
  NormedAddCommGroup.induced _ Circle bitToCircle bitToCircle_injective

private theorem l1_bits (R : Chain d p (ZMod 2)) :
    l1 R = (R.support.card : ℝ) / 2 := by
  rw [l1, Finsupp.sum]
  calc
    _ = ∑ _Q ∈ R.support, (1/2 : ℝ) := by
      refine Finset.sum_congr rfl fun Q hQ => ?_
      change ‖bitToCircle (R Q)‖ = _
      simp [bitToCircle, Finsupp.mem_support_iff.mp hQ, norm_half]
    _ = _ := by simp; ring

theorem card_subdivide (m : ℕ) (R : Chain d p (ZMod 2)) :
    ((subdivide m R).support.card : ℝ) ≤ (m : ℝ)^p * R.support.card := by
  have h := mass_subdivide_le m R
  simp only [mass_eq, one_pow, one_mul, l1_bits] at h
  linarith

theorem card_subdivide_two (R : Chain d p (ZMod 2)) :
    ((subdivide 2 R).support.card : ℝ) ≤ (2 : ℝ)^p * R.support.card := by
  exact (card_subdivide_two_eq R).le

/-- The same additive operator works for all chains, even before closure. -/
theorem card_dyadicHomotopy (δ : Shift d) (B : Chain d k (ZMod 2)) :
    ((dyadicHomotopy δ B).support.card : ℝ) ≤ ((2:ℝ)^d - 1) * B.support.card := by
  have h := l1_dyadicHomotopy δ B
  rw [l1_bits, l1_bits] at h
  linarith

/-- The sign is chosen so that adding the prism to a subdivided coarse
replacement restores the original boundary. This includes vertex cycles. -/
theorem prism_two (δ : Shift d) (B : Chain d k (ZMod 2)) (hb : isCycle B) :
    ∃ P : Chain d (k+1) (ZMod 2),
      boundary P = B - subdivide 2 (coarsen δ B) ∧
      (P.support.card : ℝ) ≤ (2 : ℝ)^d * B.support.card := by
  refine ⟨dyadicHomotopy δ B, dyadicHomotopy_cycle δ hb, (card_dyadicHomotopy δ B).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)

end FIFN.Young
