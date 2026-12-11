module

public import FIFN.Proofs.Cubical.Selection
public import FIFN.Proofs.Cubical.TwoTorsion

/-! # The accumulated rounding costs in the proof of Proposition 3.1 -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
open Set MeasureTheory
namespace FIFN

private theorem threshold_of_uIoc {s : ℝ} (hs : s ∈ uIoc (1/8 : ℝ) (3/8)) : s ∈ Threshold := by
  rw [uIoc_of_le (by norm_num)] at hs; exact Ioc_subset_Icc_self hs

private theorem mass_integrable {d k : ℕ} (Y : ℝ → Chain d k ℝ) (U : Finset (Cube d k)) (mesh : ℝ)
    (hsup : ∀ s ∈ Threshold, (Y s).support ⊆ U)
    (hf : ∀ Q, IntervalIntegrable (fun s => Y s Q) volume (1/8) (3/8)) :
    IntervalIntegrable (fun s => mass mesh (Y s)) volume (1/8) (3/8) := by
  have h : IntervalIntegrable (fun s => ∑ Q ∈ U, |Y s Q|) volume (1/8) (3/8) := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum U (fun Q _ => (hf Q).abs)
  apply (h.const_mul (mesh^k)).congr
  intro s hs
  dsimp only
  rw [mass_eq,l1,Finsupp.sum_of_support_subset _ (hsup s (threshold_of_uIoc hs)) _ (by simp)]
  rfl

theorem round_boundary_integrable {d k : ℕ} (R : Chain d (k+1) Circle) (mesh : ℝ) :
    IntervalIntegrable (fun s => mass mesh (boundary (rounded s R))) volume (1/8) (3/8) := by
  apply mass_integrable _ (allFaces R)
  · intro s hs F hF
    by_contra h
    have hI : incident R F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro Q hQ
      exact h (Finset.mem_biUnion.mpr ⟨Q,(Finset.mem_filter.mp hQ).1,(Finset.mem_filter.mp hQ).2⟩))
    apply Finsupp.mem_support_iff.mp hF
    rw [round_boundary_at hs,hI,Finset.sum_empty]
  · intro F
    apply (round_sum_integrable (incident R F) (fun Q => cellBoundary Q (R Q) F)).congr
    intro s hs; exact (round_boundary_at (threshold_of_uIoc hs) R F).symm

theorem commutator_integrable {d p : ℕ} (R : Chain d p ℝ) (δ : Shift d) (mesh : ℝ) :
    IntervalIntegrable (fun s => mass mesh (coarsen δ (roundReal s R) - roundReal s (coarsen δ R))) volume (1/8) (3/8) := by
  apply mass_integrable _ (coarseTargets δ R)
  · intro s _
    apply Finsupp.support_sub.trans
    exact Finset.union_subset ((support_coarsen _ _).trans (Finset.image_subset_image (roundReal_support _ _)))
      ((roundReal_support _ _).trans (support_coarsen _ _))
  · intro P
    let I := coarseFiber δ R.support P
    apply ((round_sum_integrable I (fun Q => (R Q : Circle))).sub (roundAt_integrable (∑ Q ∈ I, (R Q : Circle)))).congr
    intro s hs
    exact (commutator_fibre (by linarith [(threshold_of_uIoc hs).1]) δ R P).symm

def stageCost {d k : ℕ} (H : ℝ) (j : ℕ) (δ : Shift d) (Y : Chain d (k+1) ℝ) (s : ℝ) :=
  mass (2^(j+1)) (coarsen δ (roundReal s Y)-roundReal s (coarsen δ Y)) +
  (H*2^j)*mass (2^j) (boundary (roundReal s Y))

theorem stage_integrable {d k : ℕ} (H : ℝ) (j : ℕ) (δ : Shift d) (Y : Chain d (k+1) ℝ) :
    IntervalIntegrable (stageCost H j δ Y) volume (1/8) (3/8) :=
  (commutator_integrable Y δ _).add ((round_boundary_integrable (modOne Y) _).const_mul _)

theorem stage_estimate {d k : ℕ} {H : ℝ} (hH : 0 ≤ H) (j : ℕ) (δ : Shift d) (Y : Chain d (k+1) ℝ)
    (hb : boundary (modOne Y) = 0) :
    (∫ s in (1/8 : ℝ)..(3/8), stageCost H j δ Y s) ≤
      8*(imageWeight (2^j) δ Y-weightedMass W (2^(j+1)) (coarsen δ Y)) + (16*H)*(2^j * branching (2^j) (modOne Y)) := by
  unfold stageCost
  have hi : IntervalIntegrable (fun s => H*2^j*mass (2^j) (boundary (roundReal s Y))) volume (1/8) (3/8) :=
    (round_boundary_integrable (modOne Y) _).const_mul _
  rw [intervalIntegral.integral_add (commutator_integrable Y δ (2^(j+1))) hi,intervalIntegral.integral_const_mul]
  have hb' := (round_boundary_mass (mesh := 2^j) (by positivity) (modOne Y) hb).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 16) (branching_nonneg hb (by positivity)))
  have hm := rounding_commutator_bound d k j δ Y
  have H' := mul_le_mul_of_nonneg_left hb' (show 0 ≤ H*2^j by positivity)
  change (H*2^j)*(∫ s in (1/8 : ℝ)..(3/8), mass (2^j) (boundary (roundReal s Y))) ≤ _ at H'
  linarith

/-- Cumulative rounding and homotopy cost, excluding the initial term. Shifts are stored
in chronological order. -/
def historyCost {d k : ℕ} (H : ℝ) (R : Chain d (k+1) ℝ) :
    (j : ℕ) → (Fin j → Shift d) → ℝ → ℝ
  | 0, _, _ => 0
  | j+1, σ, s => historyCost H R j (fun i => σ i.castSucc) s +
      stageCost H j (σ (Fin.last j)) (iterCoarsen R j (fun i => σ i.castSucc)) s

theorem history_integrable {d k : ℕ} (H : ℝ) (R : Chain d (k+1) ℝ) (j : ℕ) (σ : Fin j → Shift d) :
    IntervalIntegrable (historyCost H R j σ) volume (1/8) (3/8) := by
  induction j with
  | zero => exact intervalIntegrable_const
  | succ j ih => exact (ih _).add (stage_integrable _ _ _ _)

theorem history_nonneg {d k : ℕ} {H : ℝ} (hH : 0 ≤ H) (R : Chain d (k+1) ℝ) (j : ℕ) (σ : Fin j → Shift d) (s : ℝ) :
    0 ≤ historyCost H R j σ s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    apply add_nonneg (ih _)
    exact add_nonneg (mass_nonneg (by positivity) _) (mul_nonneg (by positivity) (mass_nonneg (by positivity) _))

theorem average_history_integral {d k : ℕ} (H : ℝ) (R : Chain d (k+1) ℝ) (N : ℕ) :
    average (fun σ : Fin N → Shift d => ∫ s in (1/8 : ℝ)..(3/8), historyCost H R N σ s) =
    ∑ j ∈ Finset.range N, average (fun τ : Fin j → Shift d => average (fun δ : Shift d =>
      ∫ s in (1/8 : ℝ)..(3/8), stageCost H j δ (iterCoarsen R j τ) s)) := by
  induction N with
  | zero => simp [historyCost,average_const]
  | succ j ih =>
    simp only [historyCost,intervalIntegral.integral_add (history_integrable _ _ _ _) (stage_integrable _ _ _ _)]
    rw [average_snoc (fun τ δ => (∫ s in (1/8 : ℝ)..(3/8), historyCost H R j τ s) +
      ∫ s in (1/8 : ℝ)..(3/8), stageCost H j δ (iterCoarsen R j τ) s)]
    simp_rw [average_add,average_const]
    rw [Finset.sum_range_succ,ih]

theorem history_bound (h36 : Challenge.proposition3_6) {d k : ℕ} (hd : k+1 ≤ d) {H : ℝ} (hH : 0 ≤ H)
    (R : Chain d (k+1) ℝ) (hb : boundary (modOne R) = 0) (N : ℕ) :
    average (fun σ : Fin N → Shift d => ∫ s in (1/8 : ℝ)..(3/8), historyCost H R N σ s) ≤
      (8+32*H*(k+1 : ℝ))*mass 1 R := by
  let b := fun j => average (fun τ : Fin j → Shift d =>
    2^j * branching (2^j) (modOne (iterCoarsen R j τ)))
  let loss := fun j => average (fun τ : Fin j → Shift d => average (fun δ : Shift d =>
    imageWeight (2^j) δ (iterCoarsen R j τ) - weightedMass W (2^(j+1)) (coarsen δ (iterCoarsen R j τ))))
  have bs := multiscale_branching h36 (modOne R) hb N
  simp only [iterCoarsen_modOne,weightedMass_modOne] at bs
  change (∑ j ∈ Finset.range N, b j) ≤ _ at bs
  have ls := commutator_losses_telescope hd R N
  change (∑ j ∈ Finset.range N, loss j) ≤ _ at ls
  have step j :
      average (fun τ : Fin j → Shift d => average (fun δ : Shift d =>
        ∫ s in (1/8 : ℝ)..(3/8), stageCost H j δ (iterCoarsen R j τ) s)) ≤ 8*loss j + (16*H)*b j := by
    have h (τ : Fin j → Shift d) (δ : Shift d) := stage_estimate hH j δ (iterCoarsen R j τ)
      (by rw [← iterCoarsen_modOne]; exact iterCoarsen_cycle hb j τ)
    apply (average_mono (fun τ => average_mono (h τ))).trans_eq
    simp only [average_add,average_mul,average_const,b,loss]
  rw [average_history_integral]
  apply (Finset.sum_le_sum (fun j _ => step j)).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hW := weightedMass_W_le (by norm_num : (0:ℝ) ≤ 1) R
  have h₁ := mul_le_mul_of_nonneg_left (bs.trans (mul_le_mul_of_nonneg_left hW (by positivity))) (show 0 ≤ 16*H by positivity)
  linarith

end FIFN
