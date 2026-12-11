module

public import FIFN.Proofs.Cubical.CoarseningBoundary
public import FIFN.Proofs.Cubical.BranchingEstimates

/-! # Averaging the multiscale branching and commutator sums in Sections 3.4 and 3.5 -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

theorem average_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) : average (fun _ : α => c) = c := by
  simp [average]

theorem average_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    average (fun a => f a + g a) = average f + average g := by simp [average,Finset.sum_add_distrib,add_div]

theorem average_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    average (fun a => f a - g a) = average f - average g := by simp [average,Finset.sum_sub_distrib,sub_div]

theorem average_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    average (fun a => c * f a) = c * average f := by simp only [average,← Finset.mul_sum,mul_div_assoc]

theorem average_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ average f :=
  div_nonneg (Finset.sum_nonneg (fun a _ => h a)) (by positivity)

theorem weightedMass_nonneg {d p : ℕ} {G : Type*} [Zero G] {w : G → ℝ} (hw : ∀ x, 0 ≤ w x)
    {mesh : ℝ} (hm : 0 ≤ mesh) (R : Chain d p G) : 0 ≤ weightedMass w mesh R :=
  mul_nonneg (pow_nonneg hm _) (Finset.sum_nonneg (fun _ _ => hw _))

theorem branching_nonneg {d k : ℕ} {G : Type*} [NormedAddCommGroup G] {R : Chain d (k+1) G}
    (hb : boundary R = 0) {mesh : ℝ} (hm : 0 ≤ mesh) : 0 ≤ branching mesh R :=
  mul_nonneg (pow_nonneg hm _) (Finset.sum_nonneg fun F _ => (beta_characterization R hb F).1)

theorem multiscale_branching (h36 : Challenge.proposition3_6) {d k : ℕ} (R : Chain d (k+1) Circle)
    (hb : boundary R = 0) (N : ℕ) :
    (∑ j ∈ Finset.range N, average (fun σ : Fin j → Shift d => 2^j * branching (2^j) (iterCoarsen R j σ))) ≤
      2 * (k+1 : ℝ) * weightedMass (fun x => V ‖x‖) 1 R := by
  let b := fun j => average (fun σ : Fin j → Shift d => 2^j * branching (2^j) (iterCoarsen R j σ))
  let m := fun j => average (fun σ : Fin j → Shift d => weightedMass (fun x => V ‖x‖) (2^j) (iterCoarsen R j σ))
  have hb₀ : 0 ≤ b 0 := average_nonneg (fun _ => mul_nonneg (by positivity) (branching_nonneg hb (by positivity)))
  have hmN : 0 ≤ m N := average_nonneg (fun _ => weightedMass_nonneg (fun _ => V_nonneg _) (by positivity) _)
  have hend : b N ≤ (k+1 : ℝ)*m N := by
    dsimp only [b,m]
    rw [← average_mul]
    exact average_mono (fun σ => branching_upper _ (by positivity) _)
  have hrec (j : ℕ) : b j ≤ b (j+1)/2 + (k+1 : ℝ)*(m j-m (j+1)) := by
    let Y := fun τ : Fin j → Shift d => iterCoarsen R j τ
    let h := (2^j : ℝ)
    let g := fun (τ : Fin j → Shift d) (δ : Shift d) => branching (2^(j+1)) (coarsen δ (Y τ))
    let w := fun (τ : Fin j → Shift d) (δ : Shift d) => weightedMass (fun x => V ‖x‖) (2^(j+1)) (coarsen δ (Y τ))
    have H := average_mono (fun τ => h36 d k j (Y τ) (iterCoarsen_cycle hb j τ))
    change b j ≤ average (fun τ => average (fun δ => h * g τ δ) +
      (k+1 : ℝ)*(weightedMass (fun x => V ‖x‖) h (Y τ) - average (w τ))) at H
    rw [average_add,average_mul,average_sub] at H
    have hw : average (fun τ => average (w τ)) = m (j+1) := (average_snoc w).symm
    have hg : average (fun τ => average (fun δ => h*g τ δ)) = b (j+1)/2 := by
      rw [← average_snoc (fun τ δ => h*g τ δ)]
      dsimp only [b,iterCoarsen,g,Y]
      rw [average_mul,average_mul,pow_succ]
      ring
    rw [hw,hg] at H
    exact H
  have H := branching_telescope b m N (by positivity : 0 ≤ (k+1 : ℝ)) hb₀ hmN hend (fun j _ => hrec j)
  simpa only [m,iterCoarsen,pow_zero,average_const] using H

theorem commutator_losses_telescope {d p : ℕ} (hd : p ≤ d) (R : Chain d p ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, average (fun τ : Fin j → Shift d => average (fun δ : Shift d =>
        imageWeight (2^j) δ (iterCoarsen R j τ) -
        weightedMass W (2^(j+1)) (coarsen δ (iterCoarsen R j τ))))) ≤ weightedMass W 1 R := by
  let m := fun j => average (fun σ : Fin j → Shift d => weightedMass W (2^j) (iterCoarsen R j σ))
  have hstep j :
      average (fun τ : Fin j → Shift d => average (fun δ : Shift d =>
        imageWeight (2^j) δ (iterCoarsen R j τ) -
        weightedMass W (2^(j+1)) (coarsen δ (iterCoarsen R j τ)))) = m j - m (j+1) := by
    simp_rw [average_sub,average_imageWeight hd]
    congr 1
    exact (average_snoc (fun τ δ => weightedMass W (2^(j+1)) (coarsen δ (iterCoarsen R j τ)))).symm
  simp_rw [hstep]
  rw [Finset.sum_range_sub']
  have h : 0 ≤ m N := average_nonneg (fun _ => weightedMass_nonneg (fun _ => V_nonneg _) (by positivity) _)
  have h₀ : m 0 = weightedMass W 1 R := by simp [m,iterCoarsen,average_const]
  linarith

/-- A single coarsening can only decrease the number of supported cells relative
to the number of survivors. Cancellations between cells in the same fibre are allowed. -/
theorem card_support_coarsen {d p : ℕ} {G : Type*} [AddCommGroup G] (δ : Shift d) (R : Chain d p G) :
    (coarsen δ R).support.card ≤ (R.support.filter (survives δ)).card := by
  have h : (coarsen δ R).support ⊆ (R.support.filter (survives δ)).image (coarseCube δ) := by
    intro P hP
    by_contra h
    apply Finsupp.mem_support_iff.mp hP
    rw [coarsen_coeff_over δ R (Finset.Subset.refl _) P]
    apply Finset.sum_eq_zero
    intro Q hQ
    obtain ⟨hr,hs,he⟩ := Finset.mem_filter.mp hQ
    exact False.elim (h (Finset.mem_image.mpr ⟨Q,Finset.mem_filter.mpr ⟨hr,hs⟩,he⟩))
  exact (Finset.card_le_card h).trans Finset.card_image_le

theorem avg_support_coarsen {d p : ℕ} {G : Type*} [AddCommGroup G] (hd : p ≤ d) (R : Chain d p G) :
    average (fun δ : Shift d => ((coarsen δ R).support.card : ℝ)) ≤ (R.support.card : ℝ)/2^p := by
  apply (average_mono (fun δ => (Nat.cast_le.mpr (card_support_coarsen δ R) : (_:ℝ) ≤ _))).trans_eq
  unfold average
  have h : (∑ δ : Shift d, (R.support.filter (survives δ)).card) = R.support.card * 2^(d-p) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter,survival_count,Finset.sum_const,nsmul_eq_mul]
    simp
  have h' : (∑ δ : Shift d, ((R.support.filter (survives δ)).card : ℝ)) = R.support.card * (2:ℝ)^(d-p) := by
    exact_mod_cast h
  rw [h',show Fintype.card (Shift d) = 2^d by simp [Shift],Nat.cast_pow,Nat.cast_ofNat]
  have hh : (2:ℝ)^(d-p)*2^p = 2^d := by rw [← pow_add,Nat.sub_add_cancel hd]
  field_simp
  linear_combination (R.support.card : ℝ)*hh

theorem avg_support_iter {d p : ℕ} {G : Type*} [AddCommGroup G] (hd : p ≤ d) (R : Chain d p G) (N : ℕ) :
    average (fun σ : Fin N → Shift d => ((iterCoarsen R N σ).support.card : ℝ)) ≤
      (R.support.card : ℝ)/(2^p : ℝ)^N := by
  induction N with
  | zero => simp [iterCoarsen,average_const]
  | succ n ih =>
    simp only [iterCoarsen]
    rw [average_snoc (fun τ δ => ((coarsen δ (iterCoarsen R n τ)).support.card : ℝ))]
    have H := average_mono (fun τ => avg_support_coarsen hd (iterCoarsen R n τ))
    apply H.trans
    simp_rw [div_eq_inv_mul,average_mul]
    rw [pow_succ,mul_inv_rev]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [div_eq_inv_mul] using ih) (by positivity)

end FIFN
