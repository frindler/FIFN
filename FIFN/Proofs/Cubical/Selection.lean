module

public import FIFN.Proofs.Cubical.Multiscale

/-! # Termination and choice of a dyadic history and rounding threshold -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
open Set MeasureTheory
namespace FIFN

theorem many_terminal_histories {d k : ℕ} {G : Type*} [AddCommGroup G] (hd : k+1 ≤ d)
    (R : Chain d (k+1) G) : ∃ N : ℕ, average
      (fun σ : Fin N → Shift d => ((iterCoarsen R N σ).support.card : ℝ)) ≤ 1/4 := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (4*(R.support.card : ℝ))
    (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) (Nat.succ_ne_zero k))
  refine ⟨N,(avg_support_iter hd R N).trans ?_⟩
  apply (div_le_iff₀ (by positivity)).mpr
  change 4*(R.support.card : ℝ) < ((2:ℝ)^(k+1))^N at hN
  linarith

/-- The interval of thresholds has length 1/4. An integral bound B and at least
three quarters terminal histories give a joint choice of cost at most 8B. -/
theorem choose_terminal {α : Type*} [Fintype α] [Nonempty α] (n : α → ℕ) (f : α → ℝ → ℝ)
    {B : ℝ} (hB : 0 < B) (hn : average (fun a => (n a : ℝ)) ≤ 1/4)
    (hf : ∀ a, IntervalIntegrable (f a) volume (1/8) (3/8))
    (hpos : ∀ a s, s ∈ Threshold → 0 ≤ f a s)
    (hcost : average (fun a => ∫ s in (1/8 : ℝ)..(3/8), f a s) ≤ B) :
    ∃ a s, s ∈ Threshold ∧ n a = 0 ∧ f a s ≤ 8*B := by
  by_contra! h
  have hl a : (8*B*(1-(n a : ℝ)))/4 ≤ ∫ s in (1/8 : ℝ)..(3/8), f a s := by
    have H : (∫ _ in (1/8 : ℝ)..(3/8), 8*B*(1-(n a : ℝ))) ≤
        ∫ s in (1/8 : ℝ)..(3/8), f a s := by
      apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const (hf a)
      intro s hs
      by_cases hz : n a = 0
      · simpa [hz] using (h a s hs hz).le
      · have hn' : (1:ℝ) ≤ n a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
        exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans (hpos a s hs)
    rw [intervalIntegral.integral_const,smul_eq_mul] at H
    linarith
  have H := (average_mono hl).trans hcost
  have he : average (fun a => 8*B*(1-(n a:ℝ))/4) = 2*B*(1-average (fun a => (n a:ℝ))) := by
    simp_rw [show ∀ a, 8*B*(1-(n a:ℝ))/4 = (2*B)*(1-(n a:ℝ)) by intro a; ring]
    rw [average_mul,average_sub,average_const]
  rw [he] at H
  nlinarith [mul_le_mul_of_nonneg_left hn hB.le]

/-- A chain of excessive dimension has no cells, including its support. -/
theorem chain_eq_zero_of_dim {d p : ℕ} {G : Type*} [Zero G] (hp : d < p) (R : Chain d p G) : R = 0 := by
  ext Q
  have h := Fintype.card_le_of_injective Q.dir Q.dir.injective
  simp only [Fintype.card_fin] at h
  omega

theorem mass_nonneg {d p : ℕ} {G : Type*} [NormedAddCommGroup G] {h : ℝ} (hh : 0 ≤ h) (R : Chain d p G) :
    0 ≤ mass h R := weightedMass_nonneg norm_nonneg hh R

theorem mass_one_pos {d p : ℕ} {G : Type*} [NormedAddCommGroup G] {R : Chain d p G} (h : R ≠ 0) :
    0 < mass 1 R := by
  simp only [mass_eq,one_pow,one_mul,l1,Finsupp.sum]
  exact Finset.sum_pos (fun Q hQ => norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hQ))
    (Finsupp.support_nonempty_iff.mpr h)

theorem weight_le_norm (x : Circle) : V ‖x‖ ≤ ‖x‖ := by
  have hx : ‖x‖ ≤ 1/2 := by simpa using AddCircle.norm_le_half_period (1 : ℝ) (x := x) (by norm_num)
  rw [V_of_nonneg (norm_nonneg _), ite_eq_left hx]
  nlinarith [sq_nonneg ‖x‖]

theorem weightedMass_modOne {d p : ℕ} (h : ℝ) (R : Chain d p ℝ) :
    weightedMass (fun x => V ‖x‖) h (modOne R) = weightedMass W h R := by
  unfold weightedMass
  congr 1
  apply Finsupp.sum_mapRange_index (hf := map_zero _)
  intro Q; exact (congrArg V (norm_zero : ‖(0:Circle)‖ = 0)).trans V_zero

theorem weightedMass_W_le {d p : ℕ} {h : ℝ} (hh : 0 ≤ h) (R : Chain d p ℝ) : weightedMass W h R ≤ mass h R := by
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh _)
  exact Finsupp.sum_le_sum (fun Q _ => (weight_le_norm (R Q : Circle)).trans QuotientAddGroup.norm_mk_le_norm)

@[simp] theorem iterCoarsen_modOne {d p : ℕ} (R : Chain d p ℝ) (n : ℕ) (σ : Fin n → Shift d) :
    iterCoarsen (modOne R) n σ = modOne (iterCoarsen R n σ) := by
  induction n with
  | zero => rfl
  | succ j ih => rw [iterCoarsen,ih,iterCoarsen,modOne,coarsen_mapCoeff]

end FIFN
