module

public import FIFN.Proofs.Cubical.Branching
public import FIFN.Proofs.Cubical.Lifting

/-! # Averaged half-integral rounding (Section 3.1) -/

@[expose] public section
noncomputable section
open scoped BigOperators Classical
open Set MeasureTheory
namespace FIFN

theorem rep_coe {t : ℝ} (h : t ∈ Ico (-(1/2 : ℝ)) (1/2)) : rep (t : Circle) = t := by
  apply AddCircle.equivIco_coe_of_mem
  simpa only [show -(1/2 : ℝ) + 1 = 1/2 by norm_num] using h

theorem rep_mem (x : Circle) : rep x ∈ Ico (-(1/2 : ℝ)) (1/2) := by
  simpa only [rep, show -(1/2 : ℝ) + 1 = 1/2 by norm_num] using
    (AddCircle.equivIco 1 (-(1/2 : ℝ)) x).property

@[simp] theorem coe_rep (x : Circle) : ((rep x : ℝ) : Circle) = x := AddCircle.coe_equivIco

theorem roundAt_zero {s : ℝ} (h : 0 ≤ s) : roundAt s 0 = 0 := by
  simp [roundAt, not_lt.mpr h, show ¬(0 : ℝ) < -s by linarith]

@[simp] theorem rounded_apply {d p : ℕ} {s : ℝ} (hs : 0 ≤ s) (R : Chain d p Circle) (Q : Cube d p) :
    rounded s R Q = roundAt s (R Q) := by
  change (if R Q = 0 then 0 else _) = _
  split_ifs with h
  · rw [h, roundAt_zero hs]
  · rfl

theorem roundAt_bound {s : ℝ} (hs : s ∈ Threshold) (x : Circle) : |roundAt s x| ≤ 3 * ‖x‖ := by
  rw [← rep_norm, Real.norm_eq_abs]
  obtain ⟨hs₁,hs₂⟩ := hs
  obtain ⟨h₁,h₂⟩ := rep_mem x
  unfold roundAt
  dsimp only
  split_ifs <;> rw [abs_le] <;> constructor <;> cases abs_cases (rep x) <;> grind

theorem rounded_mass_bound {d p : ℕ} {s mesh : ℝ} (hs : s ∈ Threshold) (hm : 0 ≤ mesh)
    (R : Chain d p Circle) : mass mesh (rounded s R) ≤ 3 * mass mesh R := by
  rw [mass_eq, mass_eq, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hm _)
  rw [rounded, l1_mapRange, l1, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro Q hQ
  simpa only [Finsupp.mem_support_iff.mp hQ, ite_false, Real.norm_eq_abs] using roundAt_bound hs (R Q)

theorem neg_half : -half = half := by
  have h : half + half = 0 := by
    rw [half, ← AddCircle.coe_add]
    norm_num [AddCircle.coe_period]
  exact neg_eq_of_add_eq_zero_left h

theorem roundAt_halfResidue {s : ℝ} (x : Circle) :
    x - ((roundAt s x : ℝ) : Circle) = 0 ∨ x - ((roundAt s x : ℝ) : Circle) = half := by
  unfold roundAt
  dsimp only
  split_ifs
  · right; rw [AddCircle.coe_add, coe_rep]; change x - (x+half) = half; simpa using neg_half
  · right; rw [AddCircle.coe_sub, coe_rep]; change x - (x-half) = half; abel
  · left; simp

/-- The first of the two jumps encountered on going from 0 to t. -/
private def jump (t s : ℝ) : ℝ := if s < t then 1 else 0
private def jumps (t s : ℝ) : ℝ := jump t s + (1 - jump (1-t) s)

/-- On the unit interval A_s([t]) = t - N_s(t)/2, including the threshold endpoints. -/
private theorem roundAt_unit {s t : ℝ} (hs : s ∈ Threshold) (ht : t ∈ Icc 0 1) :
    roundAt s (t : Circle) = t - jumps t s / 2 := by
  obtain ⟨hlo,hhi⟩ := hs
  obtain ⟨ht₀,ht₁⟩ := ht
  by_cases h : t < 1/2
  · rw [roundAt, rep_coe ⟨by linarith, h⟩]
    dsimp [jumps, jump]
    split_ifs <;> linarith
  · have hrep : rep (t : Circle) = t-1 := by
      have he : (((t-1 : ℝ) : Circle)) = (t : Circle) := by
        rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
      rw [← he, rep_coe ⟨by linarith, by linarith⟩]
    rw [roundAt, hrep]
    dsimp [jumps, jump]
    split_ifs <;> linarith

private theorem unit_rep_exists (x : Circle) : ∃ t : ℝ, t ∈ Icc 0 1 ∧ (t : Circle) = x := by
  let t := AddCircle.equivIco 1 (0 : ℝ) x
  exact ⟨t.val, ⟨t.property.1, by simpa using (le_of_lt t.property.2)⟩, AddCircle.coe_equivIco⟩

private theorem coe_one_sub (t : ℝ) : ((1-t : ℝ) : Circle) = -(t : Circle) := by
  rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub]

theorem roundAt_neg {s : ℝ} (hs : s ∈ Threshold) (x : Circle) : roundAt s (-x) = -roundAt s x := by
  obtain ⟨t,ht,rfl⟩ := unit_rep_exists x
  have ht' : 1-t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [← coe_one_sub, roundAt_unit hs ht', roundAt_unit hs ht]
  simp only [jumps, sub_sub_cancel]
  ring

theorem weight_unit {t : ℝ} (ht : t ∈ Icc 0 1) : V ‖(t : Circle)‖ = t*(1-t) := by
  have hnorm (u : ℝ) (hu : 0 ≤ u) (hb : u ≤ 1/2) : ‖(u : Circle)‖ = u := by
    have h := (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).mpr
      (show |u| ≤ |(1 : ℝ)|/2 by simpa [abs_of_nonneg hu] using hb)
    rwa [abs_of_nonneg hu] at h
  by_cases h : t ≤ 1/2
  · rw [hnorm _ ht.1 h]; rw [V_of_nonneg ht.1, ite_eq_left h]
  · have hu : 0 ≤ 1-t := by linarith [ht.2]
    have hb : 1-t ≤ 1/2 := by linarith
    have he := hnorm _ hu hb
    rw [coe_one_sub, norm_neg] at he
    rw [he]; rw [V_of_nonneg hu, ite_eq_left hb]; ring

private theorem jump_integrable (t : ℝ) :
    IntervalIntegrable (jump t) volume (1/8) (3/8) := by
  rw [intervalIntegrable_iff]
  change IntegrableOn ((Iio t).indicator (fun _ : ℝ => (1 : ℝ))) _ _
  exact (intervalIntegrable_iff.mp (intervalIntegrable_const (c := (1 : ℝ)))).indicator measurableSet_Iio

private theorem jumps_integrable (t : ℝ) :
    IntervalIntegrable (jumps t) volume (1/8) (3/8) :=
  (jump_integrable t).add (intervalIntegrable_const.sub (jump_integrable (1-t)))

theorem roundAt_integrable (x : Circle) :
    IntervalIntegrable (fun s => roundAt s x) volume (1/8) (3/8) := by
  obtain ⟨t,ht,rfl⟩ := unit_rep_exists x
  apply ((intervalIntegrable_const (c := t)).sub ((jumps_integrable t).div_const 2)).congr
  intro s hs
  have hs' : s ∈ Threshold := (uIoc_of_le (by norm_num : (1/8 : ℝ) ≤ 3/8) ▸ hs) |> Ioc_subset_Icc_self
  exact (roundAt_unit hs' ht).symm

private def cumJump (t : ℝ) : ℝ := max 0 (min (3/8) t - 1/8)

private theorem integral_jump (t : ℝ) : (∫ s in (1/8 : ℝ)..(3/8), jump t s) = cumJump t := by
  have hae : (∫ s in (1/8 : ℝ)..(3/8), jump t s) =
      ∫ s in (1/8 : ℝ)..(3/8), (Iic t).indicator (fun _ : ℝ => (1:ℝ)) s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne t] with s hs _
    simp [jump, Set.indicator, lt_iff_le_and_ne, hs]
  rw [hae, intervalIntegral.integral_of_le (by norm_num),
    integral_indicator_const _ measurableSet_Iic, measureReal_restrict_apply measurableSet_Iic,
    Set.inter_comm, Set.Ioc_inter_Iic, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal']
  simp [cumJump, max_comm]

private def cum (t : ℝ) := cumJump t + (1/4 - cumJump (1-t))

private theorem integral_jumps (t : ℝ) : (∫ s in (1/8 : ℝ)..(3/8), jumps t s) = cum t := by
  rw [show jumps t = (fun s => jump t s + (1 - jump (1-t) s)) by rfl,
    intervalIntegral.integral_add (jump_integrable _) (intervalIntegrable_const.sub (jump_integrable _)),
    intervalIntegral.integral_sub intervalIntegrable_const (jump_integrable _),
    integral_jump, integral_jump, intervalIntegral.integral_const]
  norm_num [cum]

private theorem cumJump_increment {x y : ℝ} (hxy : x ≤ y) : cumJump y - cumJump x ≤ y-x := by
  unfold cumJump
  simp only [max_def, min_def]; split_ifs <;> linarith

private theorem cum_increment {x y : ℝ} (hxy : x ≤ y) : cum y - cum x ≤ y-x := by
  have hhi {t : ℝ} (ht : 1/2 ≤ t) : cumJump t = 1/4 := by
    unfold cumJump
    rw [min_eq_left (by linarith)]; norm_num
  have left {u v : ℝ} (huv : u ≤ v) (hv : v ≤ 1/2) : cum v - cum u ≤ v-u := by
    simp only [cum, hhi (t := 1-v) (by linarith), hhi (t := 1-u) (by linarith)]
    linarith [cumJump_increment huv]
  have right {u v : ℝ} (huv : u ≤ v) (hu : 1/2 ≤ u) : cum v - cum u ≤ v-u := by
    simp only [cum, hhi hu, hhi (hu.trans huv)]
    linarith [cumJump_increment (show 1-v ≤ 1-u by linarith)]
  rcases le_total y (1/2) with h|h
  · exact left hxy h
  rcases le_total (1/2) x with hx|hx
  · exact right hxy hx
  · linarith [left hx le_rfl, right h le_rfl]

private theorem jumps_mono (s : ℝ) : Monotone (fun t => jumps t s) := by
  intro x y h
  simp only [jumps, jump]; split_ifs <;> linarith

private def errorAt (x y : Circle) (s : ℝ) :=
  |roundAt s x + roundAt s y - roundAt s (x+y)|

private theorem error_integrable (x y : Circle) :
    IntervalIntegrable (errorAt x y) volume (1/8) (3/8) :=
  (((roundAt_integrable x).add (roundAt_integrable y)).sub (roundAt_integrable _)).abs

private theorem binary_sorted {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : a+b ≤ 1) :
    (∫ s in (1/8 : ℝ)..(3/8), errorAt (a : Circle) (b : Circle) s) ≤ 4 * a*b := by
  have h0 : 0 ≤ b := ha.trans hab
  have hA : a ∈ Icc (0:ℝ) 1 := ⟨ha, by linarith⟩
  have hB : b ∈ Icc (0:ℝ) 1 := ⟨h0, by linarith⟩
  have hT : a+b ∈ Icc (0:ℝ) 1 := ⟨by linarith, ht⟩
  have herr (s : ℝ) (hs : s ∈ Threshold) :
      errorAt (a : Circle) (b : Circle) s = |jumps (a+b) s - jumps b s - jumps a s| / 2 := by
    rw [errorAt, ← AddCircle.coe_add, roundAt_unit hs hA, roundAt_unit hs hB, roundAt_unit hs hT,
      show a - jumps a s / 2 + (b - jumps b s / 2) - (a+b - jumps (a+b) s / 2) =
        (jumps (a+b) s - jumps b s - jumps a s)/2 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  let f := fun s => (jumps (a+b) s - jumps b s + jumps a s)/2
  have hf : IntervalIntegrable f volume (1/8) (3/8) :=
    (((jumps_integrable _).sub (jumps_integrable _)).add (jumps_integrable _)).div_const _
  have hle : (∫ s in (1/8 : ℝ)..(3/8), errorAt (a : Circle) (b : Circle) s) ≤
      ∫ s in (1/8 : ℝ)..(3/8), f s := by
    apply intervalIntegral.integral_mono_on (by norm_num) (error_integrable _ _) hf
    intro s hs
    rw [herr s hs]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have hm := jumps_mono s (show b ≤ a+b by linarith)
    have hn : 0 ≤ jumps a s := by unfold jumps jump; split_ifs <;> norm_num
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have he : (∫ s in (1/8 : ℝ)..(3/8), f s) = (cum (a+b) - cum b + cum a)/2 := by
    dsimp only [f]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      ((jumps_integrable _).sub (jumps_integrable _)) (jumps_integrable _),
      intervalIntegral.integral_sub (jumps_integrable _) (jumps_integrable _)]
    simp only [integral_jumps]
  have hc0 : cum 0 = 0 := by norm_num [cum, cumJump]
  have h1 := cum_increment (show b ≤ a+b by linarith)
  have h2 := cum_increment ha
  rw [he] at hle
  -- Below 1/4 the lower cutoff of the rounding interval improves the increment bound.
  have cum_short {t : ℝ} (ht : t ≤ 3/8) : cum t = max 0 (t-1/8) := by
    norm_num [cum, cumJump, min_eq_right ht, min_eq_left (show 3/8 ≤ 1-t by linarith)]
  by_cases hb : 1/4 ≤ b
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hb)]
  by_cases hb' : b ≤ 1/8
  · rw [cum_short (by linarith : a+b ≤ 3/8), cum_short (by linarith : b ≤ 3/8),
      cum_short (by linarith : a ≤ 3/8), max_eq_left (by linarith : b-1/8 ≤ 0),
      max_eq_left (by linarith : a-1/8 ≤ 0)] at hle
    rcases le_total (a+b-1/8) 0 with h | h
    · rw [max_eq_left h] at hle
      nlinarith [mul_nonneg ha h0]
    · rw [max_eq_right h] at hle
      nlinarith [mul_nonneg (show 0 ≤ 1/8-a by linarith) (show 0 ≤ 1/8-b by linarith)]
  · rw [cum_short (by linarith : a ≤ 3/8)] at hle
    rcases le_total a (1/8) with h | h
    · rw [max_eq_left (sub_nonpos.mpr h)] at hle
      nlinarith [mul_nonneg ha (show 0 ≤ b-1/8 by linarith)]
    · rw [max_eq_right (sub_nonneg.mpr h)] at hle
      nlinarith [sq_nonneg (a-1/8), mul_nonneg ha (sub_nonneg.mpr hab)]

private theorem binary_unit {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b ≤ 1) :
    (∫ s in (1/8 : ℝ)..(3/8), errorAt (a : Circle) (b : Circle) s) ≤
      2 * (V ‖(a : Circle)‖ + V ‖(b : Circle)‖ - V ‖(a : Circle)+(b : Circle)‖) := by
  rw [← AddCircle.coe_add, weight_unit ⟨ha, by linarith⟩, weight_unit ⟨hb, by linarith⟩,
    weight_unit ⟨by linarith, ht⟩]
  rcases le_total a b with h|h
  · linarith [binary_sorted ha h ht]
  · have he : errorAt (a : Circle) (b : Circle) = errorAt (b : Circle) (a : Circle) := by
      funext s; simp only [errorAt, add_comm]
    rw [he]
    linarith [binary_sorted hb h (by linarith : b+a ≤ 1)]

/-- Two-summand case of Lemma 3.2. Reflection puts the sum of the representatives in [0,1]. -/
theorem rounding_pair (x y : Circle) :
    (∫ s in (1/8 : ℝ)..(3/8), |roundAt s x + roundAt s y - roundAt s (x+y)|) ≤
      2 * (V ‖x‖ + V ‖y‖ - V ‖x+y‖) := by
  obtain ⟨a,ha,rfl⟩ := unit_rep_exists x
  obtain ⟨b,hb,rfl⟩ := unit_rep_exists y
  by_cases h : a+b ≤ 1
  · exact binary_unit ha.1 hb.1 h
  · have h' := binary_unit (a := 1-a) (b := 1-b) (by linarith [ha.2]) (by linarith [hb.2]) (by linarith)
    simp only [coe_one_sub, ← neg_add, norm_neg] at h'
    apply le_trans (le_of_eq ?_) h'
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by norm_num)] at hs
    simp only [errorAt, ← neg_add, roundAt_neg hs]
    rw [neg_add, show -roundAt s (a : Circle) + -roundAt s (b : Circle) -
      -roundAt s ((a : Circle)+(b : Circle)) =
      -(roundAt s (a : Circle) + roundAt s (b : Circle) - roundAt s ((a : Circle)+(b : Circle))) by ring,
      abs_neg]

/-- Finite-family form, allowing the incident cubes at a face as the indexing set. -/
theorem rounding_sum {ι : Type*} (I : Finset ι) (x : ι → Circle) :
    (∫ s in (1/8 : ℝ)..(3/8), |(∑ i ∈ I, roundAt s (x i)) - roundAt s (∑ i ∈ I, x i)|) ≤
      2 * ((∑ i ∈ I, V ‖x i‖) - V ‖∑ i ∈ I, x i‖) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, norm_zero, V_zero, sub_self, mul_zero]
    apply le_of_eq
    apply intervalIntegral.integral_zero_ae
    filter_upwards with s hs
    rw [uIoc_of_le (by norm_num)] at hs
    simp [roundAt_zero (show 0 ≤ s by linarith [hs.1])]
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    let t := ∑ j ∈ I, x j
    let Y := fun s => ∑ j ∈ I, roundAt s (x j)
    have hY : IntervalIntegrable Y volume (1/8) (3/8) := by
      simpa only [Y, Finset.sum_fn] using IntervalIntegrable.sum I (fun j _ => roundAt_integrable (x j))
    have hi₁ := (hY.sub (roundAt_integrable t)).abs
    have hi₂ := error_integrable (x i) t
    have H : (∫ s in (1/8 : ℝ)..(3/8), |roundAt s (x i) + Y s - roundAt s (x i+t)|) ≤
        ∫ s in (1/8 : ℝ)..(3/8), |Y s - roundAt s t| + errorAt (x i) t s := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((((roundAt_integrable _).add hY).sub (roundAt_integrable _)).abs) (hi₁.add hi₂)
      intro s _
      unfold errorAt
      calc
        _ = |(Y s-roundAt s t) + (roundAt s (x i)+roundAt s t-roundAt s (x i+t))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [intervalIntegral.integral_add hi₁ hi₂] at H
    have hpair := rounding_pair (x i) t
    change (∫ s in (1/8 : ℝ)..(3/8), errorAt (x i) t s) ≤ _ at hpair
    change (∫ s in (1/8 : ℝ)..(3/8), |Y s-roundAt s t|) ≤ _ at ih
    change (∫ s in (1/8 : ℝ)..(3/8), |roundAt s (x i) + Y s - roundAt s (x i+t)|) ≤ _
    dsimp only [t] at *
    linarith

theorem lemma3_2 : Challenge.lemma3_2 := by
  intro m x
  linarith [rounding_sum Finset.univ x]

end FIFN
