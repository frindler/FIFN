module

public import FIFN.Proofs.Cubical.Rounding

/-! # Circle coefficients and boundary errors (Lemma 3.3) -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
open Set MeasureTheory
namespace FIFN

theorem modOne_short {d p : ℕ} {R : Chain d p ℝ} (h : ∀ Q, |R Q| ≤ 1/2) (Q : Cube d p) :
    ‖modOne R Q‖ = ‖R Q‖ := by
  apply (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).mpr
  simpa only [abs_one] using h Q

theorem support_modOne_short {d p : ℕ} {R : Chain d p ℝ} (h : ∀ Q, |R Q| ≤ 1/2) :
    (modOne R).support = R.support := by
  ext Q
  simp only [Finsupp.mem_support_iff]
  exact (norm_ne_zero_iff.symm.trans (by rw [modOne_short h Q]; exact norm_ne_zero_iff))

theorem incident_modOne_short {d p : ℕ} {R : Chain d (p+1) ℝ} (h : ∀ Q, |R Q| ≤ 1/2) (F : Cube d p) :
    incident (modOne R) F = incident R F := by rw [incident,incident,support_modOne_short h]

theorem beta_modOne_short {d p : ℕ} {R : Chain d (p+1) ℝ} (h : ∀ Q, |R Q| ≤ 1/2) (F : Cube d p) :
    beta (modOne R) F = beta R F := by simp only [beta,incident_modOne_short h,modOne_short h]

theorem branching_modOne_short {d p : ℕ} {R : Chain d (p+1) ℝ} (h : ∀ Q, |R Q| ≤ 1/2) (mesh : ℝ) :
    branching mesh (modOne R) = branching mesh R := by
  simp only [branching,allFaces,support_modOne_short h,beta_modOne_short h]

theorem modOne_cycle {d k : ℕ} {R : Chain d (k+1) ℝ} (h : ∃ T : Chain d k ℤ, boundary R = castInt T) :
    boundary (modOne R) = 0 := by
  obtain ⟨T,hT⟩ := h
  rw [modOne,boundary_mapCoeff]
  change modOne (boundary R) = 0
  rw [hT,modOne_castInt]

theorem beta_zero_iff_short :
  ∀ (d k : ℕ) (R : Chain d (k+1) ℝ), (∃ T : Chain d k ℤ, boundary R = castInt T) →
    (∀ Q, |R Q| ≤ 1/2) → ∀ F, beta R F = 0 ↔ (incident R F).card = 0 ∨ (incident R F).card = 2 := by
  intro d k R hb hr F
  simpa only [beta_modOne_short hr,incident_modOne_short hr] using (beta_characterization _ (modOne_cycle hb) F).2

private theorem cellBoundary_at_face {d p : ℕ} {G : Type*} [NormedAddCommGroup G]
    (Q : Cube d (p+1)) (u : Fin (p+1) × Bool) (a : G) :
    cellBoundary Q a (Q.face u.1 u.2) = signed u.1 u.2 a := by
  unfold cellBoundary
  rw [Finsupp.finsetSum_apply,Finset.sum_eq_single u]
  · simp
  · intro v _ hv
    exact Finsupp.single_eq_of_ne' (fun e => hv (Q.face_injective e))
  · simp

theorem cellBoundary_odd_at {d p : ℕ} {G H : Type*} [NormedAddCommGroup G] [NormedAddCommGroup H]
    (f : G → H) (hf : f 0 = 0) (hneg : ∀ a, f (-a) = -f a)
    (Q : Cube d (p+1)) (a : G) (F : Cube d p) :
    cellBoundary Q (f a) F = f (cellBoundary Q a F) := by
  by_cases h : F ∈ Q.faces
  · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
    rw [cellBoundary_at_face Q u (f a),cellBoundary_at_face Q u a]
    unfold signed; split_ifs <;> simp [hneg]
  · have h₁ : cellBoundary Q (f a) F = 0 := norm_eq_zero.mp (by simp [norm_cellBoundary_at,h])
    have h₂ : cellBoundary Q a F = 0 := norm_eq_zero.mp (by simp [norm_cellBoundary_at,h])
    rw [h₁,h₂,hf]

theorem boundary_mapRange_at {d p : ℕ} {G H : Type*} [NormedAddCommGroup G] [NormedAddCommGroup H]
    (f : G → H) (hf : f 0 = 0) (hneg : ∀ a, f (-a) = -f a)
    (R : Chain d (p+1) G) (F : Cube d p) :
    boundary (R.mapRange f hf) F = ∑ Q ∈ incident R F, f (cellBoundary Q (R Q) F) := by
  rw [boundary,Finsupp.sum_apply,Finsupp.sum_mapRange_index (fun Q => by simp)]
  unfold Finsupp.sum incident
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro Q _
  dsimp only
  rw [cellBoundary_odd_at f hf hneg Q (R Q) F]
  split_ifs with h
  · rfl
  · rw [show cellBoundary Q (R Q) F = 0 from norm_eq_zero.mp (by simp [norm_cellBoundary_at,h]),hf]

theorem round_boundary_at {d p : ℕ} {s : ℝ} (hs : s ∈ Threshold) (R : Chain d (p+1) Circle) (F : Cube d p) :
    boundary (rounded s R) F = ∑ Q ∈ incident R F, roundAt s (cellBoundary Q (R Q) F) := by
  have hs0 : 0 ≤ s := by linarith [hs.1]
  have he : rounded s R = R.mapRange (roundAt s) (roundAt_zero hs0) := by
    ext Q; exact rounded_apply hs0 R Q
  rw [he,boundary_mapRange_at _ (roundAt_zero hs0) (roundAt_neg hs)]

theorem sum_rep_zero {ι : Type*} (I : Finset ι) (x : ι → Circle) (hx : ∑ i ∈ I, x i = 0)
    (hsmall : (∑ i ∈ I, ‖x i‖) < 1) : ∑ i ∈ I, rep (x i) = 0 := by
  let f := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
  have hf : f (∑ i ∈ I, rep (x i)) = 0 := by
    rw [map_sum]; change (∑ i ∈ I, ((rep (x i) : ℝ) : Circle)) = 0; simpa using hx
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp hf
  have he : (n:ℝ) = ∑ i ∈ I, rep (x i) := by simpa using hn
  have hnorm := norm_sum_le I (fun i => rep (x i))
  simp only [← he,rep_norm] at hnorm
  rw [Real.norm_eq_abs] at hnorm
  obtain ⟨hl,hr⟩ := abs_lt.mp (hnorm.trans_lt hsmall)
  have hnl : (-1:ℤ) < n := by exact_mod_cast hl
  have hnr : n < (1:ℤ) := by exact_mod_cast hr
  have hn0 : n = 0 := by omega
  simpa only [hn0,Int.cast_zero] using he.symm

/-- Pointwise bound used when the sum of incident norms is at least one. -/
theorem round_weight_bound {s : ℝ} (hs : s ∈ Threshold) (x : Circle) :
    |roundAt s x| ≤ 4 * ‖x‖ * (1-2*‖x‖) := by
  rw [← rep_norm,Real.norm_eq_abs]
  obtain ⟨hlo,hhi⟩ := hs
  obtain ⟨hxl,hxh⟩ := rep_mem x
  unfold roundAt
  dsimp only
  split_ifs with h₁ h₂
  · rw [abs_of_nonpos (by linarith : rep x ≤ 0),abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ (1/2:ℝ)+rep x by linarith) (show 0 ≤ -8*rep x-1 by linarith)]
  · rw [abs_of_nonneg (by linarith : 0 ≤ rep x),abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ (1/2:ℝ)-rep x by linarith) (show 0 ≤ 8*rep x-1 by linarith)]
  · have h : |rep x| ≤ 3/8 := abs_le.mpr ⟨by linarith,by linarith⟩
    nlinarith [mul_nonneg (abs_nonneg (rep x)) (show 0 ≤ 3/8-|rep x| by linarith)]

private theorem V_short_norm (x : Circle) : V ‖x‖ = ‖x‖*(1-‖x‖) := by
  have hx : ‖x‖ ≤ 1/2 := by simpa using AddCircle.norm_le_half_period (1 : ℝ) (x := x) (by norm_num)
  rw [V_of_nonneg (norm_nonneg _), ite_eq_left hx]

theorem round_sum_integrable {ι : Type*} (I : Finset ι) (x : ι → Circle) :
    IntervalIntegrable (fun s => ∑ i ∈ I, roundAt s (x i)) volume (1/8) (3/8) := by
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum I (fun i _ => roundAt_integrable (x i))

private theorem local_large {ι : Type*} (I : Finset ι) (x : ι → Circle) (hm : 1 ≤ ∑ i ∈ I, ‖x i‖) :
    (∫ s in (1/8 : ℝ)..(3/8), |∑ i ∈ I, roundAt s (x i)|) ≤
      4*((∑ i ∈ I, V ‖x i‖)/2 - V ((∑ i ∈ I, ‖x i‖)/2)) := by
  let K := ∑ i ∈ I, 4 * ‖x i‖ * (1-2*‖x i‖)
  have H : (∫ s in (1/8 : ℝ)..(3/8), |∑ i ∈ I, roundAt s (x i)|) ≤ ∫ _ in (1/8 : ℝ)..(3/8), K := by
    apply intervalIntegral.integral_mono_on (by norm_num) (round_sum_integrable I x).abs intervalIntegrable_const
    intro s hs
    have h₁ := norm_sum_le I (fun i => roundAt s (x i))
    simp only [Real.norm_eq_abs] at h₁
    exact h₁.trans (Finset.sum_le_sum (fun i _ => round_weight_bound hs (x i)))
  rw [intervalIntegral.integral_const] at H
  have hV : V ((∑ i ∈ I, ‖x i‖)/2) = 1/4 := by
    rw [V_of_nonneg (by linarith)]
    split_ifs with h
    · rw [show (∑ i ∈ I, ‖x i‖)/2 = 1/2 by linarith]; norm_num
    · rfl
  have hK : K = 8*(∑ i ∈ I, V ‖x i‖) - 4*∑ i ∈ I, ‖x i‖ := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _; rw [V_short_norm]; ring
  have hmass : (∑ i ∈ I, ‖x i‖)/2 ≤ ∑ i ∈ I, V ‖x i‖ := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    rw [V_short_norm]
    have hi : ‖x i‖ ≤ 1/2 := by simpa using AddCircle.norm_le_half_period (1 : ℝ) (x := x i) (by norm_num)
    nlinarith [mul_nonneg (norm_nonneg (x i)) (sub_nonneg.mpr hi)]
  rw [hV]; rw [hK] at H; simp only [smul_eq_mul] at H; linarith

private theorem local_small {ι : Type*} (I : Finset ι) (x : ι → Circle)
    (hz : ∑ i ∈ I, x i = 0) (hm : (∑ i ∈ I, ‖x i‖) < 1) :
    (∫ s in (1/8 : ℝ)..(3/8), |∑ i ∈ I, roundAt s (x i)|) ≤
      4*((∑ i ∈ I, V ‖x i‖)/2 - V ((∑ i ∈ I, ‖x i‖)/2)) := by
  let P := fun i => max (rep (x i)) 0
  let N := fun i => max (-rep (x i)) 0
  let p := fun i => (P i : Circle)
  let n := fun i => (N i : Circle)
  let r := (∑ i ∈ I, ‖x i‖)/2
  have hsign i : (p i = x i ∧ n i = 0) ∨ (p i = 0 ∧ n i = -x i) := by
    by_cases h : 0 ≤ rep (x i)
    · left; simp [p,n,P,N,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    · right
      have h' : rep (x i) ≤ 0 := le_of_not_ge h
      simp [p,n,P,N,max_eq_right h',max_eq_left (neg_nonneg.mpr h')]
  have hpN : (∑ i ∈ I, P i) - (∑ i ∈ I, N i) = 0 := by
    rw [← Finset.sum_sub_distrib,← sum_rep_zero I x hz hm]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [P,N]; grind
  have hpn : (∑ i ∈ I, P i) + (∑ i ∈ I, N i) = 2*r := by
    rw [← Finset.sum_add_distrib,show 2*r = ∑ i ∈ I, ‖x i‖ by dsimp [r]; ring]
    apply Finset.sum_congr rfl
    intro i _; rw [← rep_norm,Real.norm_eq_abs]; dsimp [P,N]; grind
  have hp : ∑ i ∈ I, p i = (r : Circle) := by
    change (∑ i ∈ I, (QuotientAddGroup.mk' _ : ℝ →+ Circle) (P i)) = _
    rw [← map_sum,show (∑ i ∈ I, P i) = r by linarith]; rfl
  have hn : ∑ i ∈ I, n i = (r : Circle) := by
    change (∑ i ∈ I, (QuotientAddGroup.mk' _ : ℝ →+ Circle) (N i)) = _
    rw [← map_sum,show (∑ i ∈ I, N i) = r by linarith]; rfl
  have hr : ‖(r : Circle)‖ = r := by
    have hr0 : 0 ≤ r := by dsimp [r]; positivity
    rw [AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num) |>.mpr (by
      rw [abs_of_nonneg hr0,abs_one]; dsimp [r]; linarith),abs_of_nonneg hr0]
  let D := fun (y : ι → Circle) s => |(∑ i ∈ I, roundAt s (y i))-roundAt s (r : Circle)|
  have hD y : IntervalIntegrable (D y) volume (1/8) (3/8) :=
    ((round_sum_integrable I y).sub (roundAt_integrable _)).abs
  have H : (∫ s in (1/8 : ℝ)..(3/8), |∑ i ∈ I, roundAt s (x i)|) ≤
      ∫ s in (1/8 : ℝ)..(3/8), D p s + D n s := by
    apply intervalIntegral.integral_mono_on (by norm_num) (round_sum_integrable I x).abs ((hD p).add (hD n))
    intro s hs
    have h₀ := roundAt_zero (show 0 ≤ s by linarith [hs.1])
    have he : (∑ i ∈ I, roundAt s (x i)) =
        (∑ i ∈ I, roundAt s (p i)) - ∑ i ∈ I, roundAt s (n i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rcases hsign i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁,h₂,h₀,roundAt_neg hs]
    rw [he]
    dsimp [D]
    convert abs_sub_le (∑ i ∈ I, roundAt s (p i)) (roundAt s (r : Circle))
      (∑ i ∈ I, roundAt s (n i)) using 1
    rw [abs_sub_comm (roundAt s _)]
  rw [intervalIntegral.integral_add (hD p) (hD n)] at H
  have hP := rounding_sum I p
  have hN := rounding_sum I n
  rw [hp,hr] at hP
  rw [hn,hr] at hN
  have hv : (∑ i ∈ I, V ‖p i‖) + (∑ i ∈ I, V ‖n i‖) = ∑ i ∈ I, V ‖x i‖ := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases hsign i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁,h₂]
  change (∫ s in (1/8 : ℝ)..(3/8), D p s) ≤ _ at hP
  change (∫ s in (1/8 : ℝ)..(3/8), D n s) ≤ _ at hN
  change _ ≤ 4*((∑ i ∈ I, V ‖x i‖)/2 - V r)
  linarith

theorem round_boundary_face {d k : ℕ} (R : Chain d (k+1) Circle) (hb : boundary R = 0) (F : Cube d k) :
    (∫ s in (1/8 : ℝ)..(3/8), |boundary (rounded s R) F|) ≤ 4 * beta R F := by
  let I := incident R F
  let x := fun Q => cellBoundary Q (R Q) F
  have hz : ∑ Q ∈ I, x Q = 0 := (boundary_at R F).symm.trans (DFunLike.congr_fun hb F)
  have hx (Q) (hQ : Q ∈ I) : ‖x Q‖ = ‖R Q‖ :=
    (norm_cellBoundary_at _ _ _).trans (ite_eq_left (Finset.mem_filter.mp hQ).2)
  have hI : (∫ s in (1/8 : ℝ)..(3/8), |boundary (rounded s R) F|) =
      ∫ s in (1/8 : ℝ)..(3/8), |∑ Q ∈ I, roundAt s (x Q)| := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by norm_num)] at hs
    exact congrArg abs (round_boundary_at hs R F)
  rw [hI]
  have H := if h : 1 ≤ ∑ Q ∈ I, ‖x Q‖ then local_large I x h else local_small I x hz (lt_of_not_ge h)
  rw [Finset.sum_congr rfl hx,Finset.sum_congr rfl (fun Q hQ => congrArg V (hx Q hQ))] at H
  exact H

theorem round_boundary_mass {d k : ℕ} {mesh : ℝ} (hm : 0 < mesh)
    (R : Chain d (k+1) Circle) (hb : boundary R = 0) :
    (∫ s in (1/8 : ℝ)..(3/8), mass mesh (boundary (rounded s R))) ≤ 4 * branching mesh R := by
  let g := fun (F : Cube d k) s => |∑ Q ∈ incident R F, roundAt s (cellBoundary Q (R Q) F)|
  have hg F : IntervalIntegrable (g F) volume (1/8) (3/8) := (round_sum_integrable _ _).abs
  have hsum s (hs : s ∈ Threshold) :
      mass mesh (boundary (rounded s R)) = mesh^k * ∑ F ∈ allFaces R, g F s := by
    rw [mass_eq]; congr 1
    have hsup : (boundary (rounded s R)).support ⊆ allFaces R := by
      intro F hF
      by_contra h
      have hI : incident R F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro Q hQ
        exact h (Finset.mem_biUnion.mpr ⟨Q,(Finset.mem_filter.mp hQ).1,(Finset.mem_filter.mp hQ).2⟩))
      apply Finsupp.mem_support_iff.mp hF
      rw [round_boundary_at hs,hI,Finset.sum_empty]
    rw [l1,Finsupp.sum_of_support_subset _ hsup _ (by simp)]
    apply Finset.sum_congr rfl
    intro F _; exact congrArg abs (round_boundary_at hs R F)
  have H : (∫ s in (1/8 : ℝ)..(3/8), mass mesh (boundary (rounded s R))) =
      mesh^k * ∑ F ∈ allFaces R, ∫ s in (1/8 : ℝ)..(3/8), g F s := by
    rw [← intervalIntegral.integral_finsetSum (f := g) (fun F _ => hg F),← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by norm_num)] at hs
    exact hsum s hs
  have hface F : (∫ s in (1/8 : ℝ)..(3/8), g F s) ≤ 4 * beta R F := by
    apply le_trans (le_of_eq ?_) (round_boundary_face R hb F)
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by norm_num)] at hs
    exact congrArg abs (round_boundary_at hs R F).symm
  rw [H,branching,← mul_assoc,mul_comm 4, mul_assoc,Finset.mul_sum (allFaces R) _ 4]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F _ => hface F)) (pow_nonneg hm.le _)

theorem lemma3_3 : Challenge.lemma3_3 := by
  intro d k mesh hm R hb
  constructor
  · intro F
    linarith [round_boundary_face R hb F]
  · linarith [round_boundary_mass hm R hb]

theorem roundReal_boundary_bound :
  ∀ (d k j : ℕ) (R : Chain d (k+1) ℝ), (∃ T : Chain d k ℤ, boundary R = castInt T) →
    (∀ Q, |R Q| ≤ 1/2) →
    (∫ s in (1/8 : ℝ)..(3/8), FIFN.mass (2^j) (boundary (roundReal s R))) ≤
      4 * branching (2^j) R := by
  intro d k j R hb hr
  simpa only [roundReal,branching_modOne_short hr] using
    round_boundary_mass (mesh := 2^j) (by positivity) (modOne R) (modOne_cycle hb)

end FIFN
