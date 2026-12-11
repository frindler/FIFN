module

public import FIFN.Proofs.Young.Clamp
public import FIFN.Proofs.Young.Slicing
public import FIFN.Proofs.Young.Replacement

/-! # Lower density and existence of a stopping box

A sparse outer ball admits a cheap replacement on an intermediate slice.
The comparison then forces sparsity in the inner ball. Iterating down to
an occupied cube rules this out. A finite nonzero cycle therefore cannot
satisfy the small-error comparisons at every scale. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d k : ℕ}

/-- A radius-r truncation lies in a box of side 2r, including the upper
endpoints of its active intervals. -/
theorem fits_inBall (x : Fin d → ℤ) (r : ℕ) (A : Chain d k (ZMod 2)) :
    fits (fun a => x a - r) (2*r) (inBall x r A) := by
  intro Q hQ
  rw [inBall, Finsupp.support_filter, Finset.mem_filter] at hQ
  obtain ⟨hb,ht⟩ := (entryRadius_le_iff x Q r).mp hQ.2
  constructor
  · intro a
    have := hb a
    dsimp
    omega
  · intro i
    have := ht i
    dsimp
    omega

theorem support_inBall_subset {G : Type*} [AddCommGroup G] (x : Fin d → ℤ)
    (r : ℕ) (A : Chain d k G) : (inBall x r A).support ⊆ A.support := by
  rw [inBall, Finsupp.support_filter]
  exact Finset.filter_subset _ _

/-- Input comparison on the very truncations used in the slicing estimate.
It also applies when no stopping scale has yet been found. -/
theorem compare_input_ball {A F : Chain d (k+1) (ZMod 2)} {ε : ℝ}
    (x : Fin d → ℤ) {r : ℕ} (hr : 0 < r) (hs : ¬ goodScale A ε (2*r))
    (hb : boundary F = boundary (inBall x r A)) :
    ((inBall x r A).support.card : ℝ) ≤ F.support.card + ε * ((2*r : ℕ) : ℝ)^(k+1) :=
  compare_small_box (by omega) hs (support_inBall_subset x r A) (fits_inBall x r A) hb

/-- The error term in the second comparison is bounded by the input mass
in the same ball, with no restriction on the radius. -/
theorem Stop.compare_ball {A D F : Chain d (k+1) (ZMod 2)} {ε : ℝ}
    {y : Fin d → ℤ} {R : ℕ} (h : Stop A ε y R D)
    (x : Fin d → ℤ) (r : ℕ) (hb : boundary F = boundary (inBall x r D)) :
    ((inBall x r D).support.card : ℝ) ≤ F.support.card + 2 * ((inBall x r A).support.card : ℝ) := by
  have hs : A.support ∩ (inBall x r D).support ⊆ (inBall x r A).support := by
    simp only [inBall, Finsupp.support_filter]
    intro Q hQ
    obtain ⟨ha,hd⟩ := Finset.mem_inter.mp hQ
    exact Finset.mem_filter.mpr ⟨ha,(Finset.mem_filter.mp hd).2⟩
  exact (h.compare_any (support_inBall_subset x r D) hb).trans
    (by gcongr)

/-- The ratio between the spatial radius and the dyadic mesh in the density
induction. The cycle dimension is k+1. -/
def radiusFactor (d k : ℕ) : ℕ := 16 * 2^d * (k+1) * 2^(k+1)

theorem radiusFactor_pos (d k : ℕ) : 0 < radiusFactor d k := by
  unfold radiusFactor
  positivity

/-- Any smaller positive gain threshold works as well. -/
def stopThreshold (d k : ℕ) : ℝ :=
  1 / (4 * (4 * (radiusFactor d k : ℝ))^(k+1))

theorem stopThreshold_pos (d k : ℕ) : 0 < stopThreshold d k := by
  have := radiusFactor_pos d k
  unfold stopThreshold
  positivity

def densityConstant (d k : ℕ) : ℝ :=
  1 / (2 * (2 * (radiusFactor d k : ℝ))^(k+1))

theorem densityConstant_pos (d k : ℕ) : 0 < densityConstant d k := by
  have := radiusFactor_pos d k
  unfold densityConstant
  positivity

variable {A : Chain d (k+1) (ZMod 2)} {Q : Cube d (k+1)} {ε : ℝ}

theorem inBall_mono {p : ℕ} {G : Type*} [AddCommGroup G] (x : Fin d → ℤ)
    {s t : ℕ} (hst : s ≤ t) (B : Chain d p G) :
    (inBall x s B).support ⊆ (inBall x t B).support := by
  simp only [inBall, Finsupp.support_filter]
  intro P hp
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hm,he.trans hst⟩

private theorem one_le_ball (hq : Q ∈ A.support) {r : ℕ} (hr : 0 < r) :
    (1 : ℝ) ≤ (inBall Q.base r A).support.card := by
  have he : entryRadius Q.base Q ≤ r := by
    rw [entryRadius_le_iff]
    constructor
    · intro a
      omega
    · intro i
      omega
  have hm : Q ∈ (inBall Q.base r A).support :=
    Finset.mem_filter.mpr ⟨hq,he⟩
  exact_mod_cast (show 1 ≤ (inBall Q.base r A).support.card from
    Finset.card_pos.mpr ⟨Q,hm⟩)

/-- Local comparison with arbitrary same-boundary competitors, through radius r. -/
def Compares (A : Chain d (k+1) (ZMod 2)) (x : Fin d → ℤ) (r : ℕ) (ε : ℝ) : Prop :=
  ∀ t : ℕ, 0 < t → t ≤ r → ∀ F : Chain d (k+1) (ZMod 2),
    boundary F = boundary (inBall x t A) →
      ((inBall x t A).support.card : ℝ) ≤ F.support.card + ε * (2 * (t : ℝ))^(k+1)

theorem Compares.mono {x : Fin d → ℤ} {s r : ℕ} (h : Compares A x r ε) (hs : s ≤ r) :
    Compares A x s ε :=
  fun t ht ht' => h t ht (ht'.trans hs)

/-- At radius M h, slicing costs at most 2p times the outer mass divided
by M h. At mesh 2h the prism then costs strictly less than h^p / 4. -/
private theorem slice_cost {h b m : ℝ}
    (hs : (radiusFactor d k : ℝ) * h * b ≤ 2 * ((k : ℝ)+1) * m)
    (hm : 2 * m < (2*h)^(k+1)) :
    2 * (2:ℝ)^d * (2*h) * b < h^(k+1) / 4 := by
  unfold radiusFactor at hs
  push_cast at hs
  rw [mul_pow] at hm
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4 * ((k:ℝ)+1) * 2^(k+1) by positivity)
  linarith only [hs, mul_lt_mul_of_pos_left hm (show 0 < (k:ℝ)+1 by positivity)]

private theorem comparison_cost (he : ε ≤ stopThreshold d k) {t h : ℕ}
    (ht : t ≤ 2 * (radiusFactor d k * h)) :
    ε * (2 * (t:ℝ))^(k+1) ≤ (h:ℝ)^(k+1) / 4 := by
  have hm := radiusFactor_pos d k
  have hle : 2 * (t:ℝ) ≤ 4 * (radiusFactor d k : ℝ) * h := by
    have ht' : (t:ℝ) ≤ 2 * ((radiusFactor d k : ℝ) * h) := by exact_mod_cast ht
    linarith
  calc
    _ ≤ stopThreshold d k * (2 * (t:ℝ))^(k+1) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ stopThreshold d k * (4 * (radiusFactor d k : ℝ) * h)^(k+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle _) (stopThreshold_pos d k).le
    _ = _ := by
      rw [stopThreshold, mul_pow (4 * (radiusFactor d k : ℝ))]
      field_simp

/-- If the outer ball is sparse, a slice between the two radii has a
replacement costing less than a quarter of the inner mesh volume. -/
theorem sparse_slice (hd : k+1 ≤ d) (ha : boundary A = 0) (x : Fin d → ℤ) (n : ℕ)
    (hm : 2 * ((inBall x (2 * (radiusFactor d k * 2^n)) A).support.card : ℝ) <
      (2 * (2:ℝ)^n)^(k+1)) :
    ∃ t ∈ Finset.Icc (radiusFactor d k * 2^n) (2 * (radiusFactor d k * 2^n)),
      ∃ F : Chain d (k+1) (ZMod 2), boundary F = boundary (inBall x t A) ∧
        (F.support.card : ℝ) < ((2:ℝ)^n)^(k+1) / 4 := by
  let r := radiusFactor d k * 2^n
  obtain ⟨t,ht,hb⟩ := exists_slice x (show r ≤ 2*r by omega) A ha
  have hc := Finset.card_le_card (inBall_mono x (Finset.mem_Icc.mp ht).2 A)
  have hsmall : 2 * ((inBall x t A).support.card : ℝ) < ((2:ℝ)^(n+1))^(k+1) := by
    rw [pow_succ' (2:ℝ) n]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by norm_num)) hm
  obtain ⟨F,hf,hcost⟩ := small_replacement hd (inBall x t A) (n+1) hsmall
  refine ⟨t,ht,F,hf,?_⟩
  rw [pow_succ'] at hcost
  apply hcost.trans_lt
  apply slice_cost _ hm
  have hs := (Nat.mul_le_mul_right (boundary (inBall x t A)).support.card
    (show r ≤ 2*r+1-r by omega)).trans hb
  exact_mod_cast hs

/-- At radius M·2^n the mass is at least half the volume of a mesh cell
of side 2^n. In the induction step, the prism and comparison error would
each consume at most half of the preceding lower bound. -/
theorem density_dyadic (hd : k+1 ≤ d) (ha : boundary A = 0) (hq : Q ∈ A.support)
    (he : ε ≤ stopThreshold d k) (n : ℕ)
    (hc : Compares A Q.base (radiusFactor d k * 2^n) ε) :
    ((2:ℝ)^n)^(k+1) ≤ 2 * ((inBall Q.base (radiusFactor d k * 2^n) A).support.card : ℝ) := by
  have hp := radiusFactor_pos d k
  induction n with
  | zero =>
    simp only [pow_zero, mul_one, one_pow]
    linarith [one_le_ball hq hp]
  | succ n ih =>
    rw [pow_succ' (2:ℕ), mul_left_comm (radiusFactor d k)] at hc ⊢
    rw [pow_succ' (2:ℝ)]
    by_contra! hm
    obtain ⟨t,ht,F,hf,hcost⟩ := sparse_slice hd ha Q.base n hm
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp ht
    have hprev := ih (hc.mono (by omega))
    have hsub : ((inBall Q.base (radiusFactor d k * 2^n) A).support.card : ℝ) ≤
        (inBall Q.base t A).support.card :=
      Nat.cast_le.mpr (Finset.card_le_card (inBall_mono _ hl _))
    have htpos := lt_of_lt_of_le (by positivity) hl
    have herr := comparison_cost he hu
    push_cast at herr
    linarith only [hprev,hsub,hcost,hc t htpos hu F hf,herr]

/-- Lower density at every positive integer radius where the comparisons
hold through that radius. This version also applies to later local arguments. -/
theorem density_lower (ha : boundary A = 0) (hq : Q ∈ A.support)
    (he : ε ≤ stopThreshold d k) {r : ℕ} (hr : 0 < r) (hc : Compares A Q.base r ε) :
    densityConstant d k * (r:ℝ)^(k+1) ≤ (inBall Q.base r A).support.card := by
  have hd : k+1 ≤ d := by
    simpa using Fintype.card_le_of_injective Q.dir Q.dir.injective
  have hp := radiusFactor_pos d k
  have hp' : 0 < (radiusFactor d k : ℝ) := by exact_mod_cast hp
  suffices ∃ n : ℕ, (r:ℝ) ≤ 2 * (radiusFactor d k : ℝ) * 2^n ∧
      ((2:ℝ)^n)^(k+1) ≤ 2 * ((inBall Q.base r A).support.card : ℝ) by
    obtain ⟨n,hl,hm⟩ := this
    calc
      _ ≤ densityConstant d k * (2 * (radiusFactor d k : ℝ) * 2^n)^(k+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl _) (densityConstant_pos d k).le
      _ = ((2:ℝ)^n)^(k+1) / 2 := by
        rw [densityConstant, mul_pow (2 * (radiusFactor d k : ℝ))]
        field_simp
      _ ≤ _ := by linarith
  by_cases hs : r < radiusFactor d k
  · have h : (r:ℝ) < radiusFactor d k := by exact_mod_cast hs
    refine ⟨0, ?_, ?_⟩
    · rw [pow_zero, mul_one]
      linarith
    · rw [pow_zero, one_pow]
      linarith [one_le_ball hq hr]
  have hle : 1 ≤ (r:ℝ) / radiusFactor d k := by
    rw [le_div_iff₀ hp', one_mul]
    exact_mod_cast le_of_not_gt hs
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near hle one_lt_two
  rw [le_div_iff₀ hp', mul_comm] at hl
  rw [div_lt_iff₀ hp', pow_succ] at hu
  have hn : radiusFactor d k * 2^n ≤ r := by exact_mod_cast hl
  refine ⟨n, by linarith, (density_dyadic hd ha hq he n (hc.mono hn)).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Finset.card_le_card (inBall_mono _ hn _))) (by norm_num)

/-- If no box has stopped by side 2r, the input obeys all the comparisons
through radius r. -/
theorem compares_of_no_stop {r : ℕ} (x : Fin d → ℤ)
    (h : ∀ s ≤ 2*r, ¬ goodScale A ε s) : Compares A x r ε := by
  intro t ht htr F hb
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    compare_input_ball x ht (h (2*t) (by omega)) hb

/-- At any occupied lower corner the density bound holds strictly below
the stopping side length. -/
theorem Stop.input_density {x : Fin d → ℤ} {R : ℕ} {D : Chain d (k+1) (ZMod 2)}
    (h : Stop A ε x R D) (ha : boundary A = 0) (hq : Q ∈ A.support)
    (he : ε ≤ stopThreshold d k) {r : ℕ} (hr : 0 < r) (hs : 2*r < R) :
    densityConstant d k * (r:ℝ)^(k+1) ≤ (inBall Q.base r A).support.card :=
  density_lower ha hq he hr (compares_of_no_stop _ fun s hle hg =>
    (not_le_of_gt (lt_of_le_of_lt hle hs)) (h.least s hg))

/-- A quantitative upper bound for the first admissible side length. -/
theorem exists_goodScale_le (ha : boundary A = 0) (hn : A ≠ 0)
    (he : ε ≤ stopThreshold d k) {r : ℕ} (hr : 0 < r)
    (hm : (A.support.card : ℝ) < densityConstant d k * (r:ℝ)^(k+1)) :
    ∃ R ≤ 2*r, goodScale A ε R := by
  by_contra! h
  obtain ⟨Q,hq⟩ := Finsupp.support_nonempty_iff.mpr hn
  have hl := density_lower ha hq he hr (compares_of_no_stop Q.base h)
  exact (not_le_of_gt hm) (hl.trans
    (Nat.cast_le.mpr (Finset.card_le_card (support_inBall_subset Q.base r A))))

/-- Every finite nonzero mod-two cycle has an admissible scale for every
threshold up to the dimensional constant. -/
theorem exists_goodScale (ha : boundary A = 0) (hn : A ≠ 0)
    (he : ε ≤ stopThreshold d k) : ∃ R, goodScale A ε R := by
  have hc := densityConstant_pos d k
  obtain ⟨r,hr⟩ := exists_nat_gt ((A.support.card : ℝ) / densityConstant d k)
  have hr' : 0 < r := by exact_mod_cast (show (0:ℝ) < r from lt_of_le_of_lt (by positivity) hr)
  have hone : (1:ℝ) ≤ r := by exact_mod_cast hr'
  have hp : (r:ℝ) ≤ (r:ℝ)^(k+1) := by
    simpa using pow_le_pow_right₀ hone (show 1 ≤ k+1 by omega)
  rw [div_lt_iff₀ hc, mul_comm] at hr
  obtain ⟨R,_,hg⟩ := exists_goodScale_le ha hn he hr'
    (hr.trans_le (mul_le_mul_of_nonneg_left hp hc.le))
  exact ⟨R,hg⟩

/-- Existence of a least stopping box and a gain-maximizing cycle in it.
The threshold can be decreased to meet further dimensional requirements. -/
theorem exists_stopping_box (ha : boundary A = 0) (hn : A ≠ 0)
    (he : ε ≤ stopThreshold d k) : ∃ x R D, Stop A ε x R D :=
  exists_stop (exists_goodScale ha hn he)

/-- A single positive threshold works for all input cycles in fixed dimensions. -/
theorem uniform_stopping_boxes (d k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : Chain d (k+1) (ZMod 2), boundary A = 0 → A ≠ 0 →
      ∃ x R D, Stop A ε x R D :=
  ⟨stopThreshold d k, stopThreshold_pos d k, fun _ ha hn => exists_stopping_box ha hn le_rfl⟩

/-- Maximality gives exact comparison throughout a ball containing no input faces. -/
theorem Stop.compares_away {x z : Fin d → ℤ} {R r : ℕ} {D : Chain d (k+1) (ZMod 2)}
    (h : Stop A ε x R D) (hempty : inBall z r A = 0) : Compares D z r 0 := by
  intro t _ ht F hb
  have hsub := inBall_mono z ht A
  rw [hempty, Finsupp.support_zero] at hsub
  have hz := Finset.Subset.antisymm hsub (Finset.empty_subset _)
  simpa [hz] using h.compare_ball z t hb

/-- On a ball containing no input faces, maximality gives exact comparison
for the selected cycle. The same lower density proof applies at any radius. -/
theorem Stop.selected_density {x : Fin d → ℤ} {R : ℕ} {D : Chain d (k+1) (ZMod 2)}
    (h : Stop A ε x R D) (hq : Q ∈ D.support) {r : ℕ} (hr : 0 < r)
    (hempty : inBall Q.base r A = 0) :
    densityConstant d k * (r:ℝ)^(k+1) ≤ (inBall Q.base r D).support.card :=
  density_lower h.closed hq (stopThreshold_pos d k).le hr (h.compares_away hempty)

end FIFN.Young
