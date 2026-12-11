module

public import FIFN.Proofs.Cubical.LocalRounding

/-! # Non-branching lifts and the reduction to Young's order-two theorem -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

/-- Young's Theorem 1.2 at multiplier two, expressed with the subgroup of the circle. -/
def Intermediate.youngModTwo : Prop :=
  ∀ d k : ℕ, k ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ R : Chain d (k+1) Circle,
    boundary R = 0 → halfResidue R → Challenge.closedLift C R

theorem map_odd_nonBranching {d k : ℕ} {G H : Type*} [NormedAddCommGroup G] [NormedAddCommGroup H]
    {R : Chain d (k+1) G} (hb : boundary R = 0) (hn : nonBranching R) (f : G → H)
    (h₀ : f 0 = 0) (hf : ∀ x, f (-x) = -f x) : boundary (R.mapRange f h₀) = 0 := by
  ext F
  rw [boundary_mapRange_at f h₀ hf R F,Finsupp.zero_apply]
  have hz := (boundary_at R F).symm.trans (DFunLike.congr_fun hb F)
  rcases hn F with h | h
  · simp [Finset.card_eq_zero.mp h]
  · obtain ⟨Q,P,hQP,hF⟩ := Finset.card_eq_two.mp h
    simp only [hF,Finset.sum_pair hQP,Finsupp.zero_apply] at hz ⊢
    rw [add_eq_zero_iff_eq_neg.mp hz,hf,neg_add_cancel]

/-- On non-branching faces any odd map preserves the cycle equation. -/
theorem rounded_closed_nonBranching {d k : ℕ} {R : Chain d (k+1) Circle}
    (hb : boundary R = 0) (hn : nonBranching R) {s : ℝ} (hs : s ∈ Threshold) :
    boundary (rounded s R) = 0 := by
  have h₀ := roundAt_zero (show 0 ≤ s by linarith [hs.1])
  have he : rounded s R = R.mapRange (roundAt s) h₀ := by ext Q; exact rounded_apply (by linarith [hs.1]) R Q
  rw [he]; exact map_odd_nonBranching hb hn _ h₀ (roundAt_neg hs)

def orientableRep (x : Circle) : ℝ := if x = half then 0 else rep x

@[simp] theorem orientableRep_zero : orientableRep 0 = 0 := by simp [orientableRep]

theorem orientableRep_odd (x : Circle) : orientableRep (-x) = -orientableRep x := by
  by_cases h : x = half
  · simp [h,orientableRep,neg_half]
  have hn : -x ≠ half := by
    intro he
    have hh := congrArg Neg.neg he
    simp only [neg_neg,neg_half] at hh
    exact h hh
  have hm := rep_mem x
  have hl : -(1/2 : ℝ) < rep x := by
    refine lt_of_le_of_ne hm.1 ?_
    intro he
    apply h
    rw [← coe_rep x,← he]
    change -half = half
    exact neg_half
  have he : -x = ((-rep x : ℝ) : Circle) := by simp
  rw [orientableRep,ite_eq_right hn,orientableRep,ite_eq_right h,he,rep_coe ⟨by linarith [hm.2],by linarith⟩]

def nonBranchingRep {d p : ℕ} (R : Chain d p Circle) : Chain d p ℝ :=
  R.mapRange orientableRep orientableRep_zero

theorem mass_nonBranchingRep {d p : ℕ} (R : Chain d p Circle) :
    mass 1 (nonBranchingRep R) ≤ mass 1 R := by
  simp only [mass_eq,one_pow,one_mul,nonBranchingRep,l1_mapRange]
  apply Finsupp.sum_le_sum
  intro Q _
  by_cases h : R Q = half
  · simp [orientableRep,h]
  · simpa only [orientableRep,ite_eq_right h] using (rep_norm (R Q)).le

theorem nonBranching_halfLift {d k : ℕ} {R : Chain d (k+1) Circle} (hb : boundary R = 0)
    (hn : nonBranching R) :
    halfResidue (R - modOne (nonBranchingRep R)) ∧ boundary (nonBranchingRep R) = 0 ∧
    mass 1 (nonBranchingRep R) ≤ mass 1 R := by
  refine ⟨?_,map_odd_nonBranching hb hn _ _ orientableRep_odd,mass_nonBranchingRep R⟩
  intro Q
  change R Q - ((orientableRep (R Q) : ℝ) : Circle) = 0 ∨ _
  by_cases h : R Q = half
  · right; change R Q - ((orientableRep (R Q) : ℝ) : Circle) = half; simp [h,orientableRep]
  · left; simp [orientableRep,h]

theorem nonBranching_lift_without_half {d k : ℕ} {R : Chain d (k+1) Circle} (hb : boundary R = 0)
    (hn : nonBranching R) (hh : ∀ Q, R Q ≠ half) : Challenge.closedLift 1 R := by
  refine ⟨nonBranchingRep R,?_,(nonBranching_halfLift hb hn).2.1,by simpa using mass_nonBranchingRep R⟩
  ext Q
  change ((orientableRep (R Q) : ℝ) : Circle) = R Q
  simp [orientableRep,hh]

private theorem combine_half_lifts {d k : ℕ} {C A : ℝ} (hA : 0 ≤ A)
    {R : Chain d (k+1) Circle} (hb : boundary R = 0) {Z : Chain d (k+1) ℝ}
    (hh : halfResidue (R-modOne Z)) (hz : boundary Z = 0) (hm : mass 1 Z ≤ C*mass 1 R)
    (hy : ∀ Y : Chain d (k+1) Circle, boundary Y = 0 → halfResidue Y → Challenge.closedLift A Y) :
    Challenge.closedLift (C+A*(1+C)) R := by
  have hc : boundary (R-modOne Z) = 0 := by
    rw [boundary_sub,modOne,boundary_mapCoeff,hz,map_zero,hb,sub_zero]
  obtain ⟨X,hX,hbX,hmX⟩ := hy _ hc hh
  refine ⟨X+Z,by rw [map_add,hX,sub_add_cancel],by simp [hbX,hz],?_⟩
  have hs := mass_sub_le 1 (by norm_num) R (modOne Z)
  have hmod := mass_modOne_le 1 (by norm_num) Z
  have hY : mass 1 (R-modOne Z) ≤ (1+C)*mass 1 R := by linarith
  have hXZ : mass 1 (X+Z) ≤ mass 1 X + mass 1 Z := by simpa [mass_eq] using l1_add_le X Z
  calc
    _ ≤ A*((1+C)*mass 1 R) + C*mass 1 R := hXZ.trans (add_le_add (hmX.trans (mul_le_mul_of_nonneg_left hY hA)) hm)
    _ = _ := by ring

theorem nonBranching_of_young (hy : Intermediate.youngModTwo) : Challenge.proposition2_2 := by
  intro d k hd
  obtain ⟨A,hA,hy⟩ := hy d k hd
  refine ⟨1+A*(1+1),by positivity,?_⟩
  intro R hb hn
  obtain ⟨hh,hz,hm⟩ := nonBranching_halfLift hb hn
  exact combine_half_lifts hA.le hb hh hz (by simpa using hm) hy

theorem lifting_of_half_lifting (hh : Challenge.proposition3_1) (hy : Intermediate.youngModTwo) : Challenge.theorem1_5 := by
  intro d k hd
  obtain ⟨C,hC,hc⟩ := hh d k hd
  obtain ⟨A,hA,ha⟩ := hy d k hd
  refine ⟨C+A*(1+C),by positivity,?_⟩
  intro R hb
  obtain ⟨Z,hh,hz,hm⟩ := hc R hb
  exact combine_half_lifts hA.le hb hh hz hm ha

/-- The half-integral filling complementary to the lift in Proposition 3.1, with the terminal chain killed. -/
def Intermediate.halfIntegralFilling : Prop :=
  ∀ d k : ℕ, k ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ R : Chain d (k+1) ℝ,
    (∃ T : Chain d k ℤ, boundary R = castInt T) → ∃ S : Chain d (k+1) ℝ,
    boundary S = boundary R ∧ halfResidue (modOne S) ∧ mass 1 S ≤ C * mass 1 R

theorem half_lifting_of_filling (h : Intermediate.halfIntegralFilling) : Challenge.proposition3_1 := by
  intro d k hd
  obtain ⟨C,hC,h⟩ := h d k hd
  refine ⟨1+C,by linarith,?_⟩
  intro R hb
  let X := representativeChain R
  have hX : modOne X = R := modOne_representative R
  have hXm : mass 1 X = mass 1 R := mass_representative 1 R
  have hXb : modOne (boundary X) = 0 := by
    change mapCoeff _ (boundary X) = _
    rw [← boundary_mapCoeff]
    exact (congrArg boundary hX).trans hb
  obtain ⟨T,hT⟩ := (integral_iff_modOne_zero _).mpr hXb
  obtain ⟨S,hs,hh,hm⟩ := h X ⟨T,hT.symm⟩
  refine ⟨X-S,?_,by simp [hs],?_⟩
  · rw [map_sub,hX,sub_sub_cancel]; exact hh
  · rw [hXm] at hm
    linarith [mass_sub_le 1 (by norm_num) X S]

end FIFN
