module

public import FIFN.Proofs.Cubical.LocalRounding
public import FIFN.Proofs.Cubical.Coarsening

/-! # Fibres of the dyadic coarsening and the rounding commutator -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
open Set MeasureTheory
namespace FIFN

def coarseTargets {d p : ℕ} {G : Type*} [Zero G] (δ : Shift d) (R : Chain d p G) :=
  R.support.image (coarseCube δ)

def coarseFiber {d p : ℕ} (δ : Shift d) (U : Finset (Cube d p)) (P : Cube d p) :=
  U.filter (fun Q => survives δ Q ∧ coarseCube δ Q = P)

theorem coarsen_coeff_over {d p : ℕ} {G : Type*} [AddCommGroup G] (δ : Shift d) (R : Chain d p G)
    {U : Finset (Cube d p)} (hU : R.support ⊆ U) (P : Cube d p) :
    coarsen δ R P = ∑ Q ∈ coarseFiber δ U P, R Q := by
  rw [coarsen,Finsupp.sum_apply,Finsupp.sum_of_support_subset _ hU _ (by
    intro Q _; by_cases h : survives δ Q <;> simp [h]),coarseFiber,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro Q _
  by_cases h : survives δ Q <;> simp [h,Finsupp.single_apply]

theorem support_coarsen {d p : ℕ} {G : Type*} [AddCommGroup G] (δ : Shift d) (R : Chain d p G) :
    (coarsen δ R).support ⊆ coarseTargets δ R := by
  intro P hP
  by_contra h
  apply Finsupp.mem_support_iff.mp hP
  rw [coarsen_coeff_over δ R (Finset.Subset.refl _) P]
  apply Finset.sum_eq_zero
  intro Q hQ
  obtain ⟨hQ,_,he⟩ := Finset.mem_filter.mp hQ
  exact False.elim (h (Finset.mem_image.mpr ⟨Q,hQ,he⟩))

theorem roundReal_support {d p : ℕ} (s : ℝ) (R : Chain d p ℝ) :
    (roundReal s R).support ⊆ R.support := by
  apply Finset.Subset.trans (s₂ := (modOne R).support)
  · exact Finsupp.support_mapRange (hf := by simp)
  · exact Finsupp.support_mapRange (hf := by simp)

theorem sum_fibres {d p : ℕ} {G : Type*} [Zero G] (δ : Shift d) (R : Chain d p G)
    (w : Cube d p → ℝ) :
    (∑ P ∈ coarseTargets δ R, ∑ Q ∈ coarseFiber δ R.support P, w Q) =
      ∑ Q ∈ R.support, if survives δ Q then w Q else 0 := by
  simp only [coarseFiber,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro Q hQ
  by_cases hs : survives δ Q
  · simp [hs,coarseTargets,Finset.mem_image_of_mem _ hQ]
  · simp [hs]

theorem commutator_fibre {d p : ℕ} {s : ℝ} (hs : 0 ≤ s) (δ : Shift d) (R : Chain d p ℝ) (P : Cube d p) :
    (coarsen δ (roundReal s R) - roundReal s (coarsen δ R)) P =
      (∑ Q ∈ coarseFiber δ R.support P, roundAt s (R Q : Circle)) -
        roundAt s (∑ Q ∈ coarseFiber δ R.support P, (R Q : Circle)) := by
  rw [Finsupp.sub_apply,coarsen_coeff_over δ (roundReal s R) (roundReal_support s R) P]
  simp only [roundReal,rounded_apply hs,modOne_apply,coarsen_coeff_over δ R (Finset.Subset.refl _) P]
  congr 2
  exact map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _

/-- The mean image weight is obtained by applying the single-cube volume identity to each
coefficient weight before summing over the support. -/
theorem average_imageWeight {d p : ℕ} (hd : p ≤ d) (mesh : ℝ) (R : Chain d p ℝ) :
    average (fun δ => imageWeight mesh δ R) = weightedMass W mesh R := by
  unfold average imageWeight weightedMass Finsupp.sum
  rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Q _
  have cell (δ : Shift d) : (if survives δ Q then (2*mesh)^p * W (R Q) else 0) =
      mass (2*mesh) (coarsen δ (Finsupp.single Q (1 : ℝ))) * W (R Q) := by
    by_cases hs : survives δ Q <;> simp [hs, mass_eq]
  simp_rw [cell]
  rw [← Finset.sum_mul, mul_div_right_comm]
  exact congrArg (· * W (R Q)) (average_cube_mass hd Q mesh)

theorem rounding_commutator_bound :
  ∀ (d k j : ℕ) (δ : Shift d) (R : Chain d (k+1) ℝ),
    (∫ s in (1/8 : ℝ)..(3/8),
      FIFN.mass (2^(j+1)) (coarsen δ (roundReal s R) - roundReal s (coarsen δ R))) ≤
    8 * (imageWeight (2^j) δ R - weightedMass W (2^(j+1)) (coarsen δ R)) := by
  intro d k j δ R
  let U := coarseTargets δ R
  let I := coarseFiber δ R.support
  let g := fun (P : Cube d (k+1)) s =>
    |(∑ Q ∈ I P, roundAt s (R Q : Circle)) - roundAt s (∑ Q ∈ I P, (R Q : Circle))|
  let m : ℝ := (2^(j+1) : ℝ)^(k+1)
  have hg P : IntervalIntegrable (g P) volume (1/8) (3/8) :=
    ((round_sum_integrable (I P) _).sub (roundAt_integrable _)).abs
  have hm s (hs : 0 ≤ s) :
      mass (2^(j+1)) (coarsen δ (roundReal s R) - roundReal s (coarsen δ R)) =
        m * ∑ P ∈ U, g P s := by
    have h₁ : (coarsen δ (roundReal s R)).support ⊆ U :=
      (support_coarsen _ _).trans (Finset.image_subset_image (roundReal_support _ _))
    have h₂ : (roundReal s (coarsen δ R)).support ⊆ U := (roundReal_support _ _).trans (support_coarsen _ _)
    have hsup := Finsupp.support_sub.trans (Finset.union_subset h₁ h₂)
    rw [mass_eq,l1,Finsupp.sum_of_support_subset _ hsup _ (by simp)]
    congr 1
    apply Finset.sum_congr rfl
    intro P _; exact congrArg abs (commutator_fibre hs δ R P)
  have hIntegral :
      (∫ s in (1/8 : ℝ)..(3/8), mass (2^(j+1)) (coarsen δ (roundReal s R)-roundReal s (coarsen δ R))) =
        m * ∑ P ∈ U, ∫ s in (1/8 : ℝ)..(3/8), g P s := by
    rw [← intervalIntegral.integral_finsetSum (f := g) (fun P _ => hg P),← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by norm_num)] at hs
    exact hm s (by linarith [hs.1])
  have hf P : (∫ s in (1/8 : ℝ)..(3/8), g P s) ≤
      8*((∑ Q ∈ I P, W (R Q))-W (coarsen δ R P)) := by
    have h := rounding_sum (I P) (fun Q => (R Q : Circle))
    have he : (coarsen δ R P : Circle) = ∑ Q ∈ I P, (R Q : Circle) := by
      rw [coarsen_coeff_over δ R (Finset.Subset.refl _) P]
      exact map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _
    simp only [W, he]
    change (∫ s in (1/8 : ℝ)..(3/8), g P s) ≤ _ at h
    have hnonneg : 0 ≤ ∫ s in (1/8 : ℝ)..(3/8), g P s :=
      intervalIntegral.integral_nonneg (by norm_num) (fun s _ => abs_nonneg _)
    linarith
  have H := Finset.sum_le_sum (s := U) (fun P _ => hf P)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,sum_fibres] at H
  have h₁ : imageWeight (2^j) δ R = m * ∑ Q ∈ R.support, if survives δ Q then W (R Q) else 0 := by
    rw [Finset.mul_sum]
    unfold imageWeight Finsupp.sum
    apply Finset.sum_congr rfl
    intro Q _
    by_cases h : survives δ Q <;> simp [h,m,pow_succ']
  have h₂ : weightedMass W (2^(j+1)) (coarsen δ R) = m * ∑ P ∈ U, W (coarsen δ R P) := by
    rw [weightedMass,Finsupp.sum_of_support_subset _ (support_coarsen δ R) _ (by simp [W])]
  rw [hIntegral,h₁,h₂]
  calc
    _ ≤ m * _ := mul_le_mul_of_nonneg_left H (by dsimp [m]; positivity)
    _ = _ := by ring

end FIFN
