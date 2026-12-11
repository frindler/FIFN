module

public import FIFN.Proofs.Cubical.Branching
public import Mathlib.Analysis.Convex.Mul

/-! # Scalar inequalities for the coarsening of two adjacent faces -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

theorem V_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : V a ≤ V b := by
  have hb := ha.trans hab
  simp only [V_of_nonneg ha, V_of_nonneg hb]
  split_ifs with h₁ h₂ h₃
  · nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 1-a-b by linarith)]
  · nlinarith [sq_nonneg (a-1/2)]
  · linarith
  · rfl

theorem V_le_quarter (a : ℝ) : V a ≤ 1/4 := by
  change (if |a| ≤ 1/2 then |a| * (1 - |a|) else 1/4) ≤ 1/4
  split_ifs <;> nlinarith [sq_nonneg (|a|-1/2)]

theorem V_plateau {a : ℝ} (h : 1/2 ≤ a) : V a = 1/4 := by
  simp only [V_of_nonneg (by linarith : 0 ≤ a)]
  split_ifs with h'
  · rw [le_antisymm h' h]; norm_num
  · rfl

/-- On the half-line, the weight is a constant minus the square of the
positive part of an affine function. -/
theorem V_concaveOn : ConcaveOn ℝ (Set.Ici 0) V := by
  have hs : Convex ℝ (Set.Ici (0 : ℝ)) := convex_Ici 0
  have hpos : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => max (1/2-t) 0) :=
    ((convexOn_const (1/2 : ℝ) hs).sub (concaveOn_id hs)).sup (convexOn_const 0 hs)
  have hsq := hpos.pow (fun _ _ => le_max_right _ _) 2
  apply ((concaveOn_const (1/4 : ℝ) hs).sub hsq).congr
  intro t ht
  change 1/4 - max (1/2-t) 0 ^ 2 = V t
  rw [V_of_nonneg ht]
  split_ifs with h
  · rw [max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith)]
    norm_num

/-- The quantitative estimate following Lemma 2.3, with constant one. -/
theorem V_add_defect_ge_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
    a*b ≤ V a + V b - V (a+b) := by
  wlog hab : a ≤ b generalizing a b
  · simpa [add_comm, mul_comm] using this hb ha (add_comm a b ▸ hs) (le_of_not_ge hab)
  have hA : a ≤ 1/2 := by linarith
  rw [V_of_nonneg ha, ite_eq_left hA]
  by_cases hB : 1/2 ≤ b
  · rw [V_plateau hB, V_plateau (by linarith : 1/2 ≤ a+b)]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hs)]
  rw [V_of_nonneg hb, ite_eq_left (le_of_not_ge hB), V_of_nonneg (add_nonneg ha hb)]
  split_ifs with hSum
  · nlinarith [mul_nonneg ha hb]
  · have hprod := mul_le_mul (show a+b-1/2 ≤ a by linarith)
        (show a+b-1/2 ≤ b by linarith) (show 0 ≤ a+b-1/2 by linarith) ha
    nlinarith

/-- The scalar inequality for the two fine faces meeting the collapsed cube in Proposition 3.6. -/
theorem V_merge {q a b : ℝ} (hq : 0 ≤ q) (ha : q ≤ a) (hb : q ≤ b) :
    V (a+b-q) + V q ≤ V a + V b := by
  have hseg : a ∈ segment ℝ q (a+b-q) := by
    rw [segment_eq_Icc (by linarith : q ≤ a+b-q)]
    exact ⟨ha, by linarith⟩
  obtain ⟨u, v, hu, hv, huv, hA⟩ := hseg
  change u*q + v*(a+b-q) = a at hA
  have hB : v*q + u*(a+b-q) = b := by linear_combination (a+b)*huv - hA
  have hend : a+b-q ∈ Set.Ici (0 : ℝ) := by change 0 ≤ a+b-q; linarith
  have h₁ := V_concaveOn.2 hq hend hu hv huv
  have h₂ := V_concaveOn.2 hq hend hv hu (add_comm u v ▸ huv)
  simp only [smul_eq_mul, hA, hB] at h₁ h₂
  calc
    _ = (u+v)*V (a+b-q) + (u+v)*V q := by rw [huv]; simp
    _ ≤ _ := by linarith

theorem V_subadd_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : V (a+b) ≤ V a + V b := by
  simpa using V_merge (le_refl (0:ℝ)) ha hb

theorem V_norm_add_le {G : Type*} [NormedAddCommGroup G] (a b : G) :
    V ‖a+b‖ ≤ V ‖a‖ + V ‖b‖ := (V_mono_nonneg (norm_nonneg _) (norm_add_le _ _)).trans
      (V_subadd_nonneg (norm_nonneg _) (norm_nonneg _))

theorem V_norm_sum_le {ι G : Type*} [NormedAddCommGroup G] (I : Finset ι) (f : ι → G) :
    V ‖∑ i ∈ I, f i‖ ≤ ∑ i ∈ I, V ‖f i‖ := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => simpa [hi] using (V_norm_add_le (f i) (∑ j ∈ I, f j)).trans (add_le_add le_rfl ih)

/-- Loss at the pair of faces adjacent to a collapsed cube of coefficient norm q.
Here a, b, c are half the incident norm sums at the two fine faces and their common image. -/
theorem perpendicular_face_defect {q a b c u v w : ℝ} (hq : 0 ≤ q) (ha : q ≤ a) (hb : q ≤ b)
    (hc : 0 ≤ c) (hpush : c ≤ a+b-q) :
    (u/2 - V a) + (v/2 - V b) - (u+v-2*V q-w)/2 ≤ w/2 - V c := by
  linarith [V_merge hq ha hb,V_mono_nonneg hc hpush]

/-- Telescoping the one-step branching estimate, with the terminal branching controlled by Lemma 2.4. -/
theorem branching_telescope (b m : ℕ → ℝ) (N : ℕ) {A : ℝ} (hA : 0 ≤ A) (h₀ : 0 ≤ b 0)
    (hm : 0 ≤ m N) (hend : b N ≤ A*m N)
    (hs : ∀ j < N, b j ≤ b (j+1)/2 + A*(m j-m (j+1))) :
    ∑ j ∈ Finset.range N, b j ≤ 2*A*m 0 := by
  have h := Finset.sum_le_sum (s := Finset.range N) (fun j hj => hs j (Finset.mem_range.mp hj))
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,Finset.sum_range_sub'] at h
  have hshift := (Finset.sum_range_succ' b N).symm.trans (Finset.sum_range_succ b N)
  nlinarith [mul_nonneg hA hm]

end FIFN
