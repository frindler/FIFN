module

public import FIFN.Proofs.Young.Lattice

/-! # Mean oscillation on an integer box

Group pairs by displacement. With this displacement fixed, one can use
the same sequence of unit steps from every starting point. Each step
costs at most the total weight of the box, by injectivity of translation.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {k : ℕ}

private def steps (u : Fin (k+1) → ℤ) : ℕ := ∑ a, (u a).natAbs

/-- Shortening a nonzero displacement by one step keeps every translated
endpoint inside the box whenever the two original endpoints lie there. -/
private theorem shorten (x : Fin (k+1) → ℤ) (s : ℕ) {u : Fin (k+1) → ℤ} (hu : u ≠ 0) :
    ∃ w i, steps w + 1 = steps u ∧
      (∀ y ∈ latticeBox x s, y + u ∈ latticeBox x s → y + w ∈ latticeBox x s) ∧
      ((∀ y, y + w = prevSite (y + u) i) ∨ (∀ y, y + u = prevSite (y + w) i)) := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  let w := fun a => if a = i then (if 0 < u i then u i - 1 else u i + 1) else u a
  refine ⟨w,i,?_,?_,?_⟩
  · unfold steps
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add Finset.univ (fun a => (u a).natAbs) (Finset.mem_univ i)]
    have he : ∑ a ∈ Finset.univ.erase i, (w a).natAbs =
        ∑ a ∈ Finset.univ.erase i, (u a).natAbs :=
      Finset.sum_congr rfl fun a ha => by simp [w,(Finset.mem_erase.mp ha).1]
    rw [he]
    simp only [w, ↓reduceIte]
    split <;> omega
  · intro y hy hz
    apply mem_latticeBox.mpr
    intro a
    have := mem_latticeBox.mp hy a
    have h := mem_latticeBox.mp hz a
    simp only [Pi.add_apply, w] at h ⊢
    split
    · subst a
      split <;> omega
    · exact h
  · by_cases hp : 0 < u i
    · left
      intro y
      funext a
      by_cases ha : a = i <;> simp [prevSite, w, hp, ha]
      omega
    · right
      intro y
      funext a
      by_cases ha : a = i <;> simp [prevSite, w, hp, ha]
      omega

private theorem translated_sum_le (v : (Fin (k+1) → ℤ) → ℝ) (hv : ∀ y, 0 ≤ v y)
    {A B : Finset (Fin (k+1) → ℤ)} {u : Fin (k+1) → ℤ} (hu : ∀ y ∈ A, y + u ∈ B) :
    ∑ y ∈ A, v (y + u) ≤ ∑ y ∈ B, v y := by
  rw [← Finset.sum_image (f := v) (add_left_injective u).injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hu) (fun y _ _ => hv y)

/-- Sum the cost of a fixed displacement over any collection of admissible starts. -/
private theorem displacement_bound (f v : (Fin (k+1) → ℤ) → ℝ)
    (hv : ∀ y, 0 ≤ v y) (hf : ∀ y i, |f (prevSite y i) - f y| ≤ v y)
    (x : Fin (k+1) → ℤ) (s : ℕ) (A : Finset (Fin (k+1) → ℤ)) (ha : A ⊆ latticeBox x s)
    (u : Fin (k+1) → ℤ) (hu : ∀ y ∈ A, y + u ∈ latticeBox x s) :
    ∑ y ∈ A, |f y - f (y + u)| ≤ (steps u : ℝ) * ∑ y ∈ latticeBox x s, v y := by
  by_cases hz : u = 0
  · simp [hz, steps]
  obtain ⟨w,i,hs,hin,hedge⟩ := shorten x s hz
  have hw : ∀ y ∈ A, y + w ∈ latticeBox x s := fun y hy => hin y (ha hy) (hu y hy)
  rw [← hs, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  apply (Finset.sum_le_sum (fun y _ => abs_sub_le (f y) (f (y+w)) (f (y+u)))).trans
  rw [Finset.sum_add_distrib]
  apply add_le_add (displacement_bound f v hv hf x s A ha w hw)
  rcases hedge with hp | hn
  · exact (Finset.sum_le_sum fun y _ => by rw [hp]; exact hf _ i).trans
      (translated_sum_le v hv hu)
  · exact (Finset.sum_le_sum fun y _ => by rw [abs_sub_comm, hn]; exact hf _ i).trans
      (translated_sum_le v hv hw)
termination_by steps u
decreasing_by omega

def oscillationFactor (k : ℕ) : ℝ := 2^(k+1) * (2 * ((k:ℝ)+1))

theorem oscillationFactor_pos (k : ℕ) : 0 < oscillationFactor k := by
  unfold oscillationFactor
  positivity

/-- Discrete Poincaré inequality in pairwise form. There are at most
`2^(k+1)` times the box cardinality possible displacements. -/
theorem box_oscillation (f v : (Fin (k+1) → ℤ) → ℝ)
    (hv : ∀ y, 0 ≤ v y) (hf : ∀ y i, |f (prevSite y i) - f y| ≤ v y)
    (x : Fin (k+1) → ℤ) (s : ℕ) :
    (∑ y ∈ latticeBox x s, ∑ z ∈ latticeBox x s, |f y - f z|) ≤
      oscillationFactor k * (s:ℝ) * (latticeBox x s).card * ∑ y ∈ latticeBox x s, v y := by
  let B := latticeBox x s
  let D := latticeBox (0 : Fin (k+1) → ℤ) (2*s)
  have hc : (D.card : ℝ) ≤ 2^(k+1) * B.card := by
    simpa only [D, B, card_latticeBox, Nat.cast_ofNat] using latticeBox_expand x s 2 (by decide)
  have hrow (y) (hy : y ∈ B) :
      (∑ z ∈ B, |f y - f z|) = ∑ u ∈ D, if y+u ∈ B then |f y - f (y+u)| else 0 := by
    rw [← Finset.sum_filter]
    symm
    rw [← Finset.sum_image (f := fun z => |f y - f z|) (add_right_injective y).injOn]
    congr 1
    apply Finset.Subset.antisymm
    · exact Finset.image_subset_iff.mpr fun _ hu => (Finset.mem_filter.mp hu).2
    · intro z hz
      refine Finset.mem_image.mpr ⟨z-y,Finset.mem_filter.mpr ⟨?_,by simpa using hz⟩,by simp⟩
      apply mem_latticeBox.mpr
      intro a
      have := mem_latticeBox.mp hy a
      have := mem_latticeBox.mp hz a
      simp only [Pi.sub_apply, Pi.zero_apply]
      omega
  have hvB : 0 ≤ ∑ y ∈ B, v y := Finset.sum_nonneg (fun y _ => hv y)
  rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
  calc
    _ ≤ ∑ _u ∈ D, (((k:ℝ)+1) * (2*s)) * ∑ y ∈ B, v y := by
      apply Finset.sum_le_sum
      intro u hu
      have hn : steps u ≤ (k+1) * (2*s) := by
        have h : ∀ a, (u a).natAbs ≤ 2*s := by
          intro a
          have := mem_latticeBox.mp hu a
          simp only [Pi.zero_apply] at this
          omega
        simpa [steps] using Finset.sum_le_sum (s := Finset.univ) (fun a _ => h a)
      rw [← Finset.sum_filter]
      exact (displacement_bound f v hv hf x s _ (Finset.filter_subset _ _) u
        (fun _ h => (Finset.mem_filter.mp h).2)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hvB)
    _ ≤ (2^(k+1) * (B.card:ℝ)) * ((((k:ℝ)+1) * (2*s)) * ∑ y ∈ B, v y) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by unfold B oscillationFactor; ring

/-! ## Pointwise control from centred lattice averages

Halve the integer radius down to zero. Each smaller box occupies at least
a fixed fraction of the larger one, so the oscillation estimate controls
the change of means. The same comparison joins the two centres.
-/

def boxMean {α : Type*} (f : α → ℝ) (S : Finset α) : ℝ :=
  (∑ x ∈ S, f x) / S.card

/-- Compare two means by summing all pair differences in the larger set. -/
private theorem mean_pair {α : Type*} (f : α → ℝ) {S T : Finset α}
    (hst : S ⊆ T) (hs : 0 < (S.card : ℝ)) (ht : 0 < (T.card : ℝ)) :
    (S.card : ℝ) * T.card * |boxMean f S - boxMean f T| ≤
      ∑ x ∈ T, ∑ y ∈ T, |f x - f y| := by
  have eq : (S.card : ℝ) * T.card * (boxMean f S - boxMean f T) =
      ∑ x ∈ S, ∑ y ∈ T, (f x - f y) := by
    simp only [boxMean, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp
  rw [← abs_of_pos (mul_pos hs ht), ← abs_mul, eq]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs ..).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hst (fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _)))

private def stepFactor (k : ℕ) : ℝ := 3^(k+1) * oscillationFactor k

private theorem stepFactor_pos (k : ℕ) : 0 < stepFactor k :=
  mul_pos (by positivity) (oscillationFactor_pos k)

/-- The dimensional constant for the two-point estimate. -/
def maximalFactor (k : ℕ) : ℝ := 6 * (3^(k+1) * oscillationFactor k)

theorem maximalFactor_pos (k : ℕ) : 0 < maximalFactor k :=
  mul_pos (by norm_num) (stepFactor_pos k)

variable {f v : (Fin (k+1) → ℤ) → ℝ} {x y : Fin (k+1) → ℤ} {A B : ℝ}

private theorem mean_step (hv : ∀ z, 0 ≤ v z) (hf : ∀ z i, |f (prevSite z i) - f z| ≤ v z)
    (hx : atMost v A x) {s t : ℕ} (hs : s ≤ 2*t+1)
    (hsub : latticeBox y t ⊆ latticeBox x s) :
    |boxMean f (latticeBox y t) - boxMean f (latticeBox x s)| ≤ stepFactor k * A * s := by
  have ho := oscillationFactor_pos k
  have hp (z : Fin (k+1) → ℤ) (r : ℕ) : 0 < ((latticeBox z r).card : ℝ) := by
    rw [card_latticeBox]
    positivity
  have hc : ((latticeBox x s).card : ℝ) ≤ 3^(k+1) * (latticeBox y t).card := by
    rw [card_latticeBox, card_latticeBox]
    exact_mod_cast (show (2*s+1)^(k+1) ≤ 3^(k+1) * (2*t+1)^(k+1) by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _)
  apply le_of_mul_le_mul_left _ (mul_pos (hp y t) (hp x s))
  refine (mean_pair f hsub (hp y t) (hp x s)).trans ((box_oscillation f v hv hf x s).trans ?_)
  calc
    _ ≤ oscillationFactor k * s * (3^(k+1) * (latticeBox y t).card) *
        (A * (latticeBox x s).card) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) (hx s)
        (Finset.sum_nonneg (fun z _ => hv z)) (by positivity)
    _ = _ := by unfold stepFactor; ring

private theorem centre_mean (hv : ∀ z, 0 ≤ v z) (hf : ∀ z i, |f (prevSite z i) - f z| ≤ v z)
    (hx : atMost v A x) (s : ℕ) :
    |f x - boxMean f (latticeBox x s)| ≤ 2 * stepFactor k * A * s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hz : s = 0
    · simp [hz, latticeBox_zero, boxMean]
    have hsub : latticeBox x (s/2) ⊆ latticeBox x s := by
      intro z h
      exact mem_latticeBox.mpr fun a => by have := mem_latticeBox.mp h a; omega
    have half : 2 * ((s/2:ℕ):ℝ) ≤ (s:ℝ) := by exact_mod_cast (show 2 * (s/2) ≤ s by omega)
    have ha := (hv x).trans hx.point
    have hp := stepFactor_pos k
    refine (abs_sub_le _ _ _).trans ((add_le_add (ih (s/2) (by omega))
      (mean_step hv hf hx (by omega) hsub)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left half (mul_nonneg hp.le ha)]

/-- Every function whose coordinate differences are bounded by v satisfies
the same estimate using the centred averages at the two endpoints. -/
theorem maximal_difference (f v : (Fin (k+1) → ℤ) → ℝ)
    (hv : ∀ z, 0 ≤ v z) (hf : ∀ z i, |f (prevSite z i) - f z| ≤ v z)
    {x y : Fin (k+1) → ℤ} {A B : ℝ} (hx : atMost v A x) (hy : atMost v B y) :
    |f x - f y| ≤ maximalFactor k * (A+B) * gridDist x y := by
  let s := gridDist x y
  have hxy : y ∈ latticeBox x s := gridDist_le_iff.mp le_rfl
  have hsub : latticeBox y s ⊆ latticeBox x (2*s) := by
    intro z h
    apply mem_latticeBox.mpr
    intro a
    have h₁ := mem_latticeBox.mp hxy a
    have h₂ := mem_latticeBox.mp h a
    omega
  have hb := (hv y).trans hy.point
  have hp := stepFactor_pos k
  have step := mean_step hv hf hx (by omega) hsub
  rw [abs_sub_comm] at step
  have last := centre_mean hv hf hy s
  rw [abs_sub_comm] at last
  have right := (abs_sub_le _ _ _).trans (add_le_add step last)
  refine (abs_sub_le _ _ _).trans ((add_le_add (centre_mean hv hf hx (2*s)) right).trans ?_)
  change _ ≤ 6 * stepFactor k * (A+B) * (s:ℝ)
  push_cast
  linarith only [show 0 ≤ stepFactor k * B * (s:ℝ) by positivity]

/-- Centred discrete maximal function of a nonnegative weight. -/
def maximalAverage (v : (Fin (k+1) → ℤ) → ℝ) (x : Fin (k+1) → ℤ) : ℝ :=
  ⨆ s : ℕ, boxMean v (latticeBox x s)

/-- Under the finite mass hypothesis of the weak inequality, bounding
the supremum is equivalent to testing the unnormalised sums separately. -/
theorem maximalAverage_le_iff {M L : ℝ}
    (hm : ∀ S : Finset (Fin (k+1) → ℤ), ∑ y ∈ S, v y ≤ M) :
    maximalAverage v x ≤ L ↔ atMost v L x := by
  have hp (s : ℕ) : 1 ≤ ((latticeBox x s).card : ℝ) := by
    rw [card_latticeBox]
    exact_mod_cast (show 0 < (2*s+1)^(k+1) by positivity)
  have he (s : ℕ) (c : ℝ) : boxMean v (latticeBox x s) ≤ c ↔
      (∑ y ∈ latticeBox x s, v y) ≤ c * (latticeBox x s).card :=
    div_le_iff₀ (zero_lt_one.trans_le (hp s))
  have hb : BddAbove (Set.range fun s => boxMean v (latticeBox x s)) := by
    have hM : 0 ≤ M := by simpa using hm ∅
    refine ⟨M,?_⟩
    rintro _ ⟨s,rfl⟩
    exact (he s M).mpr ((hm _).trans (le_mul_of_one_le_right hM (hp s)))
  exact ⟨fun h s => (he s L).mp ((le_ciSup hb s).trans h),
    fun h => ciSup_le fun s => (he s L).mpr (h s)⟩

/-- The two-point inequality in terms of the actual maximal function. -/
theorem maximal_estimate {M : ℝ} (hv : ∀ z, 0 ≤ v z)
    (hm : ∀ S : Finset (Fin (k+1) → ℤ), ∑ z ∈ S, v z ≤ M)
    (hf : ∀ z i, |f (prevSite z i) - f z| ≤ v z) (x y : Fin (k+1) → ℤ) :
    |f x - f y| ≤ maximalFactor k * (maximalAverage v x + maximalAverage v y) * gridDist x y :=
  maximal_difference f v hv hf ((maximalAverage_le_iff hm).mp le_rfl)
    ((maximalAverage_le_iff hm).mp le_rfl)

end FIFN.Young
