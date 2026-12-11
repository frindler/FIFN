module

public import FIFN.Proofs.Cubical.Cubical

/-! # The branching defect on a closed chain (§2.3) -/

@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

theorem V_nonneg (t : ℝ) : 0 ≤ V t := by
  change 0 ≤ if |t| ≤ 1/2 then |t| * (1 - |t|) else 1/4
  split_ifs with h
  · exact mul_nonneg (abs_nonneg _) (by linarith)
  · norm_num

@[simp] theorem V_zero : V 0 = 0 := by norm_num [V_of_nonneg (le_refl (0 : ℝ))]

/-- The ratio V(t)/t extended continuously to 0 on the nonnegative half-line. -/
def ratio (t : ℝ) := if t ≤ 1/2 then 1-t else (1/4)/t

theorem V_eq_mul_ratio {t : ℝ} (ht : 0 ≤ t) : V t = t * ratio t := by
  rw [V_of_nonneg ht, ratio]
  split_ifs with h
  · rfl
  · field_simp [show t ≠ 0 by linarith]

theorem ratio_strictAnti : StrictAntiOn ratio (Set.Ici 0) := by
  intro x hx y hy h
  unfold ratio
  split_ifs with h1 h2 h3
  all_goals first
    | linarith
    | apply (div_lt_div_iff₀ (by linarith) (by linarith)).2; nlinarith
    | exact lt_of_lt_of_le ((div_lt_iff₀ (by linarith)).2 (by linarith) :
        (1/4 : ℝ)/y < 1/2) (by linarith)

/-- The scalar form of the remark after Lemma 2.3. Closedness enters through
the polygon inequalities, one for each incident coefficient. -/
theorem defect_nonneg_eq_iff_of_strictAntiOn {w : ℝ → ℝ} (hw : w 0 = 0)
    (hdec : StrictAntiOn (fun t => w t / t) (Set.Ioi 0)) {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 < x i)
    (hc : ∀ i ∈ s, x i ≤ (∑ j ∈ s, x j) / 2) :
    let D := (∑ i ∈ s, w (x i))/2 - w ((∑ i ∈ s, x i)/2)
    0 ≤ D ∧ (D = 0 ↔ s.card = 0 ∨ s.card = 2) := by
  classical
  by_cases hs : s.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs, hw]
  let m : ℝ := (∑ j ∈ s, x j) / 2
  have hm : 0 < m := div_pos (Finset.sum_pos hx hs) (by norm_num)
  let g := fun t => w t / t
  have hfactor {t : ℝ} (ht : 0 < t) : w t = t * g t := by
    dsimp [g]
    field_simp
  let a := fun i => x i * (g (x i) - g m)
  have ha : ∀ i ∈ s, 0 ≤ a i := fun i hi =>
    mul_nonneg (hx i hi).le (sub_nonneg.mpr (hdec.antitoneOn (hx i hi) hm (hc i hi)))
  have hid : (∑ i ∈ s, w (x i))/2 - w m = (∑ i ∈ s, a i)/2 := by
    have hV := Finset.sum_congr (s₁ := s) rfl (fun i hi => hfactor (hx i hi))
    simp only [a, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hV, hfactor hm]
    dsimp [m]
    ring
  change 0 ≤ (∑ i ∈ s, w (x i))/2 - w m ∧ _
  constructor
  · rw [hid]
    exact div_nonneg (Finset.sum_nonneg ha) (by norm_num)
  · constructor
    · intro h0
      change (∑ i ∈ s, w (x i))/2 - w m = 0 at h0
      rw [hid] at h0
      have hz := (Finset.sum_eq_zero_iff_of_nonneg ha).mp (show ∑ i ∈ s, a i = 0 by linarith)
      right
      have heq (i) (hi : i ∈ s) : x i = m := by
        have e := (mul_eq_zero.mp (hz i hi)).resolve_left (hx i hi).ne'
        exact hdec.injOn (hx i hi) hm (sub_eq_zero.mp e)
      have hsum : (∑ i ∈ s, x i) = s.card * m := by
        rw [Finset.sum_congr rfl heq]; simp
      have he : (s.card : ℝ) = 2 := by
        apply (mul_right_cancel₀ hm.ne')
        calc
          _ = ∑ i ∈ s, x i := hsum.symm
          _ = 2 * m := by dsimp [m]; ring
      exact_mod_cast he
    · rintro (hempty | htwo)
      · simp [Finset.card_eq_zero.mp hempty, hw]
      · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp htwo
        have hi := hc i (by simp)
        have hj := hc j (by simp)
        simp [hij] at hi hj ⊢
        have h : x i = x j := by linarith
        rw [h]
        ring_nf

theorem V_div_strictAntiOn : StrictAntiOn (fun t => V t / t) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  simpa [V_eq_mul_ratio hx'.le, V_eq_mul_ratio hy'.le, hx'.ne', hy'.ne'] using
    ratio_strictAnti hx'.le hy'.le hxy

theorem defect_nonneg_eq_iff {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 < x i)
    (hc : ∀ i ∈ s, x i ≤ (∑ j ∈ s, x j) / 2) :
    let D := (∑ i ∈ s, V (x i))/2 - V ((∑ i ∈ s, x i)/2)
    0 ≤ D ∧ (D = 0 ↔ s.card = 0 ∨ s.card = 2) :=
  defect_nonneg_eq_iff_of_strictAntiOn V_zero V_div_strictAntiOn s x hx hc

theorem norm_cellBoundary_at {d p : ℕ} {G : Type*} [NormedAddCommGroup G]
    (Q : Cube d (p+1)) (a : G) (F : Cube d p) :
    ‖cellBoundary Q a F‖ = if F ∈ Q.faces then ‖a‖ else 0 := by
  classical
  unfold cellBoundary
  rw [Finsupp.finsetSum_apply]
  split_ifs with h
  · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hv
      exact Finsupp.single_eq_of_ne' (fun e => hv (Q.face_injective e))
    · simp
  · rw [Finset.sum_eq_zero (fun u _ => Finsupp.single_eq_of_ne' (fun e =>
        h (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, e⟩))), norm_zero]

theorem boundary_at {d p : ℕ} {G : Type*} [NormedAddCommGroup G]
    (R : Chain d (p+1) G) (F : Cube d p) :
    boundary R F = ∑ Q ∈ incident R F, cellBoundary Q (R Q) F := by
  classical
  rw [boundary, Finsupp.sum_apply, Finsupp.sum, incident, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro Q _
  split_ifs with h
  · rfl
  · exact norm_eq_zero.mp (by simp [norm_cellBoundary_at, h])

theorem face_polygon {d p : ℕ} {G : Type*} [NormedAddCommGroup G]
    (R : Chain d (p+1) G) (hR : boundary R = 0) (F : Cube d p) (Q : Cube d (p+1))
    (hQ : Q ∈ incident R F) : ‖R Q‖ ≤ (∑ P ∈ incident R F, ‖R P‖)/2 := by
  classical
  let s := incident R F
  let y := fun P => cellBoundary P (R P) F
  have hnorm (P) (hP : P ∈ s) : ‖y P‖ = ‖R P‖ := by
    exact (norm_cellBoundary_at P _ F).trans (ite_eq_left (Finset.mem_filter.mp hP).2)
  have hzero : ∑ P ∈ s, y P = 0 := (boundary_at R F).symm.trans (DFunLike.congr_fun hR F)
  have he := Finset.sum_erase_add _ y hQ
  rw [hzero, add_eq_zero_iff_eq_neg] at he
  have hle := norm_sum_le (s.erase Q) y
  rw [he, norm_neg, hnorm Q hQ] at hle
  rw [Finset.sum_congr rfl (fun i hi => hnorm i (Finset.mem_of_mem_erase hi))] at hle
  have ht := Finset.sum_erase_add s (fun i => ‖R i‖) hQ
  change ‖R Q‖ ≤ (∑ P ∈ s, ‖R P‖)/2
  linarith

/-- The qualitative characterization after Lemma 2.3, for an arbitrary weight.
Only its values on the nonnegative half-line enter the defect. -/
theorem lemma2_3_of_strictAntiOn {w : ℝ → ℝ} (hw : w 0 = 0)
    (hdec : StrictAntiOn (fun t => w t / t) (Set.Ioi 0))
    {d k : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (k+1) G) (hR : boundary R = 0) :
    (∀ F, 0 ≤ beta R F w ∧ (beta R F w = 0 ↔ (incident R F).card = 0 ∨ (incident R F).card = 2)) ∧
    (branching 1 R w = 0 ↔ nonBranching R) := by
  classical
  have localDefect (F : Cube d k) : 0 ≤ beta R F w ∧
      (beta R F w = 0 ↔ (incident R F).card = 0 ∨ (incident R F).card = 2) :=
    defect_nonneg_eq_iff_of_strictAntiOn hw hdec _ _ (fun _ hi => norm_pos_iff.mpr
      (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hi).1)) (face_polygon R hR F)
  refine ⟨localDefect, ?_⟩
  rw [branching, one_pow, one_mul, Finset.sum_eq_zero_iff_of_nonneg
    (fun F _ => (localDefect F).1)]
  constructor
  · intro h F
    by_cases hF : F ∈ allFaces R
    · exact (localDefect F).2.mp (h F hF)
    · left
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro Q hQ
      exact hF (Finset.mem_biUnion.mpr ⟨Q, (Finset.mem_filter.mp hQ).1, (Finset.mem_filter.mp hQ).2⟩)
  · exact fun h F _ => (localDefect F).2.mpr (h F)

theorem beta_characterization {d p : ℕ} {G : Type*} [NormedAddCommGroup G]
    (R : Chain d (p+1) G) (hR : boundary R = 0) (F : Cube d p) :
    0 ≤ beta R F ∧ (beta R F = 0 ↔ (incident R F).card = 0 ∨ (incident R F).card = 2) :=
  (lemma2_3_of_strictAntiOn V_zero V_div_strictAntiOn R hR).1 F

theorem lemma2_3 : Challenge.lemma2_3 :=
  fun _ _ R hR => lemma2_3_of_strictAntiOn V_zero V_div_strictAntiOn R hR

theorem sum_incident {d p : ℕ} {G : Type*} [Zero G] (R : Chain d (p+1) G)
    (w : Cube d (p+1) → ℝ) :
    (∑ F ∈ allFaces R, ∑ Q ∈ incident R F, w Q) = (2 * (p+1 : ℝ)) * ∑ Q ∈ R.support, w Q := by
  classical
  simp only [incident, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Q hQ
  rw [← Finset.sum_filter]
  have he : (allFaces R).filter (· ∈ Q.faces) = Q.faces := by
    ext F
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hF => Finset.mem_biUnion.mpr ⟨Q,hQ,hF⟩
  simp [he]

theorem branching_upper {d k : ℕ} {G : Type*} [NormedAddCommGroup G]
    (mesh : ℝ) (hm : 0 ≤ mesh) (R : Chain d (k+1) G) :
    mesh * branching mesh R ≤ (k+1 : ℝ) * weightedMass (fun x => V ‖x‖) mesh R := by
  have hloc (F) : beta R F ≤ (∑ Q ∈ incident R F, V ‖R Q‖)/2 := by
    exact sub_le_self _ (V_nonneg _)
  have h := Finset.sum_le_sum (s := allFaces R) (fun F _ => hloc F)
  rw [← Finset.sum_div, sum_incident] at h
  unfold branching weightedMass Finsupp.sum
  rw [pow_succ, ← mul_assoc]
  calc
    _ ≤ mesh * mesh^k * ((2 * (k+1 : ℝ) * ∑ Q ∈ R.support, V ‖R Q‖)/2) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem lemma2_4 : Challenge.lemma2_4 := by
  intro d k mesh hm R _
  exact branching_upper mesh hm.le R

end FIFN
