module

public import FIFN.Proofs.Cubical.PartialPush
public import FIFN.Proofs.Cubical.Assembly

/-! # The cubical coarsening homotopy with integral coefficients and a uniform mass bound -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

abbrev isCycle {d p : ℕ} {G : Type*} [AddCommGroup G] (B : Chain d p G) :=
  ∀ l : ℕ, ∀ e : p = l+1, boundary (e ▸ B : Chain d (l+1) G) = 0

theorem sweep_cycle {d p : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d) (δ : Bool) {B : Chain d p G} (hb : isCycle B) :
    boundary (sweep a δ B) = axisPush a δ B - B := by
  cases p with
  | zero => exact dyadic_prism_vertices _ _ _
  | succ k => simpa [hb k rfl] using dyadic_prism_homotopy a δ B

theorem cycle_of_difference {d p : ℕ} {G : Type*} [AddCommGroup G] {Y B : Chain d p G} (hb : isCycle B)
    {P : Chain d (p+1) G} (hP : boundary P = Y-B) : isCycle Y := by
  intro k e
  subst p
  have h := congrArg boundary hP
  simp only [boundary_boundary,boundary_sub,hb k rfl,sub_zero] at h
  exact h.symm

private theorem general_l1_bound {α β G H : Type*} [NormedAddCommGroup G] [NormedAddCommGroup H]
    (L : (α →₀ G) →+ (β →₀ H)) (C : ℝ) (h : ∀ i x, l1 (L (Finsupp.single i x)) ≤ C*‖x‖) (R : α →₀ G) :
    l1 (L R) ≤ C*l1 R := by
  have he : L R = ∑ i ∈ R.support, L (Finsupp.single i (R i)) := by
    rw [← map_sum]; congr 1; exact R.sum_single.symm
  rw [he]; change _ ≤ C*∑ i ∈ R.support, ‖R i‖
  rw [Finset.mul_sum]
  exact (l1_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h i (R i))

theorem l1_axisPush {d p : ℕ} {G : Type*} [NormedAddCommGroup G] (a : Fin d) (δ : Bool) (B : Chain d p G) :
    l1 (axisPush a δ B) ≤ 2*l1 B := by
  apply general_l1_bound
  intro Q x
  rw [axisPush_single,axisPushCell]
  split_ifs with h h'
  · simp [norm_nonneg]
  · simpa [two_mul] using l1_add_le (Finsupp.single (slide Q a (offset δ (Q.base a))) x)
      (Finsupp.single (slide Q a (offset δ (Q.base a)+1)) x)
  · simp; linarith [norm_nonneg x]

theorem l1_sweep {d p : ℕ} {G : Type*} [NormedAddCommGroup G] (a : Fin d) (δ : Bool) (B : Chain d p G) :
    l1 (sweep a δ B) ≤ l1 B := by
  rw [← one_mul (l1 B)]
  apply general_l1_bound
  intro Q x
  simp only [sweep_single,one_mul]
  by_cases h : a ∈ activeAxes Q <;> by_cases h₀ : Q.base a%2=0 <;> cases δ <;>
    by_cases hr : coordRank (activeAxes Q) a%2=0 <;> simp [sweepOp,prismCell,h,h₀,paritySign,hr]

theorem l1_partialPush {d p : ℕ} {G : Type*} [NormedAddCommGroup G] (δ : Shift d) (A : Finset (Fin d)) (B : Chain d p G) :
    l1 (partialPush δ A B) ≤ 2^A.card*l1 B := by
  induction A using Finset.induction_on with
  | empty => simp [partialPush_empty]
  | insert a A ha ih =>
    rw [← partialPush_insert δ ha,Finset.card_insert_of_notMem ha,pow_succ']
    calc
      _ ≤ 2*l1 (partialPush δ A B) := l1_axisPush _ _ _
      _ ≤ _ := by linarith

private theorem l1_partialPush_le_degree {d k : ℕ} (δ : Shift d) (A : Finset (Fin d))
    (T : Chain d k ℝ) : l1 (partialPush δ A T) ≤ 2^k * l1 T := by
  apply general_l1_bound
  intro Q x
  rw [partialPush_single, partialCell]
  split_ifs
  · rw [AddMonoidHom.finsetSum_apply]
    apply (l1_sum_le _ _).trans
    simp only [Finsupp.singleAddHom_apply, l1_single, Finset.sum_const, Finset.card_powerset,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply pow_le_pow_right₀ (by norm_num)
    exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_activeAxes Q)
  · simp

theorem lemma3_5 : Challenge.lemma3_5 := by
  intro d k j δ T
  have step (a : Fin d) :
      l1 (sweep a (δ a) (partialPush δ (Finset.Iio a) T)) ≤ 2^k * l1 T :=
    (l1_sweep ..).trans (l1_partialPush_le_degree ..)
  have total : l1 (coarseningHomotopy δ T) ≤ d * (2^k * l1 T) := by
    apply (l1_sum_le _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ => step a)
  rw [mass_eq, mass_eq]
  apply (mul_le_mul_of_nonneg_left total (by positivity)).trans_eq
  rw [pow_succ ((2 : ℝ)^j) k]
  ring

theorem mapCoeff_prismCell {d p : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (a : Fin d) (Q : Cube d p) (x : G) : mapCoeff f (prismCell a Q x) = prismCell a Q (f x) := by
  by_cases h : a ∈ activeAxes Q <;> by_cases hr : coordRank (activeAxes Q) a%2=0 <;> simp [prismCell,h,paritySign,hr]

theorem mapCoeff_slide {d p : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (a : Fin d) (n : ℤ) (B : Chain d p G) : mapCoeff f (slideHom a n B) = slideHom a n (mapCoeff f B) := by
  induction B using Finsupp.induction_linear with
  | zero => simp
  | add X Y hx hy => simp [hx,hy]
  | single Q x => simp

theorem mapCoeff_sweep {d p : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (a : Fin d) (δ : Bool) (B : Chain d p G) : mapCoeff f (sweep a δ B) = sweep a δ (mapCoeff f B) := by
  induction B using Finsupp.induction_linear with
  | zero => simp
  | add X Y hx hy => simp [hx,hy]
  | single Q x => by_cases h : Q.base a%2=0 <;> cases δ <;> simp [sweepOp,h,mapCoeff_prismCell,mapCoeff_slide]

theorem mapCoeff_axisPush {d p : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (a : Fin d) (δ : Bool) (B : Chain d p G) : mapCoeff f (axisPush a δ B) = axisPush a δ (mapCoeff f B) := by
  induction B using Finsupp.induction_linear with
  | zero => simp
  | add X Y hx hy => simp [hx,hy]
  | single Q x =>
    by_cases h : a ∈ activeAxes Q <;> by_cases hc : coarseIndex (Q.base a+1) δ = coarseIndex (Q.base a) δ <;> simp [axisPushCell,h,hc]

theorem twiceIntegral_axisPush {d p : ℕ} (a : Fin d) (δ : Bool) {B : Chain d p ℝ} (h : twiceIntegral B) :
    twiceIntegral (axisPush a δ B) := by
  obtain ⟨T,h⟩ := h
  exact ⟨axisPush a δ T,by rw [← map_add,h,castInt,mapCoeff_axisPush]⟩

theorem twiceIntegral_sweep {d p : ℕ} (a : Fin d) (δ : Bool) {B : Chain d p ℝ} (h : twiceIntegral B) :
    twiceIntegral (sweep a δ B) := by
  obtain ⟨T,h⟩ := h
  exact ⟨sweep a δ T,by rw [← map_add,h]; exact (mapCoeff_sweep _ _ _ _).symm⟩

theorem boundary_axisPush {d k} {G : Type*} [AddCommGroup G] (a : Fin d) (δ : Bool) (R : Chain d (k+1) G) :
    boundary (axisPush a δ R) = axisPush a δ (boundary R) := by
  have hc : isCycle (boundary R) := by intro p e; subst k; exact boundary_boundary R
  have h := congrArg boundary (dyadic_prism_homotopy a δ R)
  rw [boundary_add,boundary_sub,boundary_boundary,zero_add,sweep_cycle a δ hc] at h
  exact sub_left_inj.mp h.symm

theorem boundary_partialPush {d k} {G : Type*} [AddCommGroup G] (δ : Shift d) (A : Finset (Fin d)) (R : Chain d (k+1) G) :
    boundary (partialPush δ A R) = partialPush δ A (boundary R) := by
  induction A using Finset.induction_on with
  | empty => simp [partialPush_empty]
  | insert a A ha ih => rw [←partialPush_insert δ ha,←partialPush_insert δ ha,boundary_axisPush,ih]

theorem cast_partialPush {d k} (δ : Shift d) (A : Finset (Fin d)) (T : Chain d k ℤ) :
    castInt (partialPush δ A T) = partialPush δ A (castInt T) := by
  induction A using Finset.induction_on with
  | empty => simp [partialPush_empty]
  | insert a A ha ih =>
    rw [←partialPush_insert δ ha,←partialPush_insert δ ha]
    exact (mapCoeff_axisPush (Int.castAddHom ℝ) ..).trans (congrArg (axisPush a (δ a)) ih)

/-- The coordinate sweeps telescope from the identity to the subdivided coarse chain. -/
theorem boundary_coarseningHomotopy_cycle {d k : ℕ} {G : Type*} [AddCommGroup G]
    (δ : Shift d) {B : Chain d k G} (hb : isCycle B) :
    boundary (coarseningHomotopy δ B) = subdivide 2 (coarsen δ B) - B := by
  let axes (i : ℕ) := Finset.univ.filter (fun a : Fin d => a.val < i)
  let Y (i : ℕ) := partialPush δ (axes i) B
  have step (a : Fin d) :
      boundary (sweep a (δ a) (partialPush δ (Finset.Iio a) B)) = Y (a.val+1) - Y a.val := by
    have earlier : Finset.Iio a = axes a.val := by
      ext b
      simp only [axes, Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    have next : axes (a.val+1) = insert a (axes a.val) := by
      ext b
      simp only [axes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hcycle : isCycle (partialPush δ (Finset.Iio a) B) := by
      intro l e
      subst k
      rw [boundary_partialPush, hb l rfl, map_zero]
    rw [sweep_cycle a (δ a) hcycle, partialPush_insert δ (by simp), earlier, ← next]
  have first : axes 0 = ∅ := by simp [axes]
  have last : axes d = Finset.univ := by ext a; simp [axes]
  simp only [coarseningHomotopy, ← boundaryHom_apply, map_sum]
  simp_rw [boundaryHom_apply, step]
  rw [Fin.sum_univ_eq_sum_range (fun i => Y (i+1) - Y i), Finset.sum_range_sub]
  simp only [Y, first, last, partialPush_univ, partialPush_empty]

theorem twiceIntegral_coarseningHomotopy {d k : ℕ} (δ : Shift d) {B : Chain d k ℝ}
    (hi : twiceIntegral B) : twiceIntegral (coarseningHomotopy δ B) := by
  obtain ⟨T, hT⟩ := hi
  refine ⟨coarseningHomotopy δ T, ?_⟩
  simp only [coarseningHomotopy, ← Finset.sum_add_distrib, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← map_add, ← map_add, hT, ← cast_partialPush]
  exact (mapCoeff_sweep (Int.castAddHom ℝ) ..).symm

theorem coarseningPrism : Intermediate.coarseningPrism := by
  intro d k hd
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  refine ⟨d * 2^k, by positivity, ?_⟩
  intro j δ B hi hb
  let P := coarseningHomotopy δ B
  refine ⟨subdivide (2^j) P, ?_, twiceIntegral_subdivide (twiceIntegral_coarseningHomotopy δ hi) _, ?_⟩
  · rw [boundary_subdivide, boundary_coarseningHomotopy_cycle δ hb, subdivide_sub,
      subdivide_comp, pow_succ']
  · exact (mass_subdivide_le (2^j) P).trans (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using lemma3_5 d k j δ B)

theorem half_filling_of_branching (h : Challenge.proposition3_6) : Intermediate.halfIntegralFilling :=
  half_filling_of_branching_prism h coarseningPrism

theorem lifting_up_to_two_of_branching (h : Challenge.proposition3_6) : Challenge.proposition3_1 :=
  lifting_up_to_two_of_branching_prism h coarseningPrism

end FIFN
