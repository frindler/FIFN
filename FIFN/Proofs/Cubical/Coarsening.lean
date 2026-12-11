module

public import FIFN.Proofs.Cubical.Cubical

/-! # Dyadic coarsenings and average mass (Section 3.2) -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

private def goodBit (z : ℤ) := decide (z % 2 = 0)

private theorem step_survives (z : ℤ) (b : Bool) :
    coarseIndex (z+1) b ≠ coarseIndex z b ↔ b = goodBit z := by
  cases b <;> simp [coarseIndex, goodBit] <;> omega

theorem survival_count {d p : ℕ} (Q : Cube d p) :
    (Finset.univ.filter (fun δ : Shift d => survives δ Q)).card = 2^(d-p) := by
  let bits (a : Fin d) : Finset Bool := if a ∈ activeAxes Q then {goodBit (Q.base a)} else Finset.univ
  have he : Finset.univ.filter (fun δ : Shift d => survives δ Q) = Fintype.piFinset bits := by
    ext δ
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h a
      by_cases ha : a ∈ activeAxes Q
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
        simpa [bits,ha] using (step_survives _ _).mp (h i)
      · simp [bits,ha]
    · intro h i
      apply (step_survives _ _).mpr
      have hi : Q.dir i ∈ activeAxes Q := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      simpa [bits,hi] using h (Q.dir i)
  rw [he,Fintype.card_piFinset]
  calc
    _ = ∏ i : Fin d, if i ∉ activeAxes Q then (2:ℕ) else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ activeAxes Q <;> simp [bits,hi]
    _ = 2^(d-p) := by
      rw [← Finset.prod_filter]
      have hc : Finset.univ.filter (fun i => i ∉ activeAxes Q) = (activeAxes Q)ᶜ := by ext; simp
      rw [hc]; simp [Finset.card_compl,card_activeAxes]

@[simp] theorem coarsen_single {d p : ℕ} {G : Type*} [AddCommGroup G] (δ : Shift d) (Q : Cube d p) (a : G) :
    coarsen δ (Finsupp.single Q a) = if survives δ Q then Finsupp.single (coarseCube δ Q) a else 0 := by
  unfold coarsen; rw [Finsupp.sum_single_index]; by_cases h : survives δ Q <;> simp [h]

/-- Averaging the image volume before summing over the support of a chain. -/
theorem average_cube_mass {d p : ℕ} (hp : p ≤ d) (Q : Cube d p) (h : ℝ) :
    average (fun δ : Shift d =>
      mass (2*h) (coarsen δ (Finsupp.single Q (1 : ℝ)))) = h^p := by
  have cell (δ : Shift d) : mass (2*h) (coarsen δ (Finsupp.single Q (1 : ℝ))) =
      if survives δ Q then (2*h)^p else 0 := by
    by_cases hs : survives δ Q <;> simp [coarsen_single, hs, mass_eq]
  simp_rw [cell]
  rw [average, ← Finset.sum_filter]
  simp only [Finset.sum_const, survival_count, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have card : Fintype.card (Shift d) = 2^d := by simp [Shift]
  rw [card, Nat.cast_pow, Nat.cast_ofNat, div_eq_iff (by positivity), mul_pow]
  have powers : (2 : ℝ)^(d-p) * 2^p = 2^d := by rw [← pow_add, Nat.sub_add_cancel hp]
  rw [← powers]
  ring

theorem lemma3_4 : Challenge.lemma3_4 := by
  intro d k j Q
  have hd : k+1 ≤ d := by simpa using Fintype.card_le_of_injective _ Q.dir.injective
  simpa only [pow_succ'] using average_cube_mass hd Q ((2 : ℝ)^j)

theorem l1_coarsen_le {d p : ℕ} {G : Type*} [NormedAddCommGroup G] (δ : Shift d)
    (R : Chain d p G) : l1 (coarsen δ R) ≤ ∑ Q ∈ R.support, if survives δ Q then ‖R Q‖ else 0 := by
  apply (l1_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro Q _
  by_cases hs : survives δ Q <;> simp [hs]

theorem coarsen_sum_mass {d p : ℕ} {G : Type*} [NormedAddCommGroup G] (hd : p ≤ d)
    (mesh : ℝ) (hm : 0 ≤ mesh) (R : Chain d p G) :
    (∑ δ : Shift d, mass (2*mesh) (coarsen δ R)) ≤ Fintype.card (Shift d) * mass mesh R := by
  calc
    _ ≤ ∑ δ : Shift d, (2*mesh)^p * ∑ Q ∈ R.support, if survives δ Q then ‖R Q‖ else 0 := by
      apply Finset.sum_le_sum
      intro δ _
      exact mul_le_mul_of_nonneg_left (l1_coarsen_le δ R) (by positivity)
    _ = (2*mesh)^p * ∑ Q ∈ R.support, (2:ℝ)^(d-p) * ‖R Q‖ := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro Q _
      rw [← Finset.sum_filter]; simp [survival_count]
    _ = _ := by
      rw [← Finset.mul_sum,mass_eq,mul_pow]
      have hcard : Fintype.card (Shift d) = 2^d := by simp [Shift]
      rw [hcard,Nat.cast_pow,Nat.cast_ofNat]
      have hpow : (2:ℝ)^p * 2^(d-p) = 2^d := by rw [← pow_add,Nat.add_sub_of_le hd]
      change _ = 2^d * (mesh^p * ∑ Q ∈ R.support, ‖R Q‖)
      rw [← hpow]; ring

theorem average_snoc {α : Type*} [Fintype α] [Nonempty α] {n : ℕ} (f : (Fin n → α) → α → ℝ) :
    average (fun σ : Fin (n+1) → α => f (fun i => σ i.castSucc) (σ (Fin.last n))) =
      average (fun τ : Fin n → α => average (f τ)) := by
  let e := Fin.snocEquiv (fun _ : Fin (n+1) => α)
  rw [average,← e.sum_comp,Fintype.sum_prod_type]
  have hsum :
      (∑ x : α, ∑ τ : Fin n → α, f (fun i => (e (x,τ)) i.castSucc) ((e (x,τ)) (Fin.last n))) =
        ∑ τ : Fin n → α, ∑ x : α, f τ x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_congr rfl
    intro x _
    simp [e,Fin.snocEquiv]
  rw [hsum]
  simp only [average,← Finset.sum_div,Fintype.card_pi_const,pow_succ,Nat.cast_mul]
  field_simp

theorem average_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    average f ≤ average g := div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem average_coarsen {d p : ℕ} {G : Type*} [NormedAddCommGroup G] (hd : p ≤ d) (mesh : ℝ)
    (hm : 0 ≤ mesh) (R : Chain d p G) :
    average (fun δ : Shift d => mass (2*mesh) (coarsen δ R)) ≤ mass mesh R := by
  unfold average
  apply (div_le_iff₀ (by positivity)).mpr
  simpa [mul_comm] using coarsen_sum_mass hd mesh hm R

theorem iterCoarsen_mass {d p : ℕ} {G : Type*} [NormedAddCommGroup G] (hd : p ≤ d) (R : Chain d p G) (n : ℕ) :
    average (fun σ : Fin n → Shift d => mass (2^n) (iterCoarsen R n σ)) ≤ mass 1 R := by
  induction n with
  | zero => simp [average,iterCoarsen]
  | succ n ih =>
    simp only [iterCoarsen,pow_succ']
    rw [average_snoc (fun τ δ => mass (2*2^n) (coarsen δ (iterCoarsen R n τ)))]
    exact (average_mono (fun τ => average_coarsen hd _ (by positivity) (iterCoarsen R n τ))).trans ih

end FIFN
