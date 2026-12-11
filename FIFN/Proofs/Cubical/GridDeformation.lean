module

public import FIFN.Proofs.Cubical.Prism
public import FIFN.Proofs.Cubical.CellularLifts
public import FIFN.Proofs.Cubical.Multiscale

/-! # Deformation of a finer dyadic chain with integral boundary -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

/-- The boundary homotopy takes integer coefficients even for a real input
chain. Both error estimates hold for every choice of the coordinate shifts. -/
theorem deform_axes {d k} (δ : Shift d) (A : Finset (Fin d)) (R : Chain d (k+1) ℝ)
    (T : Chain d k ℤ) (hb : boundary R = castInt T) :
    ∃ (Q : Chain d (k+1) ℤ) (X : Chain d (k+2) ℝ),
      R = partialPush δ A R + castInt Q + boundary X ∧
      l1 Q ≤ (2^A.card-1) * l1 T ∧ l1 X ≤ (2^A.card-1) * l1 R := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,0,by simp [partialPush_empty,boundary],by simp,by simp⟩
  | insert a A ha ih =>
    obtain ⟨Q,X,he,hQ,hX⟩ := ih
    let P := partialPush δ A R
    let U := partialPush δ A T
    have hPU : boundary P = castInt U := by
      dsimp [P,U]
      rw [boundary_partialPush,hb,cast_partialPush]
    have hh := dyadic_prism_homotopy a (δ a) P
    have hcast : castInt (sweep a (δ a) U) = sweep a (δ a) (boundary P) := by
      rw [hPU]; exact mapCoeff_sweep (Int.castAddHom ℝ) ..
    refine ⟨Q-sweep a (δ a) U,X-sweep a (δ a) P,?_,?_,?_⟩
    · rw [←partialPush_insert δ ha,map_sub,boundary_sub,hcast]
      change R = axisPush a (δ a) P + _ + _
      rw [show axisPush a (δ a) P = boundary (sweep a (δ a) P) + sweep a (δ a) (boundary P) + P from (eq_sub_iff_add_eq.mp hh).symm]
      convert! he using 1; abel
    · rw [Finset.card_insert_of_notMem ha,pow_succ']
      have h := l1_add_le Q (-sweep a (δ a) U)
      rw [l1_neg] at h
      rw [sub_eq_add_neg]
      linarith [(l1_sweep a (δ a) U).trans (l1_partialPush δ A T)]
    · rw [Finset.card_insert_of_notMem ha,pow_succ']
      have h := l1_add_le X (-sweep a (δ a) P)
      rw [l1_neg] at h
      rw [sub_eq_add_neg]
      linarith [(l1_sweep a (δ a) P).trans (l1_partialPush δ A R)]

theorem deform_dyadic_step {d k} (δ : Shift d) (R : Chain d (k+1) ℝ)
    (T : Chain d k ℤ) (hb : boundary R = castInt T) (h : ℝ) (hh : 0≤h) :
    ∃ (Q : Chain d (k+1) ℤ) (X : Chain d (k+2) ℝ),
      R = subdivide 2 (coarsen δ R) + castInt Q + boundary X ∧
      mass h Q ≤ (2^d-1)*h*mass h T ∧ mass h X ≤ (2^d-1)*h*mass h R := by
  obtain ⟨Q,X,he,hq,hx⟩ := deform_axes δ Finset.univ R T hb
  simp only [partialPush_univ,Finset.card_univ,Fintype.card_fin] at he hq hx
  refine ⟨Q,X,he,?_,?_⟩
  · rw [mass_eq,mass_eq]
    exact (mul_le_mul_of_nonneg_left hq (pow_nonneg hh _)).trans_eq (by rw [pow_succ]; ring)
  · rw [mass_eq,mass_eq]
    exact (mul_le_mul_of_nonneg_left hx (pow_nonneg hh _)).trans_eq (by rw [pow_succ]; ring)

/-- Sum of the filling costs over the successive dyadic meshes. -/
def dyadicCost {d p} {G : Type*} [NormedAddCommGroup G] (V : Chain d p G) :
    (n : ℕ) → (Fin n → Shift d) → ℝ
  | 0, _ => 0
  | j+1, σ => dyadicCost V j (fun i => σ i.castSucc) +
      2^j * mass (2^j) (iterCoarsen V j (fun i => σ i.castSucc))

theorem average_dyadicCost {d p} {G : Type*} [NormedAddCommGroup G] (hp : p ≤ d)
    (V : Chain d p G) (n : ℕ) :
    average (dyadicCost V n) ≤ (2^n-1)*mass 1 V := by
  induction n with
  | zero => simp [dyadicCost,average_const]
  | succ j ih =>
    change average (fun σ : Fin (j+1) → Shift d => dyadicCost V j (fun i => σ i.castSucc) +
      2^j * mass (2^j) (iterCoarsen V j (fun i => σ i.castSucc))) ≤ _
    rw [average_snoc (fun τ (_ : Shift d) => dyadicCost V j τ +
        2^j * mass (2^j) (iterCoarsen V j τ))]
    simp only [average_const,average_add,average_mul,pow_succ']
    have hm := mul_le_mul_of_nonneg_left (iterCoarsen_mass hp V j) (by positivity : 0 ≤ (2:ℝ)^j)
    linarith

theorem boundary_iterCoarsen_cast {d k} {R : Chain d (k+1) ℝ} {T : Chain d k ℤ}
    (hb : boundary R = castInt T) (n : ℕ) (σ : Fin n → Shift d) :
    boundary (iterCoarsen R n σ) = castInt (iterCoarsen T n σ) := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    simp only [iterCoarsen,boundary_coarsen,ih,castInt,coarsen_mapCoeff]

/-- Deformation onto a prescribed dyadic level. The two errors live on the
original mesh, and the boundary correction retains integral coefficients. -/
theorem deform_dyadic {d k} (R : Chain d (k+1) ℝ) (T : Chain d k ℤ)
    (hb : boundary R = castInt T) (n : ℕ) (σ : Fin n → Shift d) :
    ∃ (Q : Chain d (k+1) ℤ) (X : Chain d (k+2) ℝ),
      R = subdivide (2^n) (iterCoarsen R n σ) + castInt Q + boundary X ∧
      mass 1 Q ≤ (2^d-1)*dyadicCost T n σ ∧
      mass 1 X ≤ (2^d-1)*dyadicCost R n σ := by
  induction n with
  | zero => exact ⟨0,0,by simp [iterCoarsen,boundary],by simp [dyadicCost,mass_eq],by simp [dyadicCost,mass_eq]⟩
  | succ j ih =>
    let τ (i : Fin j) := σ i.castSucc
    let δ := σ (Fin.last j)
    let Y := iterCoarsen R j τ
    let U := iterCoarsen T j τ
    obtain ⟨Q,X,h0,hq,hx⟩ := ih τ
    obtain ⟨Q',X',h1,hq',hx'⟩ := deform_dyadic_step δ Y U
      (boundary_iterCoarsen_cast hb j τ) (2^j) (by positivity)
    refine ⟨Q + subdivide (2^j) Q', X + subdivide (2^j) X',?_,?_,?_⟩
    · have he := congrArg (subdivide (2^j)) h1
      simp only [subdivide_add,subdivide_comp,castInt,subdivide_mapCoeff,← boundary_subdivide] at he
      change R = subdivide (2^j) Y + castInt Q + boundary X at h0
      rw [he] at h0
      simp only [iterCoarsen,map_add,boundary_add,pow_succ']
      dsimp only [Y,δ,τ,castInt] at h0 ⊢
      convert! h0 using 1; abel
    · have hs := mass_subdivide_le (2^j) Q'
      simp only [Nat.cast_pow,Nat.cast_ofNat] at hs
      have ha := mass_add_le (by norm_num : (0:ℝ) ≤ 1) Q (subdivide (2^j) Q')
      change _ ≤ _ * (dyadicCost T j τ + 2^j * mass (2^j) U)
      linarith
    · have hs := mass_subdivide_le (2^j) X'
      simp only [Nat.cast_pow,Nat.cast_ofNat] at hs
      have ha := mass_add_le (by norm_num : (0:ℝ) ≤ 1) X (subdivide (2^j) X')
      change _ ≤ _ * (dyadicCost R j τ + 2^j * mass (2^j) Y)
      linarith

theorem dyadicCost_nonneg {d p} {G : Type*} [NormedAddCommGroup G]
    (V : Chain d p G) (n : ℕ) (σ : Fin n → Shift d) : 0 ≤ dyadicCost V n σ := by
  induction n with
  | zero => exact le_rfl
  | succ j ih => exact add_nonneg (ih _) (mul_nonneg (by positivity) (mass_nonneg (by positivity) _))

/-- One choice controls every one of a finite list of nonnegative costs.
A vanishing mean bound forces that cost to vanish at every point. -/
theorem simultaneous_average {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (f : ι → α → ℝ) (b : ι → ℝ) (hp : ∀ i a, 0 ≤ f i a)
    (hb : ∀ i, average (f i) ≤ b i) :
    ∃ a, ∀ i, f i a ≤ Fintype.card ι * b i := by
  classical
  let w i := if b i = 0 then 1 else (b i)⁻¹
  have hbp i : 0 ≤ b i := (average_nonneg (hp i)).trans (hb i)
  have hw i : 0 ≤ w i := by
    dsimp [w]; split
    · norm_num
    · exact inv_nonneg.mpr (hbp i)
  have hscaled i : w i * average (f i) ≤ 1 := by
    by_cases h : b i = 0
    · simpa [w,h] using (hb i).trans (by rw [h]; norm_num : b i ≤ 1)
    · exact (mul_le_mul_of_nonneg_left (hb i) (hw i)).trans_eq (by simp [w,h])
  let g a := ∑ i, w i * f i a
  have hsum : average g ≤ Fintype.card ι := by
    have eq : average g = ∑ i, w i * average (f i) := by
      simp only [g,average]
      rw [Finset.sum_comm,Finset.sum_div]
      simp only [← Finset.mul_sum,mul_div_assoc]
    rw [eq]
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ => hscaled i)
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  have hmin := (average_mono (f := fun _ : α => g a) (g := g) (fun x => ha x (Finset.mem_univ _))).trans hsum
  rw [average_const] at hmin
  refine ⟨a,fun i => ?_⟩
  by_cases h : b i = 0
  · have htot := hb i
    rw [average,h,div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card α),zero_mul] at htot
    simpa [h] using (Finset.single_le_sum (fun x (_ : x ∈ (Finset.univ : Finset α)) => hp i x) (Finset.mem_univ a)).trans htot
  · have hle : w i * f i a ≤ g a := Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (hp j a)) (Finset.mem_univ i)
    have hn := hle.trans hmin
    rw [show w i = (b i)⁻¹ by simp [w,h],← div_eq_inv_mul] at hn
    exact (div_le_iff₀ (lt_of_le_of_ne (hbp i) (Ne.symm h))).mp hn

/-- The cubical deformation estimates at an arbitrary dyadic scale. The same
coarse chain and the same two corrections satisfy all four inequalities. -/
theorem dyadic_deformation_estimates {d k} (hd : k+1 ≤ d)
    (R : Chain d (k+1) ℝ) (T : Chain d k ℤ) (hb : boundary R = castInt T) (n : ℕ) :
    ∃ (P : Chain d (k+1) ℝ) (B : Chain d k ℤ)
      (Q : Chain d (k+1) ℤ) (X : Chain d (k+2) ℝ),
      R = subdivide (2^n) P + castInt Q + boundary X ∧ boundary P = castInt B ∧
      mass (2^n) P ≤ 4*mass 1 R ∧ mass (2^n) B ≤ 4*mass 1 T ∧
      mass 1 Q ≤ 4*(2^d-1)*(2^n-1)*mass 1 T ∧
      mass 1 X ≤ 4*(2^d-1)*(2^n-1)*mass 1 R := by
  let f : Fin 4 → (Fin n → Shift d) → ℝ :=
    ![fun σ => mass (2^n) (iterCoarsen R n σ), fun σ => mass (2^n) (iterCoarsen T n σ),
      dyadicCost T n,dyadicCost R n]
  let b : Fin 4 → ℝ := ![mass 1 R,mass 1 T,(2^n-1)*mass 1 T,(2^n-1)*mass 1 R]
  have hp i σ : 0 ≤ f i σ := by
    fin_cases i
    · exact mass_nonneg (by positivity) _
    · exact mass_nonneg (by positivity) _
    · exact dyadicCost_nonneg T n σ
    · exact dyadicCost_nonneg R n σ
  have hm i : average (f i) ≤ b i := by
    fin_cases i
    · exact iterCoarsen_mass hd R n
    · exact iterCoarsen_mass (by omega) T n
    · exact average_dyadicCost (by omega) T n
    · exact average_dyadicCost hd R n
  obtain ⟨σ,hσ⟩ := simultaneous_average f b hp hm
  obtain ⟨Q,X,he,hQ,hX⟩ := deform_dyadic R T hb n σ
  have hD : 0 ≤ (2:ℝ)^d-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hq : dyadicCost T n σ ≤ 4*((2^n-1)*mass 1 T) := by simpa [f,b] using hσ 2
  have hx : dyadicCost R n σ ≤ 4*((2^n-1)*mass 1 R) := by simpa [f,b] using hσ 3
  refine ⟨_,_,Q,X,he,boundary_iterCoarsen_cast hb n σ,?_,?_,?_,?_⟩
  · simpa [f,b] using hσ 0
  · simpa [f,b] using hσ 1
  · exact hQ.trans ((mul_le_mul_of_nonneg_left hq hD).trans_eq (by ring))
  · exact hX.trans ((mul_le_mul_of_nonneg_left hx hD).trans_eq (by ring))

end FIFN
