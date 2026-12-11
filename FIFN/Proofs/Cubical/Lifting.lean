module

public import FIFN.Proofs.Cubical.Cubical

/-! # Integral coefficients and the lifting reduction of Section 2.2 -/

@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

@[simp] theorem castInt_apply {d p : ℕ} (S : Chain d p ℤ) (Q : Cube d p) :
    castInt S Q = (S Q : ℝ) := rfl

@[simp] theorem modOne_apply {d p : ℕ} (R : Chain d p ℝ) (Q : Cube d p) :
    modOne R Q = (R Q : Circle) := rfl

theorem castInt_injective {d p : ℕ} : Function.Injective (castInt (d := d) (p := p)) := by
  intro A B h
  ext Q
  exact Int.cast_injective (α := ℝ) (show (A Q : ℝ) = (B Q : ℝ) from DFunLike.congr_fun h Q)

@[simp] theorem modOne_castInt {d p : ℕ} (R : Chain d p ℤ) : modOne (castInt R) = 0 := by
  ext Q
  change (((R Q : ℤ) : ℝ) : Circle) = 0
  exact (AddCircle.coe_eq_zero_iff _).mpr ⟨R Q, by simp⟩

theorem integral_iff_modOne_zero {d p : ℕ} (R : Chain d p ℝ) :
    (∃ S : Chain d p ℤ, castInt S = R) ↔ modOne R = 0 := by
  constructor
  · rintro ⟨S, rfl⟩; exact modOne_castInt S
  · intro h
    let S := R.mapRange (fun x : ℝ => ⌊x⌋) (by simp)
    refine ⟨S, ?_⟩
    ext Q
    have hQ : (R Q : Circle) = 0 := DFunLike.congr_fun h Q
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff _).mp hQ
    have he : (n : ℝ) = R Q := by simpa using hn
    change (⌊R Q⌋ : ℝ) = R Q
    rw [← he, Int.floor_intCast]

theorem l1_mapRange {α G H : Type*} [Zero G] [NormedAddCommGroup H]
    (f : G → H) (hf : f 0 = 0) (R : α →₀ G) :
    l1 (R.mapRange f hf) = R.sum (fun _ a => ‖f a‖) :=
  Finsupp.sum_mapRange_index (by simp)

@[simp] theorem mass_castInt {d p : ℕ} (h : ℝ) (S : Chain d p ℤ) : mass h (castInt S) = mass h S := by
  rw [mass_eq, mass_eq]
  congr 1
  change l1 (S.mapRange (fun n : ℤ => (n : ℝ)) (by simp)) = l1 S
  rw [l1_mapRange]
  simp only [Int.norm_cast_real, l1]

theorem mass_modOne_le {d p : ℕ} (h : ℝ) (hh : 0 ≤ h) (R : Chain d p ℝ) : mass h (modOne R) ≤ mass h R := by
  rw [mass_eq, mass_eq]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh _)
  change l1 (R.mapRange (fun x : ℝ => (x : Circle)) (by simp)) ≤ l1 R
  rw [l1_mapRange]
  exact Finsupp.sum_le_sum fun _ _ => QuotientAddGroup.norm_mk_le_norm

theorem mass_sub_le {d p : ℕ} {G : Type*} [NormedAddCommGroup G] (h : ℝ) (hh : 0 ≤ h) (R S : Chain d p G) :
    mass h (R-S) ≤ mass h R + mass h S := by
  simp only [mass_eq, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh _)
  simpa [sub_eq_add_neg] using l1_add_le R (-S)

/-- Theorem 1.5 implies Theorem 1.4. The sole hypothesis is the explicitly named lifting
challenge. In particular the witness obtained here is genuinely integer-valued. -/
theorem filling_of_lifting (hlift : Challenge.theorem1_5) : Challenge.theorem1_4 := by
  intro d k hkd
  obtain ⟨C, hC, hc⟩ := hlift d k hkd
  refine ⟨1+C, by linarith, ?_⟩
  intro T R hR
  have hcycle : boundary (modOne R) = 0 := by
    rw [modOne, boundary_mapCoeff]
    change modOne (boundary R) = 0
    rw [hR, modOne_castInt]
  obtain ⟨Z,hZ,hb,hm⟩ := hc (modOne R) hcycle
  obtain ⟨S,hS⟩ := (integral_iff_modOne_zero (R-Z)).mpr (by rw [map_sub, hZ, sub_self])
  refine ⟨S, castInt_injective ?_, ?_⟩
  · change mapCoeff _ (boundary S) = _
    rw [← boundary_mapCoeff]
    change boundary (castInt S) = _
    rw [hS, boundary_sub, hb, sub_zero, hR]
  · rw [← mass_castInt 1 S, hS]
    have := mass_modOne_le 1 (by norm_num) R
    have hz := hm.trans (mul_le_mul_of_nonneg_left this hC.le)
    linarith [mass_sub_le 1 (by norm_num) R Z]

/-- The shortest real representatives in the proof of Theorem 1.4 have exactly the circle mass. -/
theorem rep_norm (x : Circle) : ‖rep x‖ = ‖x‖ := by
  have h := (AddCircle.equivIco 1 (-(1/2 : ℝ)) x).property
  have hb : |rep x| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_one, abs_le]
    exact ⟨h.1, by change ((AddCircle.equivIco 1 _ x).val) ≤ _; linarith [h.2]⟩
  have he : ((rep x : ℝ) : Circle) = x := AddCircle.coe_equivIco
  simpa only [Real.norm_eq_abs, he] using
    ((AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).mpr hb).symm

def representativeChain {d p : ℕ} (R : Chain d p Circle) : Chain d p ℝ := R.mapRange rep rep_zero

@[simp] theorem modOne_representative {d p : ℕ} (R : Chain d p Circle) :
    modOne (representativeChain R) = R := by
  ext Q
  exact AddCircle.coe_equivIco

@[simp] theorem mass_representative {d p : ℕ} (mesh : ℝ) (R : Chain d p Circle) :
    mass mesh (representativeChain R) = mass mesh R := by
  rw [mass_eq, mass_eq, representativeChain, l1_mapRange]
  simp only [rep_norm, l1]

end FIFN
