module

public import FIFN.Proofs.Cubical.Subdivision
public import FIFN.Proofs.Cubical.BoundarySquared

/-! # The half-integral subgroup and the multiscale construction of Proposition 3.1 -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

def twiceIntegral {d p : ℕ} (R : Chain d p ℝ) := ∃ T : Chain d p ℤ, R+R = castInt T

theorem half_add_self : half+half = 0 := by rw [add_eq_zero_iff_eq_neg,neg_half]

theorem half_of_double_zero (x : Circle) (hx : x+x = 0) : x = 0 ∨ x = half := by
  have hz : (((rep x + rep x : ℝ) : Circle)) = 0 := by simpa using hx
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
  have he : (n:ℝ) = rep x + rep x := by simpa using hn
  have hm := rep_mem x
  have hl : (-1:ℤ) ≤ n := by exact_mod_cast (show (-1:ℝ) ≤ n by linarith [hm.1])
  have hu : n < (1:ℤ) := by exact_mod_cast (show (n:ℝ) < 1 by linarith [hm.2])
  rcases (show n = 0 ∨ n = -1 by omega) with h | h
  · left; rw [← coe_rep x,show rep x = 0 by rw [h] at he; norm_num at he; linarith]; rfl
  · right; rw [← coe_rep x,show rep x = -(1/2) by rw [h] at he; norm_num at he; linarith]; exact neg_half

theorem twiceIntegral_iff {d p : ℕ} (R : Chain d p ℝ) : twiceIntegral R ↔ halfResidue (modOne R) := by
  constructor
  · rintro ⟨T,hT⟩ Q
    apply half_of_double_zero
    have h := congrArg modOne hT
    rw [map_add,modOne_castInt] at h
    exact DFunLike.congr_fun h Q
  · intro h
    obtain ⟨T,hT⟩ := (integral_iff_modOne_zero (R+R)).mpr (by
      rw [map_add]; ext Q
      rcases h Q with hQ | hQ
      · simp [hQ]
      · simpa only [Finsupp.add_apply,hQ,Finsupp.zero_apply] using half_add_self)
    exact ⟨T,hT.symm⟩

theorem twiceIntegral_add {d p : ℕ} {R S : Chain d p ℝ} (hr : twiceIntegral R) (hs : twiceIntegral S) :
    twiceIntegral (R+S) := by
  obtain ⟨A,hA⟩ := hr; obtain ⟨B,hB⟩ := hs
  exact ⟨A+B,by rw [map_add,← hA,← hB]; abel⟩

theorem twiceIntegral_sub {d p : ℕ} {R S : Chain d p ℝ} (hr : twiceIntegral R) (hs : twiceIntegral S) :
    twiceIntegral (R-S) := by
  obtain ⟨A,hA⟩ := hr; obtain ⟨B,hB⟩ := hs
  exact ⟨A-B,by rw [map_sub,← hA,← hB]; abel⟩

theorem twiceIntegral_boundary {d k : ℕ} {R : Chain d (k+1) ℝ} (h : twiceIntegral R) :
    twiceIntegral (boundary R) := by
  obtain ⟨T,hT⟩ := h
  refine ⟨boundary T,?_⟩
  rw [← boundary_add,hT,castInt,boundary_mapCoeff]; rfl

theorem twiceIntegral_coarsen {d p : ℕ} {R : Chain d p ℝ} (h : twiceIntegral R) (δ : Shift d) :
    twiceIntegral (coarsen δ R) := by
  obtain ⟨T,hT⟩ := h
  exact ⟨coarsen δ T,by rw [← coarsen_add,hT,castInt,coarsen_mapCoeff]⟩

theorem twiceIntegral_subdivide {d p : ℕ} {R : Chain d p ℝ} (h : twiceIntegral R) (m : ℕ) :
    twiceIntegral (subdivide m R) := by
  obtain ⟨T,hT⟩ := h
  exact ⟨subdivide m T,by rw [← subdivide_add,hT,castInt,subdivide_mapCoeff]⟩

theorem twiceIntegral_round_diff {d p : ℕ} {s : ℝ} (hs : 0 ≤ s) (R : Chain d p ℝ) :
    twiceIntegral (R-roundReal s R) := by
  rw [twiceIntegral_iff,map_sub]
  intro Q
  simpa only [Finsupp.sub_apply,modOne_apply,roundReal,rounded_apply hs] using roundAt_halfResidue (s := s) (R Q : Circle)

theorem twiceIntegral_commutator {d p : ℕ} {s : ℝ} (hs : 0 ≤ s) (δ : Shift d) (Y : Chain d p ℝ) :
    twiceIntegral (coarsen δ (roundReal s Y) - roundReal s (coarsen δ Y)) := by
  have H := twiceIntegral_sub (twiceIntegral_round_diff hs (coarsen δ Y)) (twiceIntegral_coarsen (twiceIntegral_round_diff hs Y) δ)
  have he : coarsen δ (Y-roundReal s Y) = coarsen δ Y - coarsen δ (roundReal s Y) := by simp only [← coarsenHom_apply,map_sub]
  rwa [he,sub_sub_sub_cancel_left] at H

theorem twiceIntegral_round_boundary {d k : ℕ} {s : ℝ} (hs : 0 ≤ s) {Y : Chain d (k+1) ℝ} (hb : boundary (modOne Y) = 0) :
    twiceIntegral (boundary (roundReal s Y)) := by
  have hz : modOne (boundary Y) = 0 := (boundary_mapCoeff _ Y).symm.trans hb
  obtain ⟨T,ht⟩ := (integral_iff_modOne_zero _).mpr hz
  have h : twiceIntegral (boundary Y) := ⟨T+T,by rw [map_add,ht]⟩
  have H := twiceIntegral_sub h (twiceIntegral_boundary (twiceIntegral_round_diff hs Y))
  rwa [boundary_sub,sub_sub_cancel] at H

theorem mass_add_le {d p : ℕ} {G : Type*} [NormedAddCommGroup G] {h : ℝ} (hh : 0 ≤ h) (R S : Chain d p G) :
    mass h (R+S) ≤ mass h R + mass h S := by
  simp only [mass_eq,← mul_add]
  exact mul_le_mul_of_nonneg_left (l1_add_le R S) (pow_nonneg hh _)

end FIFN
