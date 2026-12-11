module

public import FIFN.Statements.Deformation
public import FIFN.Proofs.Deformation.LineDeformation
public import FIFN.Proofs.Cubical.CellularLifts
public import FIFN.Proofs.Currents.CubicalMass

/-! # Pointwise deformation and the top-dimensional case with cubical boundary -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal NNReal
open Set
namespace FIFN
open FIFN.Euclidean

theorem deformationAt_of_dimension_lt {d k} (hd : d < k+1) (ε : ℝ≥0) (R : Functional d (k+1)) :
    Challenge.deformationAt 1 ε R := by
  rw [current_eq_zero_of_dimension_lt hd R]
  exact ⟨0,0,0,0,by simpa using chainCurrent_represents (ε:ℝ) (0 : Chain d (k+1) ℝ),
    integral_zero,normal_zero,by simp,by simp,by simp,by simp,by simp,by simp [support_zero]⟩

/-- Proposition 4.1 in ambient dimension one, with all quantifiers and the
additional support estimate. -/
theorem proposition4_1_line (k : ℕ) (R : Functional 1 (k+1)) (ε : ℝ≥0)
    (hε : 0 < ε) (hR : normal R) (hT : integral (bdry R)) : Challenge.deformationAt 1 ε R := by
  cases k with
  | succ k => exact deformationAt_of_dimension_lt (by omega) ε R
  | zero =>
    obtain ⟨A,Q,hQ,he,hP,hq,hb,hs⟩ := deformation_line R ε hε hR hT
    refine ⟨castInt A,_,Q,0,chainCurrent_represents _ _,hQ,normal_zero,by simpa using he,
      by simpa using hP,by simpa using hq,by simpa using hb,by simp,?_⟩
    simp only [support_zero,union_empty,Nat.cast_one,mul_one]
    exact hs.trans (Metric.cthickening_mono (by linarith [ε.2]) _)

namespace Euclidean

theorem chainCurrent_eq_zero_iff {d k} {h : ℝ} (hh : 0<h) (P : Chain d k ℝ) :
    chainCurrent h P = 0 ↔ P = 0 := by
  refine ⟨fun he => ?_,fun e => by simp [e]⟩
  by_contra hn
  have hp := mass_one_pos hn
  rw [mass_eq,one_pow,one_mul] at hp
  have hm := chainCurrent_mass hh P
  rw [he,mass_zero,FIFN.mass_eq] at hm
  exact (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hh _) hp)).ne' hm.symm

/-- In every positive ambient dimension a normal top-dimensional current with
integer cubical boundary is itself an integer grid current. -/
theorem top_grid_filling {k} {h : ℝ} (hh : 0<h) (R : Functional (k+1) (k+1)) (hR : normal R)
    (B : Chain (k+1) k ℤ) (hb : bdry R = chainCurrent h (castInt B)) :
    ∃ A : Chain (k+1) (k+1) ℤ, R = chainCurrent h (castInt A) := by
  cases k with
  | zero => exact line_grid_filling hh.le hR B hb
  | succ k =>
    have hz := congrArg bdry hb
    rw [bdry_bdry,chainCurrent_stokes] at hz
    have hc : boundary B = 0 := by
      apply castInt_injective
      rw [map_zero]
      have H := (chainCurrent_eq_zero_iff hh _).mp hz.symm
      simpa only [castInt,boundary_mapCoeff] using H
    obtain ⟨A,hA⟩ := cubical_cycle_bounds hc
    refine ⟨A,topFilling_unique hR (chainCurrent_normal hh.le _) ?_⟩
    simp only [hb,chainCurrent_stokes,castInt,boundary_mapCoeff,hA]

end Euclidean

/-- Once an integral correction straightens the boundary in top degree, the
corrected current is precisely a grid chain. No interior error is needed. -/
theorem top_deformation_of_boundary {k} {γ ε : ℝ≥0} (hγ : 1 ≤ γ) (hε : 0 < ε)
    {R Q : Functional (k+1) (k+1)} (hR : normal R) (hQ : integral Q)
    (B : Chain (k+1) k ℤ) (he : bdry R = chainCurrent ε (castInt B) + bdry Q)
    (hm : Euclidean.mass Q ≤ (γ : ℝ≥0∞) * ε * Euclidean.mass (bdry R))
    (hb : Euclidean.mass (chainCurrent ε (castInt B)) ≤ γ * Euclidean.mass (bdry R))
    (hs : support Q ⊆ Metric.cthickening (2*(k+1:ℕ)*(ε:ℝ)) (support R)) :
    Challenge.deformationAt γ ε R := by
  have hn : normal (R-Q) := sub_eq_add_neg R Q ▸ normal_add hR (normal_neg (normal_of_integral hQ))
  have hD : bdry (R-Q) = chainCurrent ε (castInt B) := by rw [bdry_sub,he,add_sub_cancel_right]
  obtain ⟨A,hA⟩ := top_grid_filling hε (R-Q) hn B hD
  refine ⟨castInt A,R-Q,Q,0,hA ▸ chainCurrent_represents _ _,hQ,normal_zero,by simp,
    ?_,hm,hD ▸ hb,by simp,?_⟩
  · have h1 : (1 : ℝ≥0∞) ≤ γ := by exact_mod_cast hγ
    calc
      Euclidean.mass (R-Q) ≤ Euclidean.mass R + Euclidean.mass Q := by
        simpa [sub_eq_add_neg] using Euclidean.mass_add R (-Q)
      _ ≤ γ * Euclidean.mass R + (γ:ℝ≥0∞)*ε*Euclidean.mass (bdry R) :=
        add_le_add (by simpa using mul_le_mul_of_nonneg_right h1 (show 0 ≤ Euclidean.mass R from zero_le)) hm
      _ = _ := by rw [mul_add,mul_assoc]
  · simp only [support_zero,union_empty,Nat.cast_add,Nat.cast_one] at hs ⊢
    apply union_subset _ hs
    rw [sub_eq_add_neg]
    exact (support_add_subset ..).trans (union_subset (Metric.self_subset_cthickening _) (support_neg Q ▸ hs))

theorem deformation_on_line : Challenge.deformationOnLine :=
  proposition4_1_line

end FIFN
