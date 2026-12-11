module

public import FIFN.Proofs.Currents.CubicalCurrent
public import FIFN.Proofs.Filling.FlatNorm

/-! # Elementary properties of the two filling norms in the introduction -/
@[expose] public section
noncomputable section
open scoped ENNReal NNReal Classical
open Set
namespace FIFN.Euclidean

@[simp] theorem bdry_smul {d k} (c : ℝ) (T : Functional d (k+1)) : bdry (c • T) = c • bdry T := rfl

theorem mass_smul {d k} (c : ℝ) (T : Functional d k) : mass (c • T) = ENNReal.ofReal |c| * mass T := by
  simp only [mass,ENNReal.mul_iSup,LinearMap.smul_apply,smul_eq_mul,abs_mul,ENNReal.ofReal_mul (abs_nonneg _)]

theorem support_smul_subset {d k} (c : ℝ) (T : Functional d k) : support (c • T) ⊆ support T := by
  intro x hx
  by_contra hn
  obtain ⟨U,ho,hu,hU⟩ := (notMem_support_iff _ _).mp hn
  exact (notMem_support_iff _ _).mpr ⟨U,ho,hu,fun ω hω => by simp [hU ω hω]⟩ hx

theorem normal_smul {d k} (c : ℝ) {T : Functional d k} (hT : normal T) : normal (c • T) := by
  have hK := (support_compact hT).of_isClosed_subset (isClosed_support _) (support_smul_subset c T)
  have hf {p} {S : Functional d p} (hS : mass S ≠ ⊤) : mass (c • S) ≠ ⊤ := by
    rw [mass_smul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS
  cases k with
  | zero => exact ⟨hK,hf hT.2⟩
  | succ k => exact ⟨hK,hf hT.2.1,by rw [bdry_smul]; exact hf hT.2.2⟩

theorem normal_filling_le_integral {d k} (T : Functional d k) :
    fillingNorm normal T ≤ fillingNorm integral T := by
  refine le_iInf fun S => le_iInf fun hS => le_iInf fun hb => ?_
  exact filling_le_of_competitor S (normal_of_integral hS) hb

theorem normal_flat_le_integral {d k} (T : Functional d k) :
    flatNorm normal T ≤ flatNorm integral T := by
  refine le_iInf fun S => le_iInf fun hS => ?_
  exact flat_le_of_competitor T S (normal_of_integral hS)

theorem integral_filling_finite {d k} {T : Functional d k} (h : integralBoundary T) :
    fillingNorm integral T < ⊤ := by
  obtain ⟨S,hS,hb⟩ := h
  exact (filling_le_of_competitor S hS hb).trans_lt (lt_top_iff_ne_top.mpr (mass_finite (normal_of_integral hS)))

theorem fillingNorm_zero {d k} {A : Functional d (k+1) → Prop} (hA : A 0) :
    fillingNorm A (0 : Functional d k) = 0 := by
  simpa using (filling_le_of_competitor 0 hA bdry_zero)

private theorem normal_filling_smul_le {d k} (c : ℝ≥0) (hc : 0<c) (T : Functional d k) :
    fillingNorm normal ((c : ℝ) • T) ≤ (c : ℝ≥0∞) * fillingNorm normal T := by
  apply le_scaled_filling hc
  intro S hS hb
  have hm := filling_le_of_competitor ((c : ℝ) • S) (normal_smul c hS) (by rw [bdry_smul,hb])
  simpa [mass_smul,abs_of_nonneg c.property] using hm

/-- Real homogeneity of the normal filling norm, including the empty-competitor convention. -/
theorem normal_filling_smul {d k} (c : ℝ≥0) (T : Functional d k) :
    fillingNorm normal ((c : ℝ) • T) = (c : ℝ≥0∞)*fillingNorm normal T := by
  rcases eq_or_lt_of_le (show 0 ≤ c from bot_le) with hc | hc
  · subst c
    simp [fillingNorm_zero normal_zero]
  apply le_antisymm (normal_filling_smul_le c hc T)
  have rev := normal_filling_smul_le c⁻¹ (inv_pos.mpr hc) ((c : ℝ) • T)
  have he : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  simp only [NNReal.coe_inv,smul_smul,inv_mul_cancel₀ he,one_smul] at rev
  have hm := mul_le_mul_of_nonneg_left rev (show 0 ≤ (c : ℝ≥0∞) from bot_le)
  simpa only [←mul_assoc,←ENNReal.coe_mul,mul_inv_cancel₀ hc.ne',ENNReal.coe_one,one_mul] using hm

end FIFN.Euclidean
