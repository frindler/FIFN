module

public import FIFN.Proofs.Filling.Deformation

/-! # The cylinder and slicing argument for the flat norms (Section 4.2) -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal NNReal
open Set MeasureTheory
namespace FIFN
open Euclidean

def spaceTime {d : ℕ} (t : ℝ) (x : E d) : E (d+1) := WithLp.toLp 2 (Fin.cons t (fun i => x i))

/-- Testing the product of the oriented interval with a current. The contraction
with the positive time vector precedes the spatial arguments. -/
def Euclidean.isCylinder {d k : ℕ} (T : Functional d k) (U : Functional (d+1) (k+1)) : Prop :=
  ∀ ω : Test (d+1) (k+1), ∃ η : ℝ → Test d k,
    (∀ t x (v : Fin k → E d), (η t).val x v =
      ω.val (spaceTime t x) (Fin.cons (spaceTime 1 0) (fun i => spaceTime 0 (v i)))) ∧
    U ω = ∫ t in (0:ℝ)..1, T (η t)

/-- The product boundary formula and mass inequalities, followed by the projection
and integrated slice estimates used in the proof of Corollary 1.2. -/
def Intermediate.cylinderSlicing : Prop :=
  ∀ (d k : ℕ) (T : Functional d k), integral T →
    ∃ U : Functional (d+1) (k+1), Euclidean.isCylinder T U ∧ integral U ∧
      (∀ R : Functional d (k+1), normal R → ∃ X : Functional (d+1) (k+1), normal X ∧
        bdry X = bdry U ∧ Euclidean.mass X ≤ Euclidean.mass (T-bdry R) + 2*Euclidean.mass R) ∧
      (∀ S : Functional (d+1) (k+1), integral S → bdry S = bdry U →
        ∃ Q : ℝ → Functional d (k+1),
          (∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), integral (Q t) ∧ Euclidean.mass (Q t) ≤ Euclidean.mass S) ∧
          (∫⁻ t in Ioc (0:ℝ) 1, Euclidean.mass (T-bdry (Q t))) ≤ Euclidean.mass S)

theorem Euclidean.le_scaled_flat {d k : ℕ} {A : Functional d (k+1) → Prop} {T : Functional d k}
    {x : ℝ≥0∞} {c : ℝ≥0} (hc : 0 < c)
    (h : ∀ R, A R → x ≤ c * (Euclidean.mass (T-bdry R) + Euclidean.mass R)) : x ≤ c*flatNorm A T := by
  have hc₀ : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  simp only [flatNorm,ENNReal.mul_iInf_of_ne hc₀ ENNReal.coe_ne_top,le_iInf_iff]
  exact h

theorem flat_of_filling_and_slicing (h11 : Challenge.theorem1_1) (hsl : Intermediate.cylinderSlicing) : Challenge.corollary1_2 := by
  intro d k hd
  obtain ⟨C,hC,h11⟩ := h11 (d+1) k (by omega)
  refine ⟨4*C,by positivity,?_⟩
  intro T hT
  obtain ⟨U,_,hU,hprod,hslice⟩ := hsl d k T hT
  have hI : flatNorm integral T ≤ (2:ℝ≥0)*fillingNorm integral (bdry U) := by
    apply Euclidean.le_scaled_filling (by norm_num : (0:ℝ≥0) < 2)
    intro S hs hb
    obtain ⟨Q,hQ,hsum⟩ := hslice S hs hb
    let μ := volume.restrict (Ioc (0:ℝ) 1)
    have hμ : μ univ = 1 := by simp [μ,Real.volume_Ioc]
    have hl : (∫⁻ _ : ℝ, flatNorm integral T ∂μ) ≤
        ∫⁻ t, Euclidean.mass (T-bdry (Q t)) + Euclidean.mass S ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hQ] with t ht
      exact (Euclidean.flat_le_of_competitor T (Q t) ht.1).trans (add_le_add le_rfl ht.2)
    rw [lintegral_add_right _ measurable_const,lintegral_const,hμ,mul_one,lintegral_const,hμ,mul_one] at hl
    change (∫⁻ t, Euclidean.mass (T-bdry (Q t)) ∂μ) ≤ _ at hsum
    simpa [two_mul] using hl.trans (add_le_add hsum (le_refl (Euclidean.mass S)))
  have hN : fillingNorm normal (bdry U) ≤ (2:ℝ≥0)*flatNorm normal T := by
    apply Euclidean.le_scaled_flat (by norm_num : (0:ℝ≥0) < 2)
    intro R hr
    obtain ⟨X,hX,hb,hm⟩ := hprod R hr
    apply ((Euclidean.filling_le_of_competitor X hX hb).trans hm).trans
    simp only [ENNReal.coe_ofNat,mul_add,two_mul,add_assoc]
    exact le_add_self
  have hu := h11 (bdry U) ⟨U,hU,rfl⟩
  calc
    _ ≤ _ := hI
    _ ≤ (2:ℝ≥0∞) * (C*fillingNorm normal (bdry U)) := mul_le_mul_of_nonneg_left hu zero_le
    _ ≤ (2:ℝ≥0∞) * (C*((2:ℝ≥0)*flatNorm normal T)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN zero_le) zero_le
    _ = _ := by simp only [ENNReal.coe_mul,ENNReal.coe_ofNat]; ring

end FIFN
