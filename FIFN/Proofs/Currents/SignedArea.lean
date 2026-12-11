module

public import FIFN.Proofs.Currents.IntegerArea
public import Mathlib.MeasureTheory.Function.Floor

/-! # Oriented area with signed, almost-everywhere measurable integer weights -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
open MeasureTheory Set Filter
namespace FIFN.Euclidean

theorem signed_integer_area {k} (g : E k → E k) {L} (hg : LipschitzWith L g)
    (a : E k → ℤ) (ha : AEStronglyMeasurable (fun x => (a x : ℝ)) volume)
    (hi : Integrable (fun x => (a x : ℝ)*jacDet g x)) :
    ∃ b : E k → ℤ, Integrable (fun y => (b y : ℝ)) ∧
      (∫ y, |(b y : ℝ)|) ≤ (∫ x, |(a x : ℝ)*jacDet g x|) ∧
      ∀ (ψ : E k → ℝ), Measurable ψ → (∃ C : ℝ, ∀ x, |ψ x| ≤ C) →
        (∫ y, (b y : ℝ)*ψ y) = ∫ x, ((a x : ℝ)*jacDet g x)*ψ (g x) := by
  let m (x : E k) := ⌊ha.aemeasurable.mk (fun x => (a x : ℝ)) x⌋
  have hma : m =ᵐ[volume] a := by
    filter_upwards [ha.aemeasurable.ae_eq_mk] with x hx; simp [m,←hx]
  let w (x : E k) := if 0 ≤ jacDet g x then m x else -m x
  have hm : Measurable m := ha.aemeasurable.measurable_mk.floor
  have hw : Measurable w := hm.ite (measurableSet_le measurable_const (measurable_jacDet g)) hm.neg
  have he : (fun x => (w x : ℝ)*|jacDet g x|) =ᵐ[volume] (fun x => (a x : ℝ)*jacDet g x) := by
    filter_upwards [hma] with x hx
    by_cases hn : 0≤jacDet g x
    · simp [w,hn,hx,abs_of_nonneg hn]
    · simp [w,hn,hx,abs_of_neg (lt_of_not_ge hn)]
  obtain ⟨b,hb,hbm,hbt⟩ := unsigned_integer_area g hg w hw (hi.congr he.symm)
  refine ⟨b,hb,hbm.trans_eq (integral_congr_ae (he.fun_comp abs)),?_⟩
  intro ψ hψ hC
  exact (hbt ψ hψ hC).trans (integral_congr_ae (he.mul (EventuallyEq.rfl)))

end FIFN.Euclidean
