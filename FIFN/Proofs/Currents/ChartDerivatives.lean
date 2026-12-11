module

public import FIFN.Proofs.Currents.InverseCharts
public import Mathlib.Analysis.Calculus.TangentCone.DimOne

/-! # Equality of chart differentials on measurable pieces -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical Topology
open MeasureTheory Set Filter
namespace FIFN.Euclidean

theorem ae_uniqueDiffWithinAt_real (u : Set ℝ) :
    ∀ᵐ t ∂volume, t∈u → UniqueDiffWithinAt ℝ u t := by
  have H := (countable_setOfPred_isolated_right_within (s := u)).ae_notMem (μ := (volume : Measure ℝ))
  filter_upwards [H] with t ht htu
  rw [uniqueDiffWithinAt_iff_accPt,accPt_principal_iff_nhdsWithin]
  have h : NeBot (𝓝[u ∩ Ioi t] t) := ⟨fun he => ht ⟨htu,he⟩⟩
  exact h.mono (nhdsWithin_mono _ (fun x hx => ⟨hx.1,ne_of_gt hx.2⟩))

theorem ae_fderiv_eq_on {k d} {f g : E k → E d} {B : Set (E k)} (hm : MeasurableSet B)
    {L K} (hf : LipschitzWith L f) (hg : LipschitzWith K g) (hfg : EqOn f g B) :
    ∀ᵐ x ∂volume, x∈B → fderiv ℝ f x = fderiv ℝ g x := by
  have ha (v : E k) : ∀ᵐ x ∂volume, x∈B → DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      fderiv ℝ f x v = fderiv ℝ g x v := by
    let A := (1 : ℝ →L[ℝ] ℝ).smulRight v
    let V := {x : E k | x∈B → DifferentiableAt ℝ f x → DifferentiableAt ℝ g x → fderiv ℝ f x v = fderiv ℝ g x v}
    have hV : MeasurableSet V := hm.imp ((measurableSet_of_differentiableAt ℝ f).imp
      ((measurableSet_of_differentiableAt ℝ g).imp (measurableSet_eq_fun
        ((ContinuousLinearMap.apply ℝ (E d) v).continuous.measurable.comp (measurable_fderiv ℝ f))
        ((ContinuousLinearMap.apply ℝ (E d) v).continuous.measurable.comp (measurable_fderiv ℝ g)))))
    apply ae_mem_of_ae_add_linearMap_mem A.toLinearMap volume volume hV
    intro p
    let a (s : ℝ) := p+s • v
    let u := a ⁻¹' B
    filter_upwards [ae_uniqueDiffWithinAt_real u] with s hs
    intro hmem hdf hdg
    have ha : HasDerivAt a v s := by
      convert! (((hasDerivAt_id s).smul_const v).const_add p) using 1; simp
    have H := hdf.hasFDerivAt.comp_hasDerivAt s ha
    have J := hdg.hasFDerivAt.comp_hasDerivAt s ha
    apply UniqueDiffWithinAt.eq_deriv u (hs hmem) H.hasDerivWithinAt
    exact J.hasDerivWithinAt.congr_of_mem (fun r hr => hfg hr) hmem
  filter_upwards [ae_all_iff.mpr (fun i : Fin k => ha (EuclideanSpace.single i (1:ℝ))),hf.ae_differentiableAt,hg.ae_differentiableAt] with x hx hdf hdg hB
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.ext
  intro i
  simpa [EuclideanSpace.basisFun_apply] using hx i hB hdf hdg

end FIFN.Euclidean
