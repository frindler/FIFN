module

public import FIFN.Proofs.Currents.CurrentRestriction
public import FIFN.Proofs.Currents.SmoothPush
public import Mathlib.MeasureTheory.Measure.Support

/-! # The support of the mass measure of a current -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
namespace FIFN.Euclidean
namespace MassRepresentation

variable {d p : ℕ} {T : Functional d p} (m : MassRepresentation T)

/-- The minimal total mass of the representing measure forces it to be
concentrated on the support of the current. -/
theorem measure_compl_support : m.μ (support T)ᶜ = 0 := by
  let O := (support T)ᶜ
  have ho : IsOpen O := (isClosed_support T).isOpen_compl
  obtain ⟨f,hf,hsm,hr⟩ := ho.exists_contDiff_support_eq (n := (⊤:ℕ∞))
  let g (n : ℕ) (x : E d) := Real.smoothTransition ((n:ℝ)*f x-1)
  have hg (n) : ContDiff ℝ (⊤:ℕ∞) (g n) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hsm).sub contDiff_const)
  have h₁ (n x) : |g n x| ≤ 1 :=
    (abs_of_nonneg (Real.smoothTransition.nonneg _)).le.trans (Real.smoothTransition.le_one _)
  have hev (x : E d) : (fun n => g n x) =ᶠ[atTop] (fun _ => if x∈O then 1 else 0) := by
    by_cases hx : x∈O
    · have hp : 0 < f x := lt_of_le_of_ne (hr (mem_range_self x)).1 (by
        symm; exact (hf ▸ hx : x ∈ Function.support f))
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 / f x)] with n hn
      have hn' := (div_le_iff₀ hp).mp hn
      simp [g,hx,Real.smoothTransition.one_of_one_le (show 1 ≤ (n:ℝ)*f x-1 by linarith)]
    · have hz : f x = 0 := Function.notMem_support.mp (by rwa [hf])
      exact Eventually.of_forall fun n => by simp [g,hx,hz,Real.smoothTransition.zero_of_nonpos (by norm_num : (-1:ℝ)≤0)]
  have hzero : m.restrict O ho.measurableSet = 0 := by
    ext ω
    have H := m.restrict_limit O ho.measurableSet g hg h₁ (fun x => (hev x).trans (Eventually.of_forall fun _ => by split <;> simp_all)) ω
    apply tendsto_nhds_unique H
    apply tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    change 0 = T (multiplyTest (g n) (hg n) ω)
    rw [←map_zero T]
    apply eval_eq_of_local T
    intro x hx
    have hz : f x = 0 := Function.notMem_support.mp (by rw [hf]; exact not_not_intro hx)
    have hcont : Continuous (fun y => (n:ℝ)*f y-1) := (continuous_const.mul hsm.continuous).sub continuous_const
    have hx' : (n:ℝ)*f x-1 < 0 := by simp [hz]
    filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hx')] with y hy
    change 0 = Real.smoothTransition ((n:ℝ)*f y-1) • _
    rw [Real.smoothTransition.zero_of_nonpos hy.le,zero_smul]
  rw [←m.mass_restrict O ho.measurableSet,hzero,mass_zero]

theorem ae_mem_support : ∀ᵐ x ∂m.μ, x ∈ support T := by
  exact (ae_iff.mpr m.measure_compl_support)

/-- The action functional and any mass representation have exactly the same
closed support. -/
theorem measure_support_eq : m.μ.support = support T := by
  apply le_antisymm
  · intro x hx
    by_contra hn
    exact (Measure.mem_support_iff_forall x |>.mp hx _ ((isClosed_support T).isOpen_compl.mem_nhds hn)).ne'
      m.measure_compl_support
  · intro x hx
    by_contra hn
    apply (notMem_support_iff _ _).mpr ⟨_,m.μ.isClosed_support.isOpen_compl,hn,?_⟩ hx
    intro ω hω
    have h := m.restrict_eval_bound univ MeasurableSet.univ ω
    rw [m.restrict_univ,Measure.restrict_univ] at h
    have hz : ∫ y, ‖ω.val y‖ ∂m.μ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [m.μ.support_mem_ae] with y hy
      rw [image_eq_zero_of_notMem_tsupport (fun h => hω h hy),norm_zero]; rfl
    exact abs_eq_zero.mp (le_antisymm (hz ▸ h) (abs_nonneg _))

end MassRepresentation
end FIFN.Euclidean
