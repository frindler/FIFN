module

public import FIFN.Proofs.Slicing.TimeWedge
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Approximation of a projected slice by smooth tests in a thin time strip -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open MeasureTheory Filter Set
namespace FIFN.Euclidean

def transitionDensity := deriv Real.smoothTransition

theorem transitionDensity_smooth : ContDiff ℝ (⊤ : ℕ∞) transitionDensity :=
  (Real.smoothTransition.contDiff (n := ⊤)).deriv'

theorem transitionDensity_zero_left {s : ℝ} (hs : s ≤ 0) : transitionDensity s = 0 := by
  let D := (Real.smoothTransition.contDiff (n := 1)).differentiable_one.differentiableAt (x := s)
  have H : HasDerivWithinAt Real.smoothTransition 0 (Iic 0) s :=
    (hasDerivWithinAt_const s _ (0:ℝ)).congr_of_mem (fun y hy => Real.smoothTransition.zero_of_nonpos hy) hs
  exact (D.derivWithin (uniqueDiffOn_Iic 0 s hs)).symm.trans (H.derivWithin (uniqueDiffOn_Iic 0 s hs))

theorem transitionDensity_zero_right {s : ℝ} (hs : 1 ≤ s) : transitionDensity s = 0 := by
  let D := (Real.smoothTransition.contDiff (n := 1)).differentiable_one.differentiableAt (x := s)
  have H : HasDerivWithinAt Real.smoothTransition 0 (Ici 1) s :=
    (hasDerivWithinAt_const s _ (1:ℝ)).congr_of_mem (fun y hy => Real.smoothTransition.one_of_one_le hy) hs
  exact (D.derivWithin (uniqueDiffOn_Ici 1 s hs)).symm.trans (H.derivWithin (uniqueDiffOn_Ici 1 s hs))

theorem transitionDensity_compact : HasCompactSupport transitionDensity := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc 0 1) isCompact_Icc
  intro s hs
  exact ⟨le_of_not_ge (fun h => hs (transitionDensity_zero_left h)),le_of_not_ge (fun h => hs (transitionDensity_zero_right h))⟩

def stripTest {d k} (t : ℝ) (n : ℕ) (ω : Test d k) : Test (d+1) (k+1) :=
  let N : ℝ := (n:ℝ)+1
  let τ := timeCoord d
  let g (s : ℝ) := N * transitionDensity (N*(t-s))
  ⟨fun z => g (τ z) • timeWedge d k (ω.val (spaceProj d z)), by
    have hg : ContDiff ℝ (⊤:ℕ∞) g := contDiff_const.mul (transitionDensity_smooth.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
    refine ⟨(hg.comp τ.contDiff).smul ((timeWedge d k).contDiff.comp (ω.property.1.comp (spaceProj d).contDiff)),?_⟩
    apply HasCompactSupport.of_support_subset_isCompact ((isCompact_Icc.prod ω.property.2).image spaceTime_smooth.continuous)
    intro z hz
    refine ⟨(z 0,spaceProj d z),⟨(show z 0 ∈ Icc (t-1) t from ?_),subset_tsupport _ ?_⟩,spaceTime_recover z⟩
    · have hD : transitionDensity (N*(t-z 0)) ≠ 0 := by
        intro he; apply hz; change (N * transitionDensity (N*(t-z 0))) • _ = 0; rw [he,mul_zero,zero_smul]
      have h₁ := lt_of_not_ge (fun h => hD (transitionDensity_zero_left h))
      have h₂ := lt_of_not_ge (fun h => hD (transitionDensity_zero_right h))
      have hn : 1≤N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have ht := (mul_pos_iff_of_pos_left (by linarith : 0<N)).mp h₁
      exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hn ht.le],by linarith⟩
    · intro he; apply hz; change _ • timeWedge d k (ω.val (spaceProj d z)) = 0; rw [he,map_zero,smul_zero]⟩

theorem stripTest_agrees {d k} (ω : Test d k) (t : ℝ) (n : ℕ) (z : E (d+1)) (hz : 1<z 0+((n:ℝ)+1)) :
    (sliceTest t n ω).val z = (stripTest t n ω).val z := by
  let N : ℝ := (n:ℝ)+1
  have he : lowerTimeCut t n =ᶠ[𝓝 (z 0)] (fun s => Real.smoothTransition (N*(t-s))) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_id.add continuous_const)).mem_nhds hz] with u hu
    change 1 < u + ((n:ℝ)+1) at hu
    simp only [lowerTimeCut,Real.smoothTransition.one_of_one_le (le_of_lt hu),mul_one,N]
  have hinner : HasDerivAt (fun s => N*(t-s)) (-N) (z 0) := by
    convert! (((hasDerivAt_const (z 0) t).sub (hasDerivAt_id (z 0))).const_mul N) using 1; simp
  have hD := ((Real.smoothTransition.contDiff (n:=1)).differentiable_one.differentiableAt (x := N*(t-z 0))).hasDerivAt.comp (z 0) hinner
  rw [sliceTest_value,he.deriv_eq,show deriv (fun s => Real.smoothTransition (N*(t-s))) (z 0) = _ from hD.deriv]
  change -(transitionDensity _ * -N) • _ = (N * transitionDensity _) • _
  rw [mul_neg,neg_neg,mul_comm]; rfl

theorem eventually_stripTest_eval {d k} {S : Functional (d+1) (k+1)} (hc : IsCompact (support S)) :
    ∀ᶠ n : ℕ in atTop, ∀ t (ω : Test d k), S (stripTest t n ω) = S (sliceTest t n ω) := by
  obtain ⟨b,hb⟩ := (hc.image (timeCoord d).continuous).bddBelow
  obtain ⟨N,hN⟩ := exists_nat_gt (1-b)
  filter_upwards [eventually_ge_atTop N] with n hn t ω
  have hZ : S (stripTest t n ω - sliceTest t n ω) = 0 := by
    apply eval_zero_off_support
    apply Set.disjoint_left.mpr
    intro z hz hS
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
    have hlow : b ≤ z 0 := hb ⟨z,hS,rfl⟩
    have hin : 1<z 0+((n:ℝ)+1) := by
      have : (N:ℝ)≤n := by exact_mod_cast hn
      linarith
    have hopen : IsOpen {y : E (d+1) | 1 < y 0 + ((n:ℝ)+1)} :=
      isOpen_lt continuous_const ((timeCoord d).continuous.add continuous_const)
    filter_upwards [hopen.mem_nhds hin] with y hy
    change (stripTest t n ω).val y - (sliceTest t n ω).val y = 0
    rw [stripTest_agrees ω t n y hy,sub_self]
  exact sub_eq_zero.mp ((eval_test_sub S _ _).symm.trans hZ)

end FIFN.Euclidean
