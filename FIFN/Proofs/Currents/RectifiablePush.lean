module

public import FIFN.Proofs.Currents.SmoothPush
public import FIFN.Proofs.Slicing.ProjectedRestriction

/-! # Integer rectifiability of localized smooth pushforwards in positive degree -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical RealInnerProductSpace Topology
open Set MeasureTheory Filter
namespace FIFN.Euclidean

/-- Uniform control of the exterior power as the derivative ranges over a bounded set. -/
theorem exterior_map_bound (n d k : ℕ) (K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ L : E n →L[ℝ] E d, ‖L‖ ≤ K → ∀ w : ⋀[ℝ]^k (E n), ‖exteriorPower.map k L.toLinearMap w‖ ≤ C * ‖w‖ := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let B := b.exteriorPower k
  let c (s : Set.powersetCard (Fin n) k) := LinearMap.toContinuousLinearMap (B.coord s)
  have cont (s : Set.powersetCard (Fin n) k) :
      Continuous (fun L : E n →L[ℝ] E d => ‖exteriorPower.map k L.toLinearMap (B s)‖) := by
    let u : Fin k → E n := b ∘ Set.powersetCard.ofFinEmbEquiv.symm s
    have hb : B s = exteriorPower.ιMulti ℝ k u := exteriorPower.basis_apply ..
    have H (L : E n →L[ℝ] E d) : ‖exteriorPower.map k L.toLinearMap (B s)‖ =
        Real.sqrt (Matrix.det (fun i j => inner ℝ (L (u i)) (L (u j)))) := by
      rw [hb,exteriorPower.map_apply_ιMulti,←Real.sqrt_sq (norm_nonneg _),←real_inner_self_eq_norm_sq,
        exteriorPower.inner_ιMulti_self]; rfl
    simp_rw [H]
    fun_prop
  choose A hA using fun s => (isCompact_closedBall (0 : E n →L[ℝ] E d) K).exists_bound_of_continuousOn (cont s).continuousOn
  refine ⟨∑ s, ‖c s‖ * |A s|,Finset.sum_nonneg (fun _ _ => by positivity),?_⟩
  intro L hL w
  have hLK : L ∈ Metric.closedBall 0 K := by simpa [Metric.mem_closedBall] using hL
  calc
    ‖exteriorPower.map k L.toLinearMap w‖ = ‖∑ s, (B.repr w s) • exteriorPower.map k L.toLinearMap (B s)‖ := by
      conv_lhs => rw [←B.sum_repr w]; simp only [map_sum,map_smul]
    _ ≤ ∑ s, ‖(B.repr w s) • exteriorPower.map k L.toLinearMap (B s)‖ := norm_sum_le _ _
    _ ≤ ∑ s, (‖c s‖*|A s|)*‖w‖ := by
      apply Finset.sum_le_sum
      intro s _
      have hbound : ‖exteriorPower.map k L.toLinearMap (B s)‖ ≤ |A s| := by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using (hA s L hLK).trans (le_abs_self _)
      rw [norm_smul,mul_right_comm ‖c s‖]
      exact mul_le_mul ((c s).le_opNorm w) hbound (norm_nonneg _) (by positivity)
    _ = _ := (Finset.sum_mul ..).symm

theorem frame_comp_smooth {n d k} {g : E n → E d} (hg : Differentiable ℝ g)
    {f : E k → E n} {x} (hf : DifferentiableAt ℝ f x) :
    frame (g ∘ f) x = fun i => fderiv ℝ g (f x) (frame f x i) := by
  funext i
  change fderiv ℝ (g ∘ f) x _ = _
  rw [fderiv_comp x (hg _) hf]; rfl

private def compactPull {n d k} (g : E n → E d) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) (ω : Test d (k+1)) : Test n (k+1) :=
  ⟨fun x => (ω.val (g x)).compContinuousLinearMap (fderiv ℝ g x),smooth_pullback hg ω,by
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    by_contra hn
    have he : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
    apply hx
    ext v
    change ω.val (g x) (fun i => fderiv ℝ g x (v i)) = 0
    apply (ω.val _).map_coord_zero 0
    rw [he.fderiv_eq]; simp⟩

/-- A smooth map carries a compactly supported integer-rectifiable current of
positive degree to an integer-rectifiable current when the cutoff is one near its support. -/
theorem rectifiable_pushWithCut {n d k} (f : E n → E d) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (χ : E n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ)
    {T : Functional n (k+1)} (hr : integerRectifiable T) (h1 : ∀ x ∈ support T, χ =ᶠ[𝓝 x] 1) :
    integerRectifiable (pushWithCut f hf χ hχ hc T) := by
  let g x := χ x • f x
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hχ.smul hf
  have hgc : HasCompactSupport g := hc.smul_right
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgc hg (by simp)
  obtain ⟨C,hC,hmap⟩ := exterior_map_bound n d (k+1) L
  obtain ⟨p,hp⟩ := exists_chartFamily hr
  have heval (ω : Test d (k+1)) :
      pushWithCut f hf χ hχ hc T ω = T (compactPull g hg hgc ω) := by
    apply eval_eq_of_local T (pullTest f hf χ hχ hc ω)
    intro x hx
    have he : g =ᶠ[𝓝 x] f := by
      filter_upwards [h1 x hx] with y hy
      change χ y • f y = f y
      rw [show χ y = 1 from hy,one_smul]
    filter_upwards [he,he.eventually_nhds,h1 x hx] with y hval hder hy
    change χ y • (ω.val (f y)).compContinuousLinearMap _ = (ω.val (g y)).compContinuousLinearMap _
    rw [show χ y = 1 from hy,one_smul,hval,(show g =ᶠ[𝓝 y] f from hder).fderiv_eq]
  let F i := g ∘ p.chart i
  have bound i : ∀ᵐ x ∂volume, paramArea (F i) (p.weight i) x ≤ C * paramArea (p.chart i) (p.weight i) x := by
    filter_upwards [(p.lipschitz i).choose_spec.ae_differentiableAt] with x hx
    have H := hmap _ (norm_fderiv_le_of_lipschitz ℝ (x₀ := p.chart i x) hL) (exteriorPower.ιMulti ℝ (k+1) (frame (p.chart i) x))
    rw [exteriorPower.map_apply_ιMulti,wedgeNorm_eq_jacobian] at H
    have hj : jacobian (F i) x ≤ C * jacobian (p.chart i) x := by
      rw [←wedgeNorm_eq_jacobian,show frame (F i) x = _ from frame_comp_smooth (hg.differentiable (by simp)) hx]
      exact H
    simpa only [paramArea,mul_left_comm C] using mul_le_mul_of_nonneg_left hj (abs_nonneg ((p.weight i x):ℝ))
  have hi i : Integrable (paramArea (F i) (p.weight i)) := by
    apply ((p.area_integrable i).const_mul C).mono' ((p.weight_integrable i).1.norm.mul (measurable_jacobian _).aestronglyMeasurable)
    filter_upwards [bound i] with x hx
    simpa only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_abs,
      abs_of_nonneg (show 0 ≤ jacobian (F i) x from Real.sqrt_nonneg _),paramArea] using hx
  refine ⟨F,p.weight,fun i => ⟨_,hL.comp (p.lipschitz i).choose_spec⟩,p.weight_integrable,hi,?_,?_⟩
  · apply Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) _ (p.area_summable.mul_left C)
    intro i
    rw [←integral_const_mul]
    exact integral_mono_ae (hi i) ((p.area_integrable i).const_mul C) (bound i)
  · intro ω
    rw [heval,←hp]
    apply (p.integrand_summable (compactPull g hg hgc ω)).hasSum.congr_fun
    intro i
    apply integral_congr_ae
    filter_upwards [(p.lipschitz i).choose_spec.ae_differentiableAt] with x hx
    simp only [F,frame_comp_smooth (hg.differentiable (by simp)) hx]
    rfl

end FIFN.Euclidean
