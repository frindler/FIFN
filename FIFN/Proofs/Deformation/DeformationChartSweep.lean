module
public import FIFN.Proofs.Deformation.SmoothDeformationIntegrality
public import FIFN.Proofs.Deformation.DeformationHomotopyLimit

/-! # The straight sweep of a parametrized current

The time derivative gives precisely the displacement. Only the spatial
directions contribute powers of the distortion to the area estimate.
-/
@[expose] public section
noncomputable section
open scoped BigOperators Classical NNReal ENNReal Topology TensorProduct
open Set Filter MeasureTheory
namespace FIFN.Euclidean

def sweptChart {d k} (p q : E k → E d) (z : E (k+1)) : E d :=
  p (spaceProj k z)+z 0 • (q (spaceProj k z)-p (spaceProj k z))

theorem sweptChart_frame {d k} {p q : E k → E d} {z : E (k+1)}
    (hp : DifferentiableAt ℝ p (spaceProj k z)) (hq : DifferentiableAt ℝ q (spaceProj k z)) :
    frame (sweptChart p q) z = Fin.cons (q (spaceProj k z)-p (spaceProj k z)) (fun i =>
      frame p (spaceProj k z) i + z 0 • (frame q (spaceProj k z) i-frame p (spaceProj k z) i)) := by
  let τ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (k+1)) 0
  have h := hp.hasFDerivAt.comp (f := spaceProj k) z (spaceProj k).hasFDerivAt
  have h' := h.add ((τ.hasFDerivAt (x := z)).smul ((hq.hasFDerivAt.comp (f := spaceProj k) z
    (spaceProj k).hasFDerivAt).sub h))
  funext i
  change fderiv ℝ (sweptChart p q) z _ = _
  rw [show fderiv ℝ (sweptChart p q) z = _ from h'.fderiv]
  cases i using Fin.cases with
  | zero =>
    have he : spaceProj k (EuclideanSpace.single 0 1) = 0 := by
      ext j; change EuclideanSpace.single (𝕜 := ℝ) 0 1 j.succ = 0; simp
    simp [τ,he]
  | succ i =>
    have he : spaceProj k (EuclideanSpace.single i.succ 1) = EuclideanSpace.single i 1 := by
      ext j; change EuclideanSpace.single (𝕜 := ℝ) i.succ 1 j.succ = _; simp
    simp [τ,he,frame]

theorem jacobian_sweptChart {d k} : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {f : E d → E d} (_hf : ContDiff ℝ (⊤:ℕ∞) f) (p : E k → E d) (z : E (k+1)),
    z 0 ∈ Icc (0:ℝ) 1 → DifferentiableAt ℝ p (spaceProj k z) →
    jacobian (deformationPath f ∘ productChart p) z ≤
      C * ‖f (p (spaceProj k z))-p (spaceProj k z)‖ *
      (max 1 ‖fderiv ℝ f (p (spaceProj k z))‖)^k * jacobian p (spaceProj k z) := by
  obtain ⟨A,hA,ha⟩ := exterior_cons_bound d k
  obtain ⟨B,hB,hb⟩ := exterior_distortion_degree d d k
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro f hf p z ht hp
  let x := spaceProj k z
  let u := f (p x)-p x
  let L := fderiv ℝ f (p x)
  let M := max 1 ‖L‖
  let D := deformationSpatialDerivative (z 0) L
  have he : frame (f ∘ p) x = L ∘ frame p x := by
    funext i; rw [frame,fderiv_comp x (hf.differentiable (by simp) _) hp]; rfl
  have hs : frame (deformationPath f ∘ productChart p) z =
      Fin.cons u (D ∘ frame p x) := by
    change frame (sweptChart p (f ∘ p)) z = _
    rw [sweptChart_frame hp ((hf.differentiable (by simp) _).comp _ hp)]
    change Fin.cons (α := fun _ : Fin (k+1) => E d) u (fun i => frame p x i + z 0 • (frame (f ∘ p) x i - frame p x i)) = _
    rw [he]
    congr 1
    funext i; exact (deformationSpatialDerivative_apply ..).symm
  rw [←wedgeNorm_eq_jacobian,hs,←wedgeNorm_eq_jacobian]
  have hL := hb D M (zero_lt_one.trans_le (le_max_left ..)) (deformationSpatialDerivative_norm ht L) (frame p x)
  apply (ha u _).trans
  exact (mul_le_mul_of_nonneg_left hL (mul_nonneg hA (norm_nonneg _))).trans_eq (by dsimp [u,M,L,x]; ring)

/-- A globally Lipschitz parametrization agrees with the straight sweep near
every point whose time and displacement lie in the prescribed compact bounds. -/
theorem exists_lipschitz_sweptChart {d k} {p q : E k → E d} {L M : ℝ≥0}
    (hp : LipschitzWith L p) (hq : LipschitzWith M q) (r : ℝ) :
    ∃ (g : E (k+1) → E d) (A : ℝ≥0), LipschitzWith A g ∧
      ∀ z : E (k+1), z 0 ∈ Icc (0:ℝ) 1 → ‖q (spaceProj k z)-p (spaceProj k z)‖ ≤ r →
        g =ᶠ[𝓝 z] sweptChart p q := by
  let m (z : E (d+1)) := z 0 • spaceProj d z
  have hm : ContDiff ℝ (⊤:ℕ∞) m := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d+1)) 0).contDiff.smul (spaceProj d).contDiff
  let K := Function.uncurry spaceTime '' (Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:E d) r)
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall _ _)).image spaceTime_smooth.continuous
  obtain ⟨G,_,⟨B,hB⟩,he⟩ := deformation_smooth_extension_on_compact hm K hK
  let v := fun x => q x-p x
  obtain ⟨J,hJ⟩ := productChart_lipschitz (hq.sub hp)
  refine ⟨fun z => p (spaceProj k z)+G (productChart v z),_,
    (hp.comp (spaceProj k).lipschitzWith).add (hB.comp hJ),?_⟩
  intro z ht hr
  have hmem : productChart v z ∈ K := ⟨(z 0,v (spaceProj k z)),⟨ht,by simpa [v,Metric.mem_closedBall] using hr⟩,rfl⟩
  exact (Filter.EventuallyEq.rfl (f := fun z => p (spaceProj k z))).add
    ((he _ hmem).comp_tendsto hJ.continuous.continuousAt)

namespace ChartFamily

def productPresentation {d k} (p : ChartFamily d k) : ChartFamily (d+1) (k+1) where
  chart i := productChart (p.chart i)
  weight i := slabWeight (p.weight i)
  lipschitz i := productChart_lipschitz (p.lipschitz i).choose_spec
  weight_integrable i := by simpa only [cast_slabWeight] using slabLift_integrable (p.weight_integrable i)
  area_integrable i := (slabLift_integrable (p.area_integrable i)).congr
    (productChart_area_ae (p.lipschitz i).choose_spec (p.weight i)).symm
  area_summable := p.area_summable.congr fun i =>
    ((integral_congr_ae (productChart_area_ae (p.lipschitz i).choose_spec (p.weight i))).trans
      (slabLift_integral _)).symm

theorem productPresentation_current {d k} (p : ChartFamily d k) (hm : mass p.current ≠ ⊤) :
    p.productPresentation.current = cylinder p.current hm := by
  ext ω
  let F (n) := chartTimePair ω (p.chart n) (p.weight n)
  have hi n : Integrable (F n) := chartTimePair_integrable ω (p.lipschitz n).choose_spec _ (p.weight_integrable n) (p.area_integrable n)
  obtain ⟨C,_,hb⟩ := chartTimePair_bound ω
  have hs : Summable (fun n => ∫ t, ‖∫ x, F n (t,x)‖) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _ (p.area_summable.mul_left C)
    intro n
    calc
      _ ≤ ∫ z, |F n z| := by
        rw [show (∫ z, |F n z|) = ∫ t, ∫ x, |F n (t,x)| from integral_prod _ (hi n).abs]
        exact integral_mono (hi n).integral_prod_left.norm (hi n).abs.integral_prod_left fun _ => norm_integral_le_integral_norm _
      _ ≤ ∫ z : ℝ × E k, unitTimeWindow z.1*(C*paramArea (p.chart n) (p.weight n) z.2) :=
        integral_mono (hi n).abs (unitTimeWindow_integrable.mul_prod ((p.area_integrable n).const_mul C)) (hb _ _)
      _ = _ := by
        change (∫ z : ℝ × E k, _ ∂volume.prod volume) = _
        rw [integral_prod_mul unitTimeWindow (fun x => C*paramArea (p.chart n) (p.weight n) x),unitTimeWindow_integral,one_mul,integral_const_mul]
  have H := hasSum_integral_of_summable_integral_norm (fun n => (hi n).integral_prod_left) hs
  have he (t : ℝ) : (∑' n, ∫ x, F n (t,x)) = unitTimeWindow t * p.current (timeTest (contractedForm d k) t ω) := by
    have h := ((p.integrand_summable (timeTest (contractedForm d k) t ω)).hasSum.mul_left (unitTimeWindow t)).tsum_eq
    simp only [F,chartTimePair,integral_const_mul]
    exact h
  have hpair (n) : (∫ z, p.productPresentation.integrand ω n z) = ∫ t, ∫ x, F n (t,x) :=
    productChart_pairing ω (p.lipschitz n).choose_spec (p.weight n) (hi n)
  change (∑' n, ∫ z, p.productPresentation.integrand ω n z) = _
  simp_rw [hpair]
  rw [H.tsum_eq]
  simp_rw [he]
  change _ = ∫ t in (0:ℝ)..1, _
  rw [intervalIntegral.integral_of_le zero_le_one,←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by by_cases ht : t∈Ioc (0:ℝ) 1 <;> simp [unitTimeWindow,ht]

end ChartFamily
end FIFN.Euclidean
