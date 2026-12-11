module

public import FIFN.Proofs.Slicing.TransverseCharts

/-! # Transport of integer weights into coordinates adapted to time -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open MeasureTheory Set Filter Function
namespace FIFN.Euclidean

theorem bounded_jacDet {k} {g : E k → E k} {L} (hg : LipschitzWith L g) :
    ∃ C : ℝ, ∀ x, |jacDet g x|≤C := by
  let K := Metric.closedBall (0 : E k →L[ℝ] E k) (L:ℝ)
  have hc : IsCompact K := isCompact_closedBall _ _
  obtain ⟨c,hc'⟩ := (hc.image (continuous_abs.comp ContinuousLinearMap.continuous_det)).bddAbove
  exact ⟨c,fun x => hc' ⟨fderiv ℝ g x,by simpa [K,Metric.mem_closedBall] using norm_fderiv_le_of_lipschitz (x₀ := x) ℝ hg,rfl⟩⟩

/-- One oriented graph patch. Its mass integral is exactly the corresponding
part of the original area integral, including multiplicity. -/
theorem graph_patch {d k} (f : E (k+1) → E (d+1)) {L} (hf : LipschitzWith L f)
    (θ : E (k+1) → ℤ) (hθ : Integrable (fun x => (θ x : ℝ)))
    (hA : Integrable (paramArea f θ)) (j : Fin (k+1)) (B : Set (E (k+1))) (hB : MeasurableSet B)
    (hreg : ∀ x∈B, DifferentiableAt ℝ (regularTimeMap j f) x ∧ jacDet (regularTimeMap j f) x ≠ 0)
    (v : E (k+1) → E (k+1)) {K} (hv : LipschitzWith K v) (hinv : LeftInvOn v (regularTimeMap j f) B) :
    ∃ (G : E (k+1) → E d) (m : E (k+1) → ℤ), (∃ L', LipschitzWith L' G) ∧
      Integrable (fun x => (m x : ℝ)) ∧ Integrable (paramArea (timeGraph G) m) ∧
      (∫ y, paramArea (timeGraph G) m y) = ∫ x in B, paramArea f θ x ∧
      ∀ ω : Test (d+1) (k+1),
        (∫ y, (m y : ℝ)*ω.val (timeGraph G y) (frame (timeGraph G) y)) =
        ∫ x in B, (θ x : ℝ)*ω.val (f x) (frame f x) := by
  let g := regularTimeMap j f
  obtain ⟨Lg,hg⟩ := regularTimeMap_lipschitz hf j
  let G := spaceProj d ∘ f ∘ v
  let F := timeGraph G
  have hG := (spaceProj d).lipschitzWith.comp (hf.comp hv)
  obtain ⟨LF,hF⟩ := timeGraph_lipschitz hG
  have he : EqOn f (F ∘ g) B := by
    intro x hx
    change f x = spaceTime (f x 0) (spaceProj d (f (v (g x))))
    rw [hinv hx,spaceTime_recover]
  have hd x (hx : x∈B) := (hreg x hx).1.hasFDerivAt.hasFDerivWithinAt (s := B)
  have ha := ae_frame_substitution hf hF hg hB (fun x hx => (hreg x hx).1) hinv.injOn (fun x hx => (hreg x hx).2) he
  let Y := g '' B
  have hY : MeasurableSet Y := measurable_image_of_fderivWithin hB hd hinv.injOn
  let a (x : E (k+1)) := if 0 ≤ jacDet g x then θ x else -(θ x)
  let m := Y.indicator (a ∘ v)
  have hval (x) (hx : x∈B) : (m (g x) : ℝ) = if 0 ≤ jacDet g x then (θ x : ℝ) else -(θ x : ℝ) := by
    change ((Y.indicator (a ∘ v) (g x) : ℤ) : ℝ) = _
    rw [indicator_of_mem (show g x ∈ Y from mem_image_of_mem g hx)]
    change (a (v (g x)) : ℝ) = _
    rw [show v (g x) = x from hinv hx]
    by_cases h : 0≤jacDet g x <;> simp [a,h]
  have hmul (x) (hx : x∈B) : |jacDet g x| *(m (g x) : ℝ) = jacDet g x*(θ x : ℝ) := by
    rw [hval x hx]; by_cases h : 0≤jacDet g x <;> simp [h,abs_of_nonneg,abs_of_neg (lt_of_not_ge ‹_›)]
  have habs (x) (hx : x∈B) : |(m (g x) : ℝ)| = |(θ x : ℝ)| := by
    rw [hval x hx]; split <;> simp
  have hzero (y) (hy : y∉Y) : m y=0 := indicator_of_notMem hy _
  have hint {H : E (k+1) → ℝ} (hz : ∀ y∉Y,H y=0)
      (h : IntegrableOn (fun x => |jacDet g x| • H (g x)) B) : Integrable H := by
    have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hB hd hinv.injOn H).mpr h
    have e : Y.indicator H = H := funext fun y => by by_cases h : y∈Y <;> simp [h,hz]
    rw [←e]; exact hi.integrable_indicator hY
  have hi {H : E (k+1) → ℝ} (hz : ∀ y∉Y,H y=0) :
      (∫ y, H y) = ∫ x in B, |jacDet g x| • H (g x) := by
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    exact integral_image_eq_integral_abs_det_fderiv_smul volume hB hd hinv.injOn H
  have harea : (fun x => |jacDet g x| • paramArea F m (g x)) =ᵐ[volume.restrict B] paramArea f θ := by
    apply (ae_restrict_iff' hB).mpr
    filter_upwards [ha] with x hx hxb
    simp only [paramArea,smul_eq_mul,habs x hxb,(hx hxb).2]; ring
  obtain ⟨C,hC⟩ := bounded_jacDet hg
  refine ⟨G,m,⟨_,hG⟩,?_,?_,?_,?_⟩
  · apply hint (fun y h => by simp [hzero y h])
    have H := (integral_mul_bounded hθ (measurable_jacDet g).aestronglyMeasurable hC).1
    apply H.integrableOn.congr_fun _ hB
    intro x hx; change (θ x : ℝ) * jacDet g x = |jacDet g x| *(m (g x):ℝ)
    rw [hmul x hx,mul_comm]
  · exact hint (fun y h => by simp [paramArea,hzero y h]) (hA.integrableOn.congr harea.symm)
  · exact (hi (H := paramArea F m) (fun y h => by simp [paramArea,hzero y h])).trans (integral_congr_ae harea)
  · intro ω
    apply (hi (H := fun y => (m y : ℝ)*ω.val (F y) (frame F y)) (fun y h => by simp [hzero y h])).trans
    apply integral_congr_ae
    apply (ae_restrict_iff' hB).mpr
    filter_upwards [ha] with x hx hxb
    change |jacDet g x| *((m (g x):ℝ)*_) = (θ x:ℝ)*_
    rw [←mul_assoc,hmul x hxb,(hx hxb).1 (ω.val (f x)),show f x = F (g x) from he hxb]
    ring

end FIFN.Euclidean
