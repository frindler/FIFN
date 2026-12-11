module

public import FIFN.Proofs.Currents.ChartDerivatives
public import FIFN.Proofs.Currents.SignedArea
public import FIFN.Proofs.Slicing.TimeWedge

/-! # Oriented substitution on a regular chart piece -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology RealInnerProductSpace
open MeasureTheory Set Filter
namespace FIFN.Euclidean

/-- A measurable null exceptional set in the target has null inverse image
on an injective piece with nonvanishing Jacobian. -/
theorem ae_on_regular_piece {k} {g : E k → E k} {B : Set (E k)} (hB : MeasurableSet B)
    (hg : Measurable g) (hd : ∀ x∈B, DifferentiableAt ℝ g x) (hj : InjOn g B)
    (hr : ∀ x∈B, jacDet g x ≠ 0) {P : E k → Prop} (hP : MeasurableSet {y | P y})
    (ha : ∀ᵐ y ∂volume, P y) : ∀ᵐ x ∂volume, x∈B → P (g x) := by
  let A := B ∩ g ⁻¹' {y | P y}ᶜ
  have hm : MeasurableSet A := hB.inter (hg hP.compl)
  have hz : volume (g '' A) = 0 := measure_mono_null (image_subset_iff.mpr inter_subset_right) (ae_iff.mp ha)
  have hI := lintegral_abs_det_fderiv_eq_addHaar_image volume hm
    (fun x (hx : x∈A) => (hd x hx.1).hasFDerivAt.hasFDerivWithinAt) (hj.mono inter_subset_left)
  rw [hz] at hI
  have he := (lintegral_eq_zero_iff (ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp (measurable_jacDet g)))).mp hI
  change ∀ᵐ x ∂volume.restrict A, ENNReal.ofReal |jacDet g x| = 0 at he
  rw [ae_restrict_iff' hm] at he
  filter_upwards [he] with x hx hxb
  by_contra hn
  have hz := hx ⟨hxb,hn⟩
  exact (hr x hxb) (abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hz) (abs_nonneg _)))

/-- Change of a parameter frame multiplies each oriented test by the determinant. -/
theorem covector_frame_change {m k} (w : Covector m k) (A : E k →L[ℝ] E m) (D : E k →L[ℝ] E k) :
    w (fun i => A (D (EuclideanSpace.single i 1))) = D.det * w (fun i => A (EuclideanSpace.single i 1)) := by
  let b := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  let l := w.toAlternatingMap.compLinearMap A.toLinearMap
  have h := DFunLike.congr_fun (l.eq_smul_basis_det b) (D.toLinearMap ∘ b)
  rw [AlternatingMap.smul_apply,Module.Basis.det_comp,Module.Basis.det_self,mul_one,smul_eq_mul,mul_comm] at h
  simpa [l,b,EuclideanSpace.basisFun_apply,Function.comp_def] using h

theorem jacobian_frame_change {k m} (A : E k →L[ℝ] E m) (D : E k →L[ℝ] E k) :
    ‖exteriorPower.ιMulti ℝ k (fun i => A (D (EuclideanSpace.single i 1)))‖ =
      |D.det| * ‖exteriorPower.ιMulti ℝ k (fun i => A (EuclideanSpace.single i 1))‖ := by
  let v := exteriorPower.ιMulti ℝ k (fun i => A (EuclideanSpace.single i 1))
  suffices he : exteriorPower.ιMulti ℝ k (fun i => A (D (EuclideanSpace.single i 1))) = D.det • v by
    rw [he,norm_smul]; rfl
  let b := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  let B := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.exteriorPower k
  apply B.repr.injective
  ext j
  let ℓ := B.coord j
  let l := (ℓ.compAlternatingMap (exteriorPower.ιMulti ℝ k)).compLinearMap A.toLinearMap
  have h := DFunLike.congr_fun (l.eq_smul_basis_det b) (D.toLinearMap ∘ b)
  rw [AlternatingMap.smul_apply,Module.Basis.det_comp,Module.Basis.det_self,mul_one,smul_eq_mul,mul_comm] at h
  change ℓ _ = ℓ (D.det • v)
  rw [map_smul,smul_eq_mul]
  simpa [v,l,b,EuclideanSpace.basisFun_apply,Function.comp_def] using h

theorem ae_frame_substitution {k m} {f F : E k → E m} {g : E k → E k} {B : Set (E k)}
    {Lf LG Lg} (hf : LipschitzWith Lf f) (hF : LipschitzWith LG F) (hg : LipschitzWith Lg g)
    (hB : MeasurableSet B) (hd : ∀ x∈B, DifferentiableAt ℝ g x) (hj : InjOn g B)
    (hr : ∀ x∈B, jacDet g x ≠ 0) (he : EqOn f (F ∘ g) B) :
    ∀ᵐ x ∂volume, x∈B →
      (∀ w : Covector m k, w (frame f x) = jacDet g x * w (frame F (g x))) ∧
      jacobian f x = |jacDet g x| * jacobian F (g x) := by
  filter_upwards [ae_fderiv_eq_on hB hf (hF.comp hg) he,ae_on_regular_piece hB hg.continuous.measurable hd hj hr
    (measurableSet_of_differentiableAt ℝ F) hF.ae_differentiableAt] with x hx hFx hmem
  have e := (hx hmem).trans (fderiv_comp x (hFx hmem) (hd x hmem))
  refine ⟨fun w => ?_,?_⟩
  · change w (fun i => fderiv ℝ f x (EuclideanSpace.single i 1)) = _
    rw [e]; exact covector_frame_change ..
  · rw [←wedgeNorm_eq_jacobian,←wedgeNorm_eq_jacobian]
    change ‖exteriorPower.ιMulti ℝ k (fun i => fderiv ℝ f x (EuclideanSpace.single i 1))‖ = _
    rw [e]; exact jacobian_frame_change ..

end FIFN.Euclidean
