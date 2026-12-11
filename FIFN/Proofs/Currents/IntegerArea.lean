module

public import FIFN.Proofs.Currents.IntegerDensity
public import FIFN.Proofs.Currents.JacobianPieces

/-! # Integer multiplicity under a Lipschitz map of equal-dimensional spaces

Each regular sheet contributes its integer weight on the image. Absolute L¹
summability permits coincident images and arbitrarily many sheets.
-/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal
open MeasureTheory Set Function Filter
namespace FIFN.Euclidean

def jacDet {k} (g : E k → E k) (x : E k) := (fderiv ℝ g x).det

theorem measurable_jacDet {k} (g : E k → E k) : Measurable (jacDet g) :=
  ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ g)

private theorem regular_weight_partition {k} (g : E k → E k) (a : E k → ℤ) (ha : Measurable a) :
    ∃ B : ℕ × ℤ → Set (E k), (∀ n, MeasurableSet (B n)) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (⋃ n, B n) = {x | DifferentiableAt ℝ g x ∧ jacDet g x ≠ 0} ∧
      (∀ n, InjOn g (B n)) ∧ ∀ n x, x∈B n → a x=n.2 := by
  let s := {x | DifferentiableAt ℝ g x ∧ jacDet g x ≠ 0}
  have hs : MeasurableSet s := (measurableSet_of_differentiableAt ℝ g).inter ((measurable_jacDet g) (measurableSet_singleton (0:ℝ)).compl)
  obtain ⟨V,hm,hd,hc,hinj⟩ := regular_partition g hs (fun _ hx => hx.1) (fun _ hx => hx.2)
  let B (n : ℕ × ℤ) := V n.1 ∩ a ⁻¹' {n.2}
  refine ⟨B,fun n => (hm n.1).inter (ha (measurableSet_singleton _)),?_,?_,fun n => (hinj n.1).mono inter_subset_left,
    fun _ _ hx => hx.2⟩
  · intro i j h
    by_cases he : i.1=j.1
    · apply disjoint_left.mpr
      intro x hi hj
      exact h (Prod.ext he (hi.2.symm.trans hj.2))
    · exact (hd he).mono inter_subset_left inter_subset_left
  · change (⋃ n, B n) = s
    rw [←hc]
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨n,h⟩ => ⟨n.1,h.1⟩,fun ⟨n,h⟩ => ⟨(n,a x),h,rfl⟩⟩

theorem unsigned_integer_area {k} (g : E k → E k) {L} (hg : LipschitzWith L g)
    (a : E k → ℤ) (ha : Measurable a) (hi : Integrable (fun x => (a x : ℝ)*|jacDet g x|)) :
    ∃ b : E k → ℤ, Integrable (fun y => (b y : ℝ)) ∧
      (∫ y, |(b y : ℝ)|) ≤ (∫ x, abs ((a x : ℝ)*|jacDet g x|)) ∧
      ∀ (ψ : E k → ℝ), Measurable ψ → (∃ C : ℝ, ∀ x, |ψ x| ≤ C) →
        (∫ y, (b y : ℝ)*ψ y) = ∫ x, ((a x : ℝ)*|jacDet g x|)*ψ (g x) := by
  obtain ⟨B,hm,hd,hcov,hinj,haB⟩ := regular_weight_partition g a ha
  have hder i x (hx : x∈B i) : HasFDerivWithinAt g (fderiv ℝ g x) (B i) x := by
    have he := hcov ▸ (mem_iUnion_of_mem i hx)
    exact he.1.hasFDerivAt.hasFDerivWithinAt
  let Y (i : ℕ×ℤ) := g '' B i
  have hY i : MeasurableSet (Y i) := measurable_image_of_fderivWithin (hm i) (hder i) (hinj i)
  let w (i : ℕ×ℤ) := (Y i).indicator (fun _ => i.2)
  have hw (i : ℕ×ℤ) (f : ℝ → ℝ) (hf : f 0=0) (ψ : E k → ℝ) :
      (∫ y, f (w i y : ℝ)*ψ y) = ∫ x in B i, f (a x : ℝ)*|jacDet g x| *ψ (g x) := by
    have he : (fun y => f (w i y : ℝ)*ψ y) = (Y i).indicator (fun y => f (i.2 : ℝ)*ψ y) := by
      funext y; by_cases hy : y ∈ Y i <;> simp [w,hy,hf]
    rw [he,MeasureTheory.integral_indicator (hY i),integral_image_eq_integral_abs_det_fderiv_smul volume
      (hm i) (hder i) (hinj i)]
    apply setIntegral_congr_fun (hm i)
    intro x hx
    simp only [haB i x hx,smul_eq_mul,jacDet]
    ring
  have hwi (i : ℕ×ℤ) : Integrable (fun y => (w i y : ℝ)) := by
    have he : (fun y => (w i y : ℝ)) = (Y i).indicator (fun _ => (i.2 : ℝ)) := by
      funext y; by_cases hy : y ∈ Y i <;> simp [w,hy]
    rw [he,integrable_indicator_iff (hY i)]
    apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (hm i) (hder i) (hinj i) _).mpr
    apply hi.integrableOn.congr_fun _ (hm i)
    intro x hx; simp [haB i x hx,jacDet,mul_comm]
  have hoff (x : E k) (hx : DifferentiableAt ℝ g x) (ho : x ∉ ⋃ i, B i) : jacDet g x = 0 := by
    by_contra hn; exact ho (hcov ▸ (show x ∈ {z | DifferentiableAt ℝ g z ∧ jacDet g z ≠ 0} from ⟨hx,hn⟩))
  have hnorm : HasSum (fun i => ∫ y, |(w i y : ℝ)|) (∫ x, abs ((a x : ℝ)*|jacDet g x|)) := by
    have hu := hasSum_integral_iUnion hm hd hi.abs.integrableOn
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero (by
      filter_upwards [hg.ae_differentiableAt (μ := volume)] with x hx ho; simp [hoff x hx ho])] at hu
    apply hu.congr_fun
    intro i
    simpa only [mul_one,abs_mul,abs_abs] using hw i abs abs_zero (fun _ => 1)
  obtain ⟨b,hb,hbm,hbt⟩ := sum_integer_densities w hwi hnorm.summable
  refine ⟨b,hb,hbm.trans_eq hnorm.tsum_eq,?_⟩
  intro ψ hψ hC
  have hwψ i := hw i id rfl ψ
  obtain ⟨C,hC⟩ := hC
  have hint := (integral_mul_bounded hi (hψ.comp hg.continuous.measurable).aestronglyMeasurable
    (fun x => hC (g x))).1
  have hu := hasSum_integral_iUnion hm hd hint.integrableOn
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero (by
    filter_upwards [hg.ae_differentiableAt (μ := volume)] with x hx ho; simp [hoff x hx ho])] at hu
  exact (hbt ψ hψ.aestronglyMeasurable ⟨C,hC⟩).unique (hu.congr_fun (fun i => hwψ i))

end FIFN.Euclidean
