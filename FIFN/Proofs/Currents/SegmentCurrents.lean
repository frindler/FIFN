module

public import FIFN.Proofs.Currents.AtomicCurrents
public import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-! # The integral current of a directed segment -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open MeasureTheory Set
namespace FIFN.Euclidean

def segmentPath {d} (a b : E d) (t : ℝ) := a + t • (b-a)

theorem segmentPath_deriv {d} (a b : E d) (t : ℝ) :
    HasDerivAt (segmentPath a b) (b-a) t := by
  change HasDerivAt (fun t : ℝ => a+t • (b-a)) _ _
  convert! ((hasDerivAt_id t).smul_const (b-a)).const_add a using 1
  simp

theorem segmentContinuous {d} (a b : E d) (ω : Test d 1) :
    Continuous (fun t => ω.val (segmentPath a b t) (fun _ => b-a)) :=
  (evalFrame (fun _ => b-a)).continuous.comp (ω.property.1.continuous.comp
    (continuous_iff_continuousAt.mpr fun t => (segmentPath_deriv a b t).continuousAt))

def segmentCurrent {d} (a b : E d) : Functional d 1 where
  toFun ω := ∫ t in (0:ℝ)..1, ω.val (segmentPath a b t) (fun _ => b-a)
  map_add' ω η := intervalIntegral.integral_add ((segmentContinuous a b ω).intervalIntegrable ..)
    ((segmentContinuous a b η).intervalIntegrable ..)
  map_smul' _ _ := intervalIntegral.integral_const_mul ..

theorem bdry_segmentCurrent {d} (a b : E d) :
    bdry (segmentCurrent a b) = pointCurrent b - pointCurrent a := by
  ext ω
  let g (y : E d) := ω.val y 0
  have hg : ContDiff ℝ (⊤:ℕ∞) g := (evalFrame (0 : Fin 0 → E d)).contDiff.comp ω.property.1
  have he : ω.val = fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (E d) (Fin 0) (g y) := by
    funext y; ext v
    change ω.val y v = ω.val y 0
    rw [Subsingleton.elim v 0]
  have hd (t : ℝ) : HasDerivAt (g ∘ segmentPath a b)
      ((exterior ω).val (segmentPath a b t) (fun _ => b-a)) t := by
    have H := ((hg.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (segmentPath_deriv a b t)
    convert H using 1
    change (extDeriv ω.val _ _) = _
    rw [he,extDeriv_constOfIsEmpty]
    rfl
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun x _ => hd x)
    ((segmentContinuous a b (exterior ω)).intervalIntegrable ..)
  change (∫ t in (0:ℝ)..1, _) = ω.val b 0 - ω.val a 0
  simpa [Function.comp_def,g,segmentPath] using H

theorem mass_segmentCurrent {d} (a b : E d) :
    mass (segmentCurrent a b) ≤ ENNReal.ofReal ‖b-a‖ := by
  apply iSup_le fun ω => iSup_le fun hω => ENNReal.ofReal_le_ofReal ?_
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (C := ‖b-a‖) (f := fun t => ω.val (segmentPath a b t) (fun _ => b-a)) (fun t _ => by
      apply ((ω.val _).le_opNorm _).trans
      simpa using (mul_le_mul_of_nonneg_right (hω (segmentPath a b t)) (norm_nonneg (b-a))))
  simpa [segmentCurrent,Real.norm_eq_abs] using H

theorem support_segmentCurrent {d} (a b : E d) :
    support (segmentCurrent a b) ⊆ segmentPath a b '' Icc 0 1 := by
  let K := segmentPath a b '' Icc 0 1
  have hc : IsCompact K := isCompact_Icc.image (continuous_iff_continuousAt.mpr fun t => (segmentPath_deriv a b t).continuousAt)
  intro x hx
  by_contra hn
  apply (notMem_support_iff _ _).mpr ⟨Kᶜ,hc.isClosed.isOpen_compl,hn,?_⟩ hx
  intro ω hω
  change (∫ t in (0:ℝ)..1, _) = 0
  apply intervalIntegral.integral_zero_ae
  apply Filter.Eventually.of_forall
  intro t ht
  have hK : segmentPath a b t ∈ K := ⟨t,by simpa [uIoc_of_le zero_le_one] using uIoc_subset_uIcc ht,rfl⟩
  rw [image_eq_zero_of_notMem_tsupport (f := ω.val) (fun h => hω h hK)]
  rfl

private def segChart {d} (a b : E d) (x : E 1) := segmentPath a b (x 0)
private def segLin {d} (a b : E d) : E 1 →L[ℝ] E d :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).smulRight (b-a)
private theorem segChart_deriv {d} (a b : E d) (x : E 1) :
    HasFDerivAt (segChart a b) (segLin a b) x := (segLin a b).hasFDerivAt.const_add a

private theorem segment_rectifiable {d} (a b : E d) : integerRectifiable (segmentCurrent a b) := by
  let f := segChart a b
  let D : Set (E 1) := (fun x : E 1 => x 0) ⁻¹' Icc 0 1
  let e := (PiLp.homeomorph 2 (fun _ : Fin 1 => ℝ)).toMeasurableEquiv.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hp : MeasurePreserving e := (PiLp.volume_preserving_ofLp (Fin 1)).trans (volume_preserving_funUnique (Fin 1) ℝ)
  have hm : MeasurableSet D := measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous.measurable
  have hvol : volume D ≠ ⊤ := by
    change volume (e ⁻¹' Icc (0:ℝ) 1) ≠ ⊤
    rw [hp.measure_preimage measurableSet_Icc.nullMeasurableSet]; simp
  have hf (x : E 1) : frame f x = fun _ => b-a := by
    funext i; fin_cases i; change fderiv ℝ (segChart a b) x _ = _
    rw [(segChart_deriv a b x).fderiv]; simp [segLin]
  have hj (x : E 1) : jacobian f x = jacobian f 0 := by simp [jacobian,hf]
  let θ (x : E 1) : ℤ := if x∈D then 1 else 0
  have hθ : (fun x => (θ x : ℝ)) = D.indicator (fun _ => (1:ℝ)) := by funext x; by_cases h : x∈D <;> simp [θ,h]
  have hA : (fun x => |(θ x : ℝ)| * jacobian f x) = D.indicator (fun _ => jacobian f 0) := by
    funext x; by_cases h : x∈D <;> simp [θ,h,hj]
  refine ⟨fun _ => f,fun n => if n=0 then θ else 0,fun _ => ⟨_,(LipschitzWith.const a).add (segLin a b).lipschitzWith⟩,?_,?_,?_,?_⟩
  · intro n; by_cases hn : n=0
    · simp only [hn,ite_true,hθ]; exact (integrableOn_const hvol).integrable_indicator hm
    · simp [hn]
  · intro n; by_cases hn : n=0
    · simp only [hn,ite_true,hA]; exact (integrableOn_const hvol).integrable_indicator hm
    · simp [hn]
  · apply summable_of_ne_finset_zero (s := {0}); intro n hn; simp_all
  · intro ω
    apply (hasSum_ite_eq (0:ℕ) (segmentCurrent a b ω)).congr_fun
    intro n; by_cases hn : n=0
    · subst n; simp only [ite_true]
      let φ (t : ℝ) := ω.val (segmentPath a b t) (fun _ => b-a)
      have H : (fun x => (θ x : ℝ) * ω.val (f x) (frame f x)) = D.indicator (φ ∘ e) := by
        funext x; by_cases h : x∈D <;> simp [θ,h,hf,φ,f,segChart,e]
        rfl
      rw [H,MeasureTheory.integral_indicator hm]
      change (∫ x in e ⁻¹' Icc (0:ℝ) 1, φ (e x)) = ∫ t in (0:ℝ)..1, φ t
      rw [hp.setIntegral_preimage_emb e.measurableEmbedding, integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one]
    · simp [hn]

theorem segment_integral {d} (a b : E d) : integral (segmentCurrent a b) := by
  have hc := (isCompact_Icc.image (continuous_iff_continuousAt.mpr fun t => (segmentPath_deriv a b t).continuousAt)).of_isClosed_subset
    (isClosed_support _) (support_segmentCurrent a b)
  have hb : integral (bdry (segmentCurrent a b)) := bdry_segmentCurrent a b ▸ integral_sub (point_integral b) (point_integral a)
  exact ⟨⟨hc,((mass_segmentCurrent a b).trans_lt ENNReal.ofReal_lt_top).ne,mass_finite (normal_of_integral hb)⟩,
    segment_rectifiable a b,hb.2⟩

end FIFN.Euclidean
