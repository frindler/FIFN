module

public import FIFN.Proofs.Currents.MassMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Choosing centers for projection in a cubical face

For a current of degree `q` in a face of dimension `d > q`, radial projection
has a singular mass bound proportional to the inverse `q`th power of the
distance to the center. We average in the intrinsic Euclidean space of the
face, allowing arbitrary finite mass measures, including measures with atoms.
The face and its central ball are expressed in units of the mesh.
-/
@[expose] public section
noncomputable section
open scoped ENNReal NNReal Topology
open MeasureTheory Set Metric
namespace FIFN.Euclidean

/-- The truncated inverse-power weight; for positive degree its value at the
origin is infinite. This detects atoms of the mass measure at a proposed center. -/
def projectionWeight (d q : ℕ) (r : ℝ) : E d → ℝ≥0∞ :=
  (ball 0 r).indicator (fun z => (‖z‖ₑ ^ q)⁻¹)

theorem projectionWeight_measurable (d q : ℕ) (r : ℝ) :
    Measurable (projectionWeight d q r) :=
  (measurable_id.enorm.pow_const q).inv.indicator measurableSet_ball

theorem projectionWeight_integral_lt_top {d q : ℕ} (hq : q < d) (r : ℝ) :
    (∫⁻ z, projectionWeight d q r z) < ⊤ := by
  let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  let f (z : E d) := ‖z‖ ^ (-(q:ℝ))
  have hmeas : Measurable f := measurable_id.norm.pow_const _
  have hfin : Module.finrank ℝ (E d) = d := by simp
  have hi : IntegrableOn f (ball 0 r) volume := by
    apply integrableOn_ball_of_norm_le_rpow (hd := by rw [hfin]; omega) (C := 1)
      (α := (q:ℝ)) (by rw [hfin]; exact_mod_cast hq) _ hmeas.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      simp [f]
  rw [projectionWeight,lintegral_indicator measurableSet_ball]
  have hz : ∀ᵐ z : E d ∂(volume.restrict (ball 0 r)), z ≠ 0 :=
    ae_restrict_of_ae (by simp [ae_iff])
  have he : (fun z : E d => (‖z‖ₑ ^ q)⁻¹) =ᵐ[volume.restrict (ball 0 r)] fun z => ‖f z‖ₑ := by
    filter_upwards [hz] with z h
    rw [←ofReal_norm (f z),show ‖f z‖ = f z from Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
    simp only [f,Real.rpow_neg (norm_nonneg z),Real.rpow_natCast,ENNReal.ofReal_inv_of_pos
      (pow_pos (norm_pos_iff.mpr h) q),ENNReal.ofReal_pow (norm_nonneg z),ofReal_norm]
  rw [lintegral_congr_ae he]
  exact hi.hasFiniteIntegral

/-- Cost of a projection center for a finite measure on the face. -/
def centerCost {d} (q : ℕ) (r : ℝ) (μ : Measure (E d)) (a : E d) : ℝ≥0∞ :=
  ∫⁻ x, projectionWeight d q r (a-x) ∂μ

theorem centerCost_measurable {d} (q : ℕ) (r : ℝ) (μ : Measure (E d)) [IsFiniteMeasure μ] :
    Measurable (centerCost q r μ) :=
  ((projectionWeight_measurable d q r).comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'

/-- The integral over centers of the projection cost is proportional to the
total mass, regardless of how the mass is distributed inside the face. -/
theorem lintegral_centerCost {d} (q : ℕ) (r : ℝ) (μ : Measure (E d)) [IsFiniteMeasure μ] :
    ∫⁻ a, centerCost q r μ a = (∫⁻ z, projectionWeight d q r z) * μ univ := by
  let f (p : E d × E d) := projectionWeight d q r (p.1 - p.2)
  have hf : Measurable f := (projectionWeight_measurable d q r).comp (measurable_fst.sub measurable_snd)
  have hshift (x : E d) : ∫⁻ a, f (a,x) = ∫⁻ z, projectionWeight d q r z := by
    simpa only [f,sub_eq_add_neg] using
      (measurePreserving_add_right volume (-x)).lintegral_comp (projectionWeight_measurable d q r)
  change (∫⁻ a, ∫⁻ x, f (a,x) ∂μ) = _
  rw [←lintegral_prod _ hf.aemeasurable,lintegral_prod_symm _ hf.aemeasurable]
  simp_rw [hshift]
  simp

private theorem normalized_center_integral_le {d} (q : ℕ) (r : ℝ)
    (μ : Measure (E d)) [IsFiniteMeasure μ] :
    (∫⁻ a, centerCost q r μ a / μ univ) ≤ ∫⁻ z, projectionWeight d q r z := by
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ (centerCost_measurable ..),lintegral_centerCost,mul_assoc]
  by_cases h : μ univ = 0
  · simp [h]
  · rw [ENNReal.mul_inv_cancel h (measure_ne_top _ _),mul_one]

private theorem cost_le_of_normalized {d} (q : ℕ) (r : ℝ)
    (μ : Measure (E d)) [IsFiniteMeasure μ] (a : E d) {C : ℝ≥0∞}
    (h : centerCost q r μ a / μ univ ≤ C) : centerCost q r μ a ≤ C * μ univ := by
  by_cases hμ : μ = 0
  · subst μ; simp [centerCost]
  · calc
      _ = centerCost q r μ a / μ univ * μ univ :=
        (ENNReal.div_mul_cancel (Measure.measure_univ_ne_zero.mpr hμ) (measure_ne_top _ _)).symm
      _ ≤ _ := by gcongr

/-- A common center controls the singular mass factors of two finite measures
separately. The constant depends only on the dimensions, the truncation radius
and the radius of the ball of admissible centers. It is independent of both measures. -/
theorem exists_common_projection_center_ae {d q p : ℕ} (hq : q < d) (hp : p < d)
    (r : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ≥0, ∀ (μ ν : Measure (E d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∀ (G : E d → Prop), (∀ᵐ a ∂volume.restrict (ball (0:E d) s), G a) →
      ∃ a ∈ ball (0 : E d) s, G a ∧ centerCost q r μ a ≤ (C : ℝ≥0∞) * μ univ ∧
        centerCost p r ν a ≤ (C : ℝ≥0∞) * ν univ := by
  let S := ball (0 : E d) s
  let K (j : ℕ) := ∫⁻ z, projectionWeight d j r z
  let C := (K q + K p) / volume S
  have hS : volume S ≠ 0 := (measure_ball_pos volume _ hs).ne'
  have hC : C ≠ ⊤ := ENNReal.div_ne_top
    (ENNReal.add_ne_top.mpr ⟨(projectionWeight_integral_lt_top hq r).ne,(projectionWeight_integral_lt_top hp r).ne⟩) hS
  refine ⟨C.toNNReal,?_⟩
  intro μ ν hμ hν G hG
  rw [ENNReal.coe_toNNReal hC]
  let F (a : E d) := centerCost q r μ a / μ univ + centerCost p r ν a / ν univ
  have hF : Measurable F := ((centerCost_measurable ..).div_const _).add ((centerCost_measurable ..).div_const _)
  have hpos := measure_le_setLAverage_pos (f := F) (μ := volume) hS measure_ball_lt_top.ne hF.aemeasurable.restrict
  have hG' := (ae_restrict_iff' measurableSet_ball).mp hG
  obtain ⟨a,⟨ha,havg⟩,hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne' (ae_restrict_of_ae hG')
  have hInt : (∫⁻ a in S, F a) ≤ K q + K p := by
    apply (setLIntegral_le_lintegral _ _).trans
    unfold F
    rw [lintegral_add_left ((centerCost_measurable ..).div_const _)]
    exact add_le_add (normalized_center_integral_le ..) (normalized_center_integral_le ..)
  have hval : F a ≤ C := havg.trans (by rw [setLAverage_eq]; dsimp [C]; gcongr)
  exact ⟨a,ha,hgood ha,cost_le_of_normalized q r μ a (le_self_add.trans hval),
    cost_le_of_normalized p r ν a (le_add_self.trans hval)⟩

theorem exists_common_projection_center {d q p : ℕ} (hq : q < d) (hp : p < d)
    (r : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ≥0, ∀ (μ ν : Measure (E d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∃ a ∈ ball (0 : E d) s, centerCost q r μ a ≤ (C : ℝ≥0∞) * μ univ ∧
        centerCost p r ν a ≤ (C : ℝ≥0∞) * ν univ := by
  obtain ⟨C,hC⟩ := exists_common_projection_center_ae hq hp r hs
  refine ⟨C,fun μ ν _ _ => ?_⟩
  obtain ⟨a,ha,_,h⟩ := hC μ ν (fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
  exact ⟨a,ha,h⟩

end FIFN.Euclidean
