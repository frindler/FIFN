module

public import FIFN.Proofs.Slicing.TimeCoordinates
public import FIFN.Proofs.Filling.NormComparison

/-! # The cylinder current of a finite-mass functional -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal NNReal
open Set MeasureTheory
namespace FIFN.Euclidean

theorem abs_eval_le {d k} {T : Functional d k} (hT : mass T ≠ ⊤) (ω : Test d k)
    {C : ℝ} (hC : 0≤C) (hw : ∀ x, ‖ω.val x‖ ≤ C) : |T ω| ≤ (mass T).toReal * C := by
  rcases hC.eq_or_lt with hc | hc
  · subst C
    have he : ω=0 := Subtype.ext (funext fun x => norm_le_zero_iff.mp (hw x))
    simp [he]
  · have hb (x) : ‖(C⁻¹ • ω).val x‖ ≤ 1 := by
      change ‖C⁻¹ • ω.val x‖ ≤ 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc)]
      exact (inv_mul_le_iff₀ hc).mpr (by simpa using hw x)
    have H := ENNReal.toReal_mono hT (eval_le_mass T _ hb)
    rw [ENNReal.toReal_ofReal (abs_nonneg _)] at H
    simp only [map_smul,smul_eq_mul,abs_mul,
      abs_of_pos (inv_pos.mpr hc)] at H
    simpa [mul_comm] using (inv_mul_le_iff₀ hc).mp H

/-- Restriction at one time followed by a constant linear operation on the covector. -/
def timeTest {d k j} (A : Covector (d+1) j →L[ℝ] Covector d k) (t : ℝ) :
    Test (d+1) j →ₗ[ℝ] Test d k where
  toFun ω := ⟨fun x => A (ω.val (spaceTime t x)), by
    refine ⟨A.contDiff.comp (ω.property.1.comp (spaceTime_smooth.comp (contDiff_const.prodMk contDiff_id))),?_⟩
    apply HasCompactSupport.of_support_subset_isCompact (ω.property.2.image (spaceProj d).continuous)
    intro x hx
    refine ⟨spaceTime t x,subset_tsupport _ ?_,rfl⟩
    intro hz
    apply hx
    simp [hz]⟩
  map_add' ω η := Subtype.ext (funext fun x => A.map_add _ _)
  map_smul' c ω := Subtype.ext (funext fun x => A.map_smul _ _)

theorem continuous_timeTest_eval {d k j} (T : Functional d k) (hT : mass T ≠ ⊤)
    (A : Covector (d+1) j →L[ℝ] Covector d k) (ω : Test (d+1) j) :
    Continuous (fun t => T (timeTest A t ω)) := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ω.property.2 ω.property.1 (by simp)
  let B : ℝ≥0 := (mass T).toNNReal * ‖A‖₊ * L
  apply LipschitzWith.continuous (K := B)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq,←map_sub]
  have H := abs_eval_le hT (timeTest A s ω - timeTest A t ω)
    (C := ‖A‖*((L:ℝ)*dist s t)) (by positivity) (fun x => by
      change ‖A (ω.val (spaceTime s x)) - A (ω.val (spaceTime t x))‖ ≤ _
      rw [←map_sub]
      apply (A.le_opNorm _).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg A)
      simpa [dist_eq_norm] using (hL.dist_le_mul (spaceTime s x) (spaceTime t x)).trans_eq
        (congrArg ((L:ℝ)*·) (spaceTime_dist_time s t x)))
  change |T (timeTest A s ω - timeTest A t ω)| ≤ (mass T).toReal * ‖A‖ * (L:ℝ) * dist s t
  simpa only [mul_assoc] using H

/-- Integration of the time contractions over the oriented unit interval. -/
def cylinder {d k} (T : Functional d k) (hT : mass T ≠ ⊤) : Functional (d+1) (k+1) where
  toFun ω := ∫ t in (0:ℝ)..1, T (timeTest (contractedForm d k) t ω)
  map_add' ω η := by
    simp only [map_add]
    exact intervalIntegral.integral_add ((continuous_timeTest_eval T hT _ ω).intervalIntegrable ..)
      ((continuous_timeTest_eval T hT _ η).intervalIntegrable ..)
  map_smul' c ω := by simp [intervalIntegral.integral_const_mul]

theorem cylinder_isCylinder {d k} (T : Functional d k) (hT : mass T ≠ ⊤) :
    isCylinder T (cylinder T hT) :=
  fun ω => ⟨fun t => timeTest (contractedForm d k) t ω,fun _ _ _ => rfl,rfl⟩

theorem cylinder_mass_le {d k} (T : Functional d k) (hT : mass T ≠ ⊤) :
    mass (cylinder T hT) ≤ mass T := by
  apply iSup_le fun ω => iSup_le fun hω => ?_
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (C := (mass T).toReal) (f := fun t => T (timeTest (contractedForm d k) t ω)) (fun t _ => by
      simpa only [Real.norm_eq_abs,mul_one] using abs_eval_le hT (timeTest (contractedForm d k) t ω) zero_le_one
        (fun x => (contractedForm_bound (ω.val (spaceTime t x))).trans (hω _)))
  rw [←ENNReal.ofReal_toReal hT]
  apply ENNReal.ofReal_le_ofReal
  simpa only [cylinder,LinearMap.coe_mk,AddHom.coe_mk,Real.norm_eq_abs,sub_zero,abs_one,mul_one,one_mul] using H

/-- Embedding of a current in one time slice. -/
def timeEmbed {d k} (t : ℝ) (T : Functional d k) : Functional (d+1) k :=
  T.comp (timeTest (spatialForm d k) t)

theorem timeEmbed_mass_le {d k} (t : ℝ) (T : Functional d k) : mass (timeEmbed t T) ≤ mass T :=
  iSup_le fun ω => iSup_le fun hω => eval_le_mass T _ (fun x => (spatialForm_bound (ω.val (spaceTime t x))).trans (hω _))

end FIFN.Euclidean
