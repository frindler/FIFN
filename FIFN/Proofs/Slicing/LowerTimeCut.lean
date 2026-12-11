module

public import FIFN.Proofs.Slicing.CylinderSupport
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Smooth test forms for projecting a half-space restriction -/
@[expose] public section
noncomputable section
open scoped Classical Topology
open Filter Set MeasureTheory
namespace FIFN.Euclidean

def lowerTimeCut (t : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  Real.smoothTransition (((n:ℝ)+1)*(t-s)) * Real.smoothTransition (s+((n:ℝ)+1))

theorem lowerTimeCut_smooth (t : ℝ) (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (lowerTimeCut t n) := by
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))

theorem lowerTimeCut_interval (t : ℝ) (n : ℕ) (s : ℝ) : lowerTimeCut t n s ∈ Icc 0 1 := by
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

theorem lowerTimeCut_compact (t : ℝ) (n : ℕ) : HasCompactSupport (lowerTimeCut t n) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-((n:ℝ)+1)) t) isCompact_Icc
  intro s hs
  constructor
  · by_contra! h
    apply hs
    simp only [lowerTimeCut,Real.smoothTransition.zero_of_nonpos (show s+((n:ℝ)+1)≤0 by linarith),mul_zero]
  · by_contra! h
    apply hs
    simp only [lowerTimeCut,Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤(n:ℝ)+1) (sub_nonpos.mpr h.le)),zero_mul]

theorem lowerTimeCut_eventually (t s : ℝ) :
    ∀ᶠ n : ℕ in atTop, lowerTimeCut t n s = if s<t then 1 else 0 := by
  by_cases h : s<t
  · obtain ⟨N,hN⟩ := exists_nat_gt (max ((t-s)⁻¹) (1-s))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
    have h1 : 1≤((n:ℝ)+1)*(t-s) := by
      apply (div_le_iff₀ (sub_pos.mpr h)).mp
      rw [one_div]; linarith [(le_max_left ((t-s)⁻¹) (1-s)).trans hN.le]
    have h2 : 1≤s+((n:ℝ)+1) := by linarith [(le_max_right ((t-s)⁻¹) (1-s)).trans hN.le]
    simp [lowerTimeCut,Real.smoothTransition.one_of_one_le h1,Real.smoothTransition.one_of_one_le h2,h]
  · exact Eventually.of_forall fun n => by
      simp [lowerTimeCut,h,Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
        (by positivity : 0≤(n:ℝ)+1) (sub_nonpos.mpr (le_of_not_gt h)))]

theorem spaceProj_bound {d} (z : E (d+1)) : ‖spaceProj d z‖ ≤ ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  exact le_add_of_nonneg_left (sq_nonneg (z 0))

theorem spaceProj_opNorm_le (d : ℕ) : ‖spaceProj d‖ ≤ 1 :=
  (spaceProj d).opNorm_le_bound zero_le_one (fun z => by simpa using spaceProj_bound z)

def liftSpatialForm (d k : ℕ) : Covector d k →L[ℝ] Covector (d+1) k :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM (spaceProj d)

theorem liftSpatialForm_bound {d k} (w : Covector d k) : ‖liftSpatialForm d k w‖ ≤ ‖w‖ :=
  (w.norm_compContinuousLinearMap_le _).trans (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (spaceProj_opNorm_le d)))

/-- Pull back a spatial form by the projection and cut the result off in time. -/
def lowerTimeTest {d k} (t : ℝ) (n : ℕ) (ω : Test d k) : Test (d+1) k :=
  let τ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d+1)) 0
  let A := liftSpatialForm d k
  ⟨fun z => lowerTimeCut t n (τ z) • A (ω.val (spaceProj d z)), by
    refine ⟨((lowerTimeCut_smooth t n).comp τ.contDiff).smul (A.contDiff.comp (ω.property.1.comp (spaceProj d).contDiff)),?_⟩
    apply HasCompactSupport.of_support_subset_isCompact
      (((lowerTimeCut_compact t n).prod ω.property.2).image spaceTime_smooth.continuous)
    intro z hz
    refine ⟨(z 0,spaceProj d z),⟨subset_tsupport _ ?_,subset_tsupport _ ?_⟩,spaceTime_recover z⟩
    · intro he; apply hz; change lowerTimeCut t n (z 0) • _ = 0; rw [he,zero_smul]
    · intro he; apply hz; change _ • A (ω.val (spaceProj d z)) = 0; rw [he,map_zero,smul_zero]⟩

theorem lowerTimeTest_comass {d k} (ω : Test d k) (hω : ∀ x, ‖ω.val x‖ ≤ 1) (t : ℝ) (n : ℕ) (z : E (d+1)) :
    ‖(lowerTimeTest t n ω).val z‖ ≤ 1 := by
  change ‖lowerTimeCut t n (z 0) • liftSpatialForm d k (ω.val (spaceProj d z))‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (lowerTimeCut_interval t n _).1]
  exact (mul_le_of_le_one_right (lowerTimeCut_interval t n _).1 ((liftSpatialForm_bound _).trans (hω _))).trans (lowerTimeCut_interval t n _).2

end FIFN.Euclidean
