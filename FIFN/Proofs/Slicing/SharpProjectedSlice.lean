module

public import FIFN.Proofs.Slicing.NormalSlices
public import FIFN.Proofs.Slicing.TimeWedge
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Orientation
import FIFN.Proofs.Currents.CubicalMass
import FIFN.Proofs.Currents.CubicalCurrent

/-! # The constant-one slicing estimate in Section 4.2 -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open ContinuousAlternatingMap InnerProductSpace Filter MeasureTheory Set
namespace FIFN.Euclidean

private theorem wedgeCovector_apply {d k} (π : E d →L[ℝ] ℝ) (w : Covector d k)
    (v : Fin (k+1) → E d) :
    wedgeCovector π k w v = ∑ i : Fin (k+1), (-1 : ℤ) ^ (i : ℕ) • (π (v i) * w (i.removeNth v)) := by
  change alternatizeUncurryFin (π.smulRight w) v = _
  simp only [alternatizeUncurryFin_apply, ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

/-- On the span of an independent test frame, choose an orthonormal basis with
first vector parallel to the Riesz representative of the restricted covector. -/
private theorem wedgeCovector_bound {d k} (π : E d →L[ℝ] ℝ) (w : Covector d k) :
    ‖wedgeCovector π k w‖ ≤ ‖π‖ * ‖w‖ := by
  apply ContinuousAlternatingMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  by_cases hv : LinearIndependent ℝ v
  · let V := Submodule.span ℝ (range v)
    let u : Fin (k+1) → V := Module.Basis.span hv
    let πV := π.comp V.subtypeL
    let p : V := (InnerProductSpace.toDual ℝ V).symm πV
    have hdim : Module.finrank ℝ V = Fintype.card (Fin (k+1)) := finrank_span_eq_card hv
    let b := gramSchmidtOrthonormalBasis hdim (fun _ => p)
    have hparallel : p = ‖p‖ • b 0 := by
      by_cases hp : p = 0
      · simp [hp]
      have hnormed : gramSchmidtNormed ℝ (fun _ : Fin (k+1) => p) 0 = ‖p‖⁻¹ • p := by
        unfold gramSchmidtNormed
        rw [show (0 : Fin (k+1)) = ⊥ from rfl, gramSchmidt_bot]
        simp
      have hz : gramSchmidtNormed ℝ (fun _ : Fin (k+1) => p) 0 ≠ 0 := by
        rw [hnormed]
        exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hp)) hp
      change p = ‖p‖ • gramSchmidtOrthonormalBasis hdim (fun _ => p) 0
      rw [gramSchmidtOrthonormalBasis_apply hdim hz, hnormed, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp), one_smul]
    have hπ (i : Fin (k+1)) (hi : i ≠ 0) : π (b i : V) = 0 := by
      change πV (b i) = 0
      calc
        πV (b i) = inner ℝ p (b i) := (InnerProductSpace.toDual_symm_apply (y := πV)).symm
        _ = inner ℝ (‖p‖ • b 0) (b i) := congrArg (fun x : V => inner ℝ x (b i)) hparallel
        _ = 0 := by
          rw [real_inner_smul_left (b 0) (b i) ‖p‖, b.orthonormal.inner_eq_zero hi.symm, mul_zero]
    let bv (i : Fin (k+1)) : E d := b i
    have hb (i : Fin (k+1)) : ‖bv i‖ = 1 := b.norm_eq_one i
    have hwedge : wedgeCovector π k w bv = π (bv 0) * w (Fin.tail bv) := by
      rw [wedgeCovector_apply, Finset.sum_eq_single 0]
      · simp
      · intro i _ hi
        rw [show π (bv i) = 0 from hπ i hi, zero_mul, smul_zero]
      · simp
    have hbase : ‖wedgeCovector π k w bv‖ ≤ ‖π‖ * ‖w‖ := by
      rw [hwedge, norm_mul]
      apply mul_le_mul _ _ (norm_nonneg _) (norm_nonneg _)
      · simpa only [hb, mul_one] using π.le_opNorm (bv 0)
      · simpa only [Fin.tail, hb, Finset.prod_const_one, mul_one] using w.le_opNorm (Fin.tail bv)
    let a := (wedgeCovector π k w).toAlternatingMap.compLinearMap V.subtype
    have he : a u = a b * b.toBasis.det u := by
      have h := congrArg (fun f : AlternatingMap ℝ V ℝ (Fin (k+1)) => f u)
        (a.eq_smul_basis_det b.toBasis)
      exact h
    let : Fact (Module.finrank ℝ V = k+1) := ⟨by simpa using hdim⟩
    have hd : ‖b.toBasis.det u‖ ≤ ∏ i, ‖v i‖ := by
      have h := b.toBasis.orientation.abs_volumeForm_apply_le u
      rw [b.toBasis.orientation.volumeForm_robust b rfl] at h
      simpa only [Real.norm_eq_abs, show ∀ i, ‖u i‖ = ‖v i‖ from fun i => by
        change ‖((Module.Basis.span hv i : V) : E d)‖ = _
        rw [Module.Basis.coe_span_apply]] using h
    have hu : a u = wedgeCovector π k w v := by
      change wedgeCovector π k w (fun i => (u i : E d)) = _
      congr 1
      funext i
      exact Module.Basis.coe_span_apply hv i
    rw [← hu, he, norm_mul]
    exact mul_le_mul hbase hd (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · have hz : wedgeCovector π k w v = 0 := (wedgeCovector π k w).toAlternatingMap.map_linearDependent v hv
    rw [hz, norm_zero]
    positivity

/-- Wedging by the time coordinate has comass operator norm at most one. -/
theorem wedgeCovector_timeCoord_norm_le_one (d k : ℕ) : ‖wedgeCovector (timeCoord d) k‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  rw [one_mul]
  apply (wedgeCovector_bound _ _).trans
  apply mul_le_of_le_one_left (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact PiLp.norm_apply_le x 0

/-- The spatial pullback, localized by a unit cutoff, tests the projected slice
against the ambient cut slice. -/
theorem projectedSlice_mass_le_cutSlice {d k} {S : Functional (d+1) (k+1)} (hS : integral S)
    (m : MassRepresentation S) (b : MassRepresentation (bdry S)) (t : ℝ) :
    mass (projectedSlice S hS t) ≤ mass (m.cutSlice b (timeCoord d) t) := by
  have hc := support_compact (normal_of_integral hS)
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : E (d+1))).mp hc.isBounded
  let χ : ContDiffBump (0 : E (d+1)) := ⟨|r|+1, |r|+2, by positivity, by linarith⟩
  apply iSup_le fun ω => iSup_le fun hω => ?_
  let η := pullTest (spaceProj d) (spaceProj d).contDiff χ χ.contDiff χ.hasCompactSupport ω
  have hη (z : E (d+1)) : η.val z = χ z • liftSpatialForm d k (ω.val (spaceProj d z)) := by
    change χ z • (ω.val (spaceProj d z)).compContinuousLinearMap (fderiv ℝ (spaceProj d) z) = _
    rw [(spaceProj d).fderiv]
    rfl
  have hunit (z : E (d+1)) : ‖η.val z‖ ≤ 1 := by
    rw [hη, norm_smul, Real.norm_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans ((liftSpatialForm_bound _).trans (hω _))
  have he (n : ℕ) : S (cutErrorTest (timeCoord d) t n η) = S (stripTest t n ω) := by
    apply eval_eq_of_local S
    intro x hx
    have hχ := χ.eventuallyEq_one_of_mem_ball
      ((show dist x 0 < r from hr hx).trans (show r < |r|+1 by linarith [le_abs_self r]))
    filter_upwards [hχ] with z hz
    rw [cutErrorTest_value, hη, show χ z = 1 from hz, one_smul]
    rfl
  have hl := (m.cutErrorTest_limit b (timeCoord d) t η).congr he
  have hp := (smoothSlice_limit hS ω t).congr'
    (eventually_stripTest_eval hc |>.mono fun n hn => (hn t ω).symm)
  have heval := tendsto_nhds_unique hp hl
  change ENNReal.ofReal |projectedSlice S hS t ω| ≤ _
  rw [heval]
  exact eval_le_mass _ η hunit

/-- The integral of the projected slice masses over the unit time interval
is bounded by the mass of the filling, with constant one. -/
theorem projectedSlice_mass_bound_sharp {d k} {S : Functional (d+1) (k+1)} (hS : integral S) :
    (∫⁻ t in Ioc (0 : ℝ) 1, mass (projectedSlice S hS t)) ≤ mass S := by
  obtain ⟨m⟩ := exists_massRepresentation S (normal_of_integral hS)
  obtain ⟨b⟩ := exists_massRepresentation (bdry S) (normal_bdry (normal_of_integral hS))
  calc
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, mass (m.cutSlice b (timeCoord d) t) :=
      lintegral_mono (projectedSlice_mass_le_cutSlice hS m b)
    _ ≤ ∫⁻ t, mass (m.cutSlice b (timeCoord d) t) := setLIntegral_le_lintegral _ _
    _ ≤ ENNReal.ofReal ‖wedgeCovector (timeCoord d) k‖ * mass S :=
      m.lintegral_mass_cutSlice b (timeCoord d)
    _ ≤ mass S := mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (wedgeCovector_timeCoord_norm_le_one d k))

/-- The ambient cut has finite mass almost everywhere, and projection preserves
this finiteness. -/
theorem ae_projectedSlice_mass_finite_sharp {d k} {S : Functional (d+1) (k+1)} (hS : integral S) :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), mass (projectedSlice S hS t) ≠ ⊤ := by
  have hn := normal_of_integral hS
  obtain ⟨m⟩ := exists_massRepresentation S hn
  obtain ⟨b⟩ := exists_massRepresentation (bdry S) (normal_bdry hn)
  filter_upwards [ae_restrict_of_ae (m.ae_normal_cutSlice b hn (timeCoord d))] with t ht
  exact ne_top_of_le_ne_top (mass_finite ht) (projectedSlice_mass_le_cutSlice hS m b t)

/-- Slicing the product of the unit time interval with an integral current recovers
the original current throughout the interval. -/
theorem projectedSlice_cylinder {d k : ℕ} {T : Functional d k} (hT : integral T)
    {t : ℝ} (ht : t ∈ Ioc 0 1) :
    projectedSlice (cylinder T (mass_finite (normal_of_integral hT))) (cylinder_integral hT) t = T := by
  let U := cylinder T (mass_finite (normal_of_integral hT))
  have hzero : projectedBelow U (rectifiable_of_integral (cylinder_integral hT)) t = 0 := by
    ext ω
    apply tendsto_nhds_unique (projectedBelow_limit _ ω t)
    simpa only [U, cylinder_lowerTimeTest, LinearMap.zero_apply] using
      (tendsto_const_nhds (x := (0 : ℝ)) : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  rw [projectedSlice, hzero, projectedBelow_boundary hT (cylinder_integral hT) rfl ht,
    bdry_zero, zero_sub, neg_neg]

/-- The cylinder over a unit coordinate cube forces the projected-slice mass coefficient
to be at least one in each dimension with `k ≤ d`. -/
theorem one_le_projectedSlice_mass_constant {d k : ℕ} (hd : k ≤ d) {C : ℝ≥0∞}
    (hC : ∀ {S : Functional (d+1) (k+1)} (hS : integral S),
      (∫⁻ t in Ioc (0 : ℝ) 1, mass (projectedSlice S hS t)) ≤ C * mass S) :
    1 ≤ C := by
  classical
  let Q : Cube d k := ⟨0, Fin.castLEOrderEmb hd⟩
  let A : Chain d k ℤ := Finsupp.single Q 1
  let T := chainCurrent 1 (castInt A)
  have hT : integral T := chainCurrent_integral zero_le_one A
  let U := cylinder T (mass_finite (normal_of_integral hT))
  have hU : integral U := cylinder_integral hT
  have hm : mass T = 1 := by
    rw [show T = chainCurrent 1 (castInt A) from rfl, chainCurrent_mass zero_lt_one]
    simp [A, castInt, FIFN.mass, weightedMass]
  have he : (∫⁻ t in Ioc (0 : ℝ) 1, mass (projectedSlice U hU t)) = 1 := by
    calc
      _ = ∫⁻ _ in Ioc (0 : ℝ) 1, mass T := by
        apply setLIntegral_congr_fun measurableSet_Ioc
        intro t ht
        exact congrArg mass (projectedSlice_cylinder hT ht)
      _ = 1 := by simp [hm, Real.volume_Ioc]
  calc
    1 ≤ C * mass U := he ▸ hC hU
    _ ≤ C * mass T := mul_le_mul_of_nonneg_left (cylinder_mass_le T _) zero_le
    _ = C := by rw [hm, mul_one]

end FIFN.Euclidean
