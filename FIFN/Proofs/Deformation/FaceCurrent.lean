module

public import FIFN.Proofs.Deformation.RelativeFaceMap
public import FIFN.Proofs.Currents.WeakCurrentLimit

/-! # Projection of a normal current to the boundary of a cube

The mass measure controls the singularity at a common center for the current
and its boundary. Tests supported away from the frontier vanish in the limit.
-/
@[expose] public section
noncomputable section
open scoped NNReal ENNReal Topology
open Set Metric MeasureTheory Filter
namespace FIFN.Euclidean

def faceEnergy {d} (p : ℕ) (μ : Measure (E d)) (a : E d) :=
  ∫⁻ x, (‖a-x‖ₑ ^ p)⁻¹ ∂μ

theorem measurable_faceWeight {d} (p : ℕ) (a : E d) :
    Measurable (fun x : E d => (‖a-x‖ₑ ^ p)⁻¹) :=
  ((measurable_const.sub measurable_id).enorm.pow_const p).inv

private theorem measurable_one_add_faceWeight {d} (p : ℕ) (a : E d) :
    Measurable (fun x : E d => 1+(‖a-x‖ₑ^p)⁻¹) := measurable_const.add (measurable_faceWeight p a)

theorem faceEnergy_le {d j p} (hp : p ≤ j) (μ : Measure (E d)) (a : E d) :
    faceEnergy p μ a ≤ μ univ + centerCost j 1 μ a := by
  calc
    _ ≤ ∫⁻ x, 1 + projectionWeight d j 1 (a-x) ∂μ := by
      apply lintegral_mono
      intro x
      change (‖a-x‖ₑ^p)⁻¹ ≤ 1 + projectionWeight d j 1 (a-x)
      by_cases hx : a-x ∈ ball (0:E d) 1
      · rw [projectionWeight,indicator_of_mem hx]
        apply le_trans (b := (‖a-x‖ₑ ^ j)⁻¹) _ (by exact le_add_self)
        apply ENNReal.inv_le_inv.mpr
        apply pow_le_pow_of_le_one (by positivity) _ hp
        rw [←ofReal_norm,←ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hx).le
      · rw [projectionWeight,indicator_of_notMem hx,add_zero,←inv_one (G := ℝ≥0∞)]
        apply ENNReal.inv_le_inv.mpr (one_le_pow₀ _)
        rw [←ofReal_norm,←ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (not_lt.mp (mt mem_ball_zero_iff.mpr hx))
    _ = _ := by simp [lintegral_add_left measurable_const,centerCost]

theorem ae_ne_faceCenter {d j} {μ : Measure (E d)} {a : E d} (hj : 0 < j)
    (h : faceEnergy j μ a ≠ ⊤) : ∀ᵐ x ∂μ, x ≠ a := by
  filter_upwards [ae_lt_top (measurable_faceWeight j a) h] with x hx
  rintro rfl
  simp [zero_pow hj.ne'] at hx

/-- The dimensional bound holds globally for every smaller exponent as well.
A positive common exponent excludes atoms at the chosen center for both measures. -/
theorem exists_face_energy_center {d j} (hj : j < d) :
    ∃ K : ℝ≥0, ∀ (μ ν : Measure (E d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∃ a : E d, ‖a‖ ≤ 1/2 ∧ ∀ p ≤ j,
        faceEnergy p μ a ≤ K * μ univ ∧ faceEnergy p ν a ≤ K * ν univ := by
  obtain ⟨C,hC⟩ := exists_common_projection_center hj hj 1 (by norm_num : (0:ℝ)<1/2)
  refine ⟨1+C,?_⟩
  intro μ ν _ _
  obtain ⟨a,ha,hμ,hν⟩ := hC μ ν
  refine ⟨a,(mem_ball_zero_iff.mp ha).le,?_⟩
  intro p hp
  push_cast
  simp only [add_mul,one_mul]
  exact ⟨(faceEnergy_le hp μ a).trans (add_le_add_right hμ _),
    (faceEnergy_le hp ν a).trans (add_le_add_right hν _)⟩

def faceCut (d : ℕ) : ContDiffBump (0:E d) where
  rIn := 2*d+2
  rOut := 2*d+3
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

theorem centeredFace_subset_faceCut (d : ℕ) :
    centeredFace (0:E d) ⊆ ball 0 (faceCut d).rIn := by
  intro x hx
  have h := mem_closedBall_zero_iff.mp (centeredFace_outer (a := (0:E d)) (by simp) hx)
  apply mem_ball_zero_iff.mpr
  change ‖x‖ < 2*d+2
  linarith

def facePushSeq {d p} {a : E d} (ha : ‖a‖ ≤ 1/2) (T : Functional d p) (n : ℕ) :=
  pushWithCut _ (relativeFaceMap_smooth ha n) (faceCut d) (faceCut d).contDiff (faceCut d).hasCompactSupport T

theorem mass_facePushSeq {d p} {a : E d} (ha : ‖a‖ ≤ 1/2) {T : Functional d p}
    (m : MassRepresentation T) (n : ℕ) :
    mass (facePushSeq ha T n) ≤ (relativeDistortion d : ℝ≥0∞)^p * (m.μ univ + faceEnergy p m.μ a) := by
  have h := m.mass_push_restrict_le univ MeasurableSet.univ _ (relativeFaceMap_smooth ha n)
    (faceCut d) (faceCut d).contDiff (faceCut d).hasCompactSupport
    (fun x => (abs_of_nonneg (faceCut d).nonneg).le.trans (faceCut d).le_one)
  rw [m.restrict_univ,Measure.restrict_univ] at h
  apply h.trans
  have hI : (∫⁻ x, 1 + (‖a-x‖ₑ^p)⁻¹ ∂m.μ) = m.μ univ + faceEnergy p m.μ a := by
    simp [lintegral_add_left measurable_const,faceEnergy]
  rw [←hI,←lintegral_const_mul _ (measurable_one_add_faceWeight p a)]
  exact lintegral_mono (relativeFaceMap_derivative_pow ha n p)

theorem bdry_facePushSeq {d k} {a : E d} (ha : ‖a‖ ≤ 1/2) {T : Functional d (k+1)}
    (hs : support T ⊆ centeredFace 0) (n : ℕ) :
    bdry (facePushSeq ha T n) = facePushSeq ha (bdry T) n :=
  bdry_pushWithCut _ _ _ _ _ _ fun _ hx =>
    (faceCut d).eventuallyEq_one_of_mem_ball (centeredFace_subset_faceCut d (hs hx))


private theorem enorm_facePull_le {d p} {a : E d} (ha : ‖a‖ ≤ 1/2) (n : ℕ)
    (ω : Test d p) {B : ℝ} (hB : ∀ z, ‖ω.val z‖ ≤ B) (x : E d) :
    ‖(pullTest _ (relativeFaceMap_smooth ha n) (faceCut d) (faceCut d).contDiff
      (faceCut d).hasCompactSupport ω).val x‖ₑ ≤
      (ENNReal.ofReal B * (relativeDistortion d : ℝ≥0∞)^p) * (1 + (‖a-x‖ₑ^p)⁻¹) := by
  let F := relativeFaceMap a n
  have h : ‖(faceCut d) x • (ω.val (F x)).compContinuousLinearMap (fderiv ℝ F x)‖ ≤
      B * ‖fderiv ℝ F x‖^p := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (faceCut d).nonneg]
    apply (mul_le_of_le_one_left (norm_nonneg _) (faceCut d).le_one).trans
    apply ((ω.val (F x)).norm_compContinuousLinearMap_le _).trans
    simpa only [Fintype.card_fin] using mul_le_mul_of_nonneg_right (hB _) (pow_nonneg (norm_nonneg _) p)
  rw [←ofReal_norm]
  apply (ENNReal.ofReal_le_ofReal h).trans
  rw [ENNReal.ofReal_mul (by exact (norm_nonneg _).trans (hB 0)),ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm,mul_assoc]
  apply mul_le_mul_right
  exact relativeFaceMap_derivative_pow ha n p x

/-- On a test supported away from the frontier the entire sequence converges to zero. -/
theorem facePushSeq_tendsto_zero {d p} {a : E d} (ha : ‖a‖ ≤ 1/2)
    {T : Functional d p} (m : MassRepresentation T) (hE : faceEnergy p m.μ a ≠ ⊤)
    (hμ : ∀ᵐ x ∂m.μ, x ≠ a) (ω : Test d p)
    (hω : tsupport ω.val ⊆ (frontier (centeredFace (0 : E d)))ᶜ) :
    Tendsto (fun n => ENNReal.ofReal |facePushSeq ha T n ω|) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := ω.property.2.exists_bound_of_continuous ω.property.1.continuous
  let η (n : ℕ) := pullTest _ (relativeFaceMap_smooth ha n) (faceCut d) (faceCut d).contDiff
    (faceCut d).hasCompactSupport ω
  let D := ENNReal.ofReal B * (relativeDistortion d : ℝ≥0∞)^p
  have hlim : ∀ᵐ x ∂m.μ, Tendsto (fun n => ‖(η n).val x‖ₑ) atTop (𝓝 (0:ℝ≥0∞)) := by
    filter_upwards [hμ] with x hx
    have hpt : singularFaceMap a x ∈ (tsupport ω.val)ᶜ :=
      fun h => hω h (singularFaceMap_mem_frontier ha hx)
    apply tendsto_const_nhds.congr'
    filter_upwards [(relativeFaceMap_tendsto ha x).eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds hpt)] with n hn
    have hz := image_eq_zero_of_notMem_tsupport (f := ω.val) hn
    change 0 = ‖(faceCut d) x • (ω.val (relativeFaceMap a n x)).compContinuousLinearMap _‖ₑ
    rw [hz,show (0 : Covector d p).compContinuousLinearMap (fderiv ℝ (relativeFaceMap a n) x) = 0 by ext; rfl]
    rw [smul_zero,←ofReal_norm,norm_zero,ENNReal.ofReal_zero]
  have hI := tendsto_lintegral_of_dominated_convergence (μ := m.μ)
    (fun x => D * (1 + (‖a-x‖ₑ^p)⁻¹)) (fun n => (η n).property.1.continuous.enorm.measurable)
    (fun n => Eventually.of_forall (enorm_facePull_le ha n ω hB))
    (by
      rw [lintegral_const_mul _ (measurable_one_add_faceWeight p a),lintegral_add_left measurable_const]
      apply ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top))
      exact ENNReal.add_ne_top.mpr ⟨by simp,hE⟩) hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hI)
    (fun _ => bot_le)
  intro n
  have H := m.restrict_eval_bound univ MeasurableSet.univ (η n)
  rw [m.restrict_univ,Measure.restrict_univ] at H
  apply (ENNReal.ofReal_le_ofReal H).trans_eq
  rw [ofReal_integral_eq_lintegral_ofReal (test_integrable m.μ (η n)).norm
    (Eventually.of_forall fun _ => norm_nonneg _)]
  simp only [ofReal_norm]

theorem support_weak_facePush {d p} {a : E d} (ha : ‖a‖ ≤ 1/2)
    {T : Functional d p} (m : MassRepresentation T) (hE : faceEnergy p m.μ a ≠ ⊤)
    (hμ : ∀ᵐ x ∂m.μ, x ≠ a) {C : ℝ≥0} (hC : ∀ n, mass (facePushSeq ha T n) ≤ C) :
    support (weakCurrentLimit _ hC) ⊆ frontier (centeredFace (0:E d)) := by
  intro x hx
  by_contra hn
  apply (notMem_support_iff _ _).mpr ⟨_,isClosed_frontier.isOpen_compl,hn,?_⟩ hx
  intro ω hω
  have hz := tendsto_nhds_unique ((ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_weakCurrentLimit _ hC ω).abs) ((facePushSeq_tendsto_zero ha m hE hμ ω hω).mono_left currentLimitFilter_le)
  exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hz) (abs_nonneg _))


theorem frontier_centeredFace_subset (d : ℕ) :
    frontier (centeredFace (0:E d)) ⊆ centeredFace 0 :=
  (isClosed_centeredFace (0:E d)).frontier_subset

/-- Every regularization acts as the identity on currents carried by the frontier. -/
theorem facePushSeq_eq_of_support_frontier {d p} {a : E d} (ha : ‖a‖ ≤ 1/2) {T : Functional d p}
    (hs : support T ⊆ frontier (centeredFace (0:E d))) (n : ℕ) : facePushSeq ha T n = T := by
  ext ω
  apply eval_eq_of_local T
  intro x hx
  have he := relativeFaceMap_fixes_frontier ha (hs hx) n
  have hc := (faceCut d).eventuallyEq_one_of_mem_ball (centeredFace_subset_faceCut d (frontier_centeredFace_subset d (hs hx)))
  filter_upwards [he.eventually_nhds,hc] with y hy hb
  change relativeFaceMap a n =ᶠ[𝓝 y] id at hy
  change (faceCut d) y • (ω.val (relativeFaceMap a n y)).compContinuousLinearMap _ = _
  rw [show (faceCut d) y = 1 from hb,one_smul,hy.fderiv_eq,hy.eq_of_nhds,fderiv_id]
  ext v; rfl

private theorem faceSeq_bound {d p} {a : E d} (ha : ‖a‖ ≤ 1/2)
    {T : Functional d p} (m : MassRepresentation T) {K A : ℝ≥0}
    (hE : faceEnergy p m.μ a ≤ K * m.μ univ) (hA : relativeDistortion d ^ p ≤ A) :
    ∀ n, mass (facePushSeq ha T n) ≤ ((A*(1+K))*(mass T).toNNReal : ℝ≥0) := by
  intro n
  have hf : mass T ≠ ⊤ := m.total ▸ measure_ne_top _ _
  simp only [ENNReal.coe_mul,ENNReal.coe_toNNReal hf,mul_assoc]
  apply (mass_facePushSeq ha m n).trans
  rw [←m.total]
  apply mul_le_mul' (by exact_mod_cast hA)
  simpa only [ENNReal.coe_add,ENNReal.coe_one,add_mul,one_mul] using add_le_add le_rfl hE

/-- Simultaneous convergence of the smooth images of a current and of its boundary,
with separate mass bounds. The limit is a compact normal current on the frontier. -/
theorem exists_normal_face_projection {d k} (hk : k+1 < d) :
    ∃ C : ℝ≥0, ∀ (T : Functional d (k+1)), normal T → support T ⊆ centeredFace 0 →
      ∃ a : E d, ∃ ha : ‖a‖ ≤ 1/2, ∃ U : Functional d (k+1),
        normal U ∧ support U ⊆ frontier (centeredFace 0) ∧
        mass U ≤ C * mass T ∧ mass (bdry U) ≤ C * mass (bdry T) ∧
        (∀ ω, Tendsto (fun n => facePushSeq ha T n ω) currentLimitFilter (𝓝 (U ω))) ∧
        ∀ ω, Tendsto (fun n => facePushSeq ha (bdry T) n ω) currentLimitFilter (𝓝 (bdry U ω)) := by
  obtain ⟨K,hK⟩ := exists_face_energy_center hk
  let A := max (relativeDistortion d ^ (k+1)) (relativeDistortion d ^ k)
  let C := A*(1+K)
  refine ⟨C,?_⟩
  intro T hT hs
  obtain ⟨m⟩ := exists_massRepresentation T hT
  obtain ⟨b⟩ := exists_massRepresentation (bdry T) (normal_bdry hT)
  obtain ⟨a,ha,hE⟩ := hK m.μ b.μ
  have H := faceSeq_bound ha m (hE (k+1) le_rfl).1 (le_max_left _ (relativeDistortion d ^ k))
  have HB := faceSeq_bound ha b (hE k (by omega)).2 (le_max_right (relativeDistortion d ^ (k+1)) _)
  let U := weakCurrentLimit _ H
  have HB' (n : ℕ) : mass (bdry (facePushSeq ha T n)) ≤ (C*(mass (bdry T)).toNNReal : ℝ≥0) := by
    rw [bdry_facePushSeq ha hs]; exact HB n
  have hm : mass U ≤ C * mass T := by
    simpa only [ENNReal.coe_mul,ENNReal.coe_toNNReal (mass_finite hT),C,A] using mass_weakCurrentLimit _ H
  have hb : mass (bdry U) ≤ C * mass (bdry T) := by
    change mass (bdry (weakCurrentLimit _ H)) ≤ _
    rw [bdry_weakCurrentLimit _ H HB']
    simpa only [ENNReal.coe_mul,ENNReal.coe_toNNReal (mass_finite (normal_bdry hT))] using mass_weakCurrentLimit _ HB'
  have he : faceEnergy (k+1) m.μ a ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) (hE _ le_rfl).1
  have hsup := support_weak_facePush ha m he (ae_ne_faceCenter (Nat.succ_pos _) he) H
  have hcompact := (isCompact_closedBall (0:E d) (2*d+1)).of_isClosed_subset
    (isClosed_support U) ((hsup.trans (frontier_centeredFace_subset d)).trans (centeredFace_outer (by simp)))
  refine ⟨a,ha,U,⟨hcompact,ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (mass_finite hT)) hm,
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (mass_finite (normal_bdry hT))) hb⟩,
    hsup,hm,hb,tendsto_weakCurrentLimit _ H,?_⟩
  intro ω
  rw [show bdry U = _ from bdry_weakCurrentLimit _ H HB']
  simpa only [←bdry_facePushSeq ha hs] using tendsto_weakCurrentLimit (fun n => bdry (facePushSeq ha T n)) HB' ω

end FIFN.Euclidean
