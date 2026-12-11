module

public import FIFN.Proofs.Deformation.RadialCone

/-! # Straight homotopy for a smooth deformation

The cylinder follows the line segment from each point to its image.
The mass estimate involves the displacement and the spatial derivatives
of the deformation, integrated against a measure dominating the current.
-/
@[expose] public section
noncomputable section
open scoped Classical NNReal ENNReal Topology BigOperators
open Set Filter MeasureTheory
namespace FIFN.Euclidean

def deformationPath {d} (f : E d → E d) (z : E (d+1)) :=
  spaceProj d z + z 0 • (f (spaceProj d z)-spaceProj d z)

theorem deformationPath_smooth {d} {f : E d → E d} (hf : ContDiff ℝ (⊤:ℕ∞) f) :
    ContDiff ℝ (⊤:ℕ∞) (deformationPath f) :=
  (spaceProj d).contDiff.add ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d+1)) 0).contDiff.smul
    ((hf.comp (spaceProj d).contDiff).sub (spaceProj d).contDiff))

theorem deformationPath_derivative {d} {f : E d → E d} (hf : ContDiff ℝ (⊤:ℕ∞) f)
    (z v : E (d+1)) : fderiv ℝ (deformationPath f) z v =
      spaceProj d v + (v 0 • (f (spaceProj d z)-spaceProj d z) +
        z 0 • (fderiv ℝ f (spaceProj d z) (spaceProj d v)-spaceProj d v)) := by
  let τ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d+1)) 0
  have hp := (spaceProj d).hasFDerivAt (x := z)
  have h := (hf.differentiable (by simp) (spaceProj d z)).hasFDerivAt.comp (f := spaceProj d) z hp
  have h' := hp.add ((τ.hasFDerivAt (x := z)).smul (h.sub hp))
  rw [show fderiv ℝ (deformationPath f) z = _ from h'.fderiv]
  exact congrArg (spaceProj d v + ·) (add_comm _ _)

def straightHomotopy {d k} {f : E d → E d} (hf : ContDiff ℝ (⊤:ℕ∞) f)
    (b : ContDiffBump (0:E d)) (T : Functional d k) (hm : mass T ≠ ⊤) : Functional d (k+1) :=
  pushWithCut _ (deformationPath_smooth hf) (radialCut b) (radialCut_smooth b)
    (radialCut_compact b) (cylinder T hm)

def deformationSpatialDerivative {d} (t : ℝ) (L : E d →L[ℝ] E d) : E d →L[ℝ] E d :=
  (1-t) • ContinuousLinearMap.id ℝ (E d) + t • L

theorem deformationSpatialDerivative_apply {d} (t : ℝ) (L : E d →L[ℝ] E d) (v : E d) :
    deformationSpatialDerivative t L v = v + t • (L v-v) := by
  simp [deformationSpatialDerivative,sub_smul,smul_sub]; abel

@[simp] private theorem deformationSpatialDerivative_one {d} (L : E d →L[ℝ] E d) : deformationSpatialDerivative 1 L = L := by
  ext v
  simp only [deformationSpatialDerivative_apply,one_smul]; abel_nf

@[simp] private theorem deformationSpatialDerivative_zero {d} (L : E d →L[ℝ] E d) : deformationSpatialDerivative 0 L = ContinuousLinearMap.id ℝ (E d) := by
  ext v
  simp only [deformationSpatialDerivative_apply,zero_smul,add_zero,ContinuousLinearMap.id_apply]

theorem deformationSpatialDerivative_norm {d} {t : ℝ} (ht : t ∈ Icc 0 1) (L : E d →L[ℝ] E d) :
    ‖deformationSpatialDerivative t L‖ ≤ max 1 ‖L‖ := by
  let M := max 1 ‖L‖
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2),Real.norm_of_nonneg ht.1]
  calc
    _ ≤ (1-t)*M + t*M := add_le_add (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.norm_id_le.trans (le_max_left ..)) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (le_max_right ..) ht.1)
    _ = _ := by ring

theorem straight_contraction {d k} {f : E d → E d} (hf : ContDiff ℝ (⊤:ℕ∞) f)
    (b : ContDiffBump (0:E d)) (t : ℝ) (x : E d) (ω : Test d (k+1)) :
    (timeTest (contractedForm d k) t (pullTest _ (deformationPath_smooth hf)
      (radialCut b) (radialCut_smooth b) (radialCut_compact b) ω)).val x =
      radialCut b (spaceTime t x) •
        ((ω.val (x+t • (f x-x))).curryLeft (f x-x)).compContinuousLinearMap
          (deformationSpatialDerivative t (fderiv ℝ f x)) := by
  ext v
  let w := ω.val (x+t • (f x-x))
  change radialCut b (spaceTime t x) * w (fun i => fderiv ℝ (deformationPath f) (spaceTime t x)
    (Fin.cons (α := fun _ : Fin (k+1) => E (d+1)) (timeVec d) (fun j => spaceTime 0 (v j)) i)) = _
  have he : (fun i => fderiv ℝ (deformationPath f) (spaceTime t x)
      (Fin.cons (α := fun _ : Fin (k+1) => E (d+1)) (timeVec d) (fun j => spaceTime 0 (v j)) i)) =
      Fin.cons (α := fun _ : Fin (k+1) => E d) (f x-x) (fun j => deformationSpatialDerivative t (fderiv ℝ f x) (v j)) := by
    funext i; cases i using Fin.cases <;> simp [deformationPath_derivative hf,deformationSpatialDerivative_apply,timeVec]
  rw [he]
  rfl

private theorem straight_spatial {d k} {f : E d → E d} (hf : ContDiff ℝ (⊤:ℕ∞) f)
    (b : ContDiffBump (0:E d)) (t : ℝ) (x : E d) (ω : Test d k) :
    (timeTest (spatialForm d k) t (pullTest _ (deformationPath_smooth hf)
      (radialCut b) (radialCut_smooth b) (radialCut_compact b) ω)).val x =
      radialCut b (spaceTime t x) • (ω.val (x+t • (f x-x))).compContinuousLinearMap
        (deformationSpatialDerivative t (fderiv ℝ f x)) := by
  ext v
  change radialCut b (spaceTime t x) * ω.val (x+t • (f x-x)) (fun j => fderiv ℝ (deformationPath f) (spaceTime t x)
    (spaceTime 0 (v j))) = _
  simp only [deformationPath_derivative hf,spaceProj_time,spaceTime_zero_coord,zero_smul,zero_add]
  change _ = radialCut b (spaceTime t x) * ω.val _ (fun j => deformationSpatialDerivative t _ (v j))
  simp only [deformationSpatialDerivative_apply]

private theorem straight_cut_at {d} (b : ContDiffBump (0:E d)) {t : ℝ} (ht : t ∈ Icc 0 1) (x : E d) :
    radialCut b (spaceTime t x) = b x := by
  let τ : ContDiffBump (0:ℝ) := ⟨2,3,by norm_num,by norm_num⟩
  have h : t ∈ Metric.closedBall (0:ℝ) τ.rIn := by
    rw [Metric.mem_closedBall,Real.dist_0_eq_abs,abs_of_nonneg ht.1]
    change t ≤ 2; linarith [ht.2]
  change τ t * b x = b x
  rw [τ.one_of_mem_closedBall h,one_mul]

private def straightPull {d k} {f : E d → E d} (hf : ContDiff ℝ (⊤:ℕ∞) f)
    (b : ContDiffBump (0:E d)) (ω : Test d k) :=
  pullTest _ (deformationPath_smooth hf) (radialCut b) (radialCut_smooth b) (radialCut_compact b) ω

private theorem straight_end_one {d k} {f : E d → E d} (hf : ContDiff ℝ (⊤:ℕ∞) f)
    (b : ContDiffBump (0:E d)) (ω : Test d k) :
    timeTest (spatialForm d k) 1 (straightPull hf b ω) = pullTest f hf b b.contDiff b.hasCompactSupport ω := by
    apply Subtype.ext
    funext x
    rw [straightPull,straight_spatial hf,straight_cut_at b (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)]
    simp only [deformationSpatialDerivative_one,one_smul]
    rw [show x+(f x-x) = f x by abel]
    rfl

private theorem straight_end_zero {d k} {f : E d → E d} (hf : ContDiff ℝ (⊤:ℕ∞) f)
    (b : ContDiffBump (0:E d)) (T : Functional d k) (hs : support T ⊆ Metric.ball 0 b.rIn)
    (ω : Test d k) : T (timeTest (spatialForm d k) 0 (straightPull hf b ω)) = T ω := by
    apply eval_eq_of_local
    intro x hx
    filter_upwards [b.eventuallyEq_one_of_mem_ball (hs hx)] with y hy
    rw [straightPull,straight_spatial hf,straight_cut_at b (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)]
    rw [show b y = 1 from hy,one_smul]
    simp only [zero_smul,add_zero,deformationSpatialDerivative_zero]; ext v; rfl

private theorem straight_cut_on_cylinder {d k} (b : ContDiffBump (0:E d))
    {T : Functional d k} (hn : normal T) (hs : support T ⊆ Metric.ball 0 b.rIn) :
    ∀ z ∈ support (cylinder T (mass_finite hn)), radialCut b =ᶠ[𝓝 z] 1 := by
  intro z hz
  obtain ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩ := cylinder_support_subset hn hz
  exact radialCut_one b ht (hs hx)

/-- The endpoint and boundary terms of the homotopy, with the orientation from
the identity to the deformation. -/
theorem bdry_straightHomotopy {d k} {f : E d → E d} (hf : ContDiff ℝ (⊤:ℕ∞) f)
    (b : ContDiffBump (0:E d)) {T : Functional d (k+1)} (hn : normal T)
    (hs : support T ⊆ Metric.ball 0 b.rIn) :
    bdry (straightHomotopy hf b T (mass_finite hn)) =
      pushWithCut f hf b b.contDiff b.hasCompactSupport T - T -
        straightHomotopy hf b (bdry T) (mass_finite (normal_bdry hn)) := by
  rw [straightHomotopy,bdry_pushWithCut _ _ _ _ _ _ (straight_cut_on_cylinder b hn hs),bdry_cylinder T hn]
  ext ω
  change T (timeTest _ 1 (straightPull hf b ω)) - T (timeTest _ 0 (straightPull hf b ω)) - _ = _ - _ - _
  rw [straight_end_one,straight_end_zero hf b T hs]
  rfl

/-- For a zero-current the formula consists of the two endpoints alone. -/
theorem bdry_straightHomotopy_zeroDegree {d} {f : E d → E d} (hf : ContDiff ℝ (⊤:ℕ∞) f)
    (b : ContDiffBump (0:E d)) {T : Functional d 0} (hn : normal T)
    (hs : support T ⊆ Metric.ball 0 b.rIn) : bdry (straightHomotopy hf b T (mass_finite hn)) =
      pushWithCut f hf b b.contDiff b.hasCompactSupport T - T := by
  rw [straightHomotopy,bdry_pushWithCut _ _ _ _ _ _ (straight_cut_on_cylinder b hn hs),bdry_cylinder_zeroDegree]
  ext ω
  change T (timeTest _ 1 (straightPull hf b ω)) - T (timeTest _ 0 (straightPull hf b ω)) = _ - _
  rw [straight_end_one,straight_end_zero hf b T hs]
  rfl

theorem straightPull_zeroDegree_value {d} {f : E d → E d} (hf : ContDiff ℝ (⊤:ℕ∞) f)
    (b : ContDiffBump (0:E d)) {t : ℝ} (ht : t ∈ Icc 0 1) (x : E d) (ω : Test d 1) :
    (timeTest (contractedForm d 0) t (pullTest _ (deformationPath_smooth hf) (radialCut b)
      (radialCut_smooth b) (radialCut_compact b) ω)).val x 0 =
      b x * ω.val (x+t • (f x-x)) (fun _ => f x-x) := by
  rw [straight_contraction hf,straight_cut_at b ht]
  change b x * ω.val _ (Fin.cons (α := fun _ : Fin 1 => E d) (f x-x) _) = _
  congr 2
  funext i
  obtain rfl := Fin.eq_zero i
  rfl

/-- The sharp pointwise estimate for the pulled-back time contraction of a unit-comass test. -/
theorem straight_contraction_norm {d k} {f : E d → E d} (hf : ContDiff ℝ (⊤:ℕ∞) f)
    (b : ContDiffBump (0:E d)) {t : ℝ} (ht : t ∈ Icc 0 1) (x : E d) (ω : Test d (k+1))
    :
    ‖(timeTest (contractedForm d k) t (pullTest _ (deformationPath_smooth hf)
      (radialCut b) (radialCut_smooth b) (radialCut_compact b) ω)).val x‖ ≤
      (‖ω.val (x+t • (f x-x))‖ * ‖f x-x‖) * (max 1 ‖fderiv ℝ f x‖)^k := by
  rw [straight_contraction hf,straight_cut_at b ht,norm_smul,Real.norm_of_nonneg b.nonneg]
  apply (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans
  apply (ContinuousAlternatingMap.norm_compContinuousLinearMap_le ..).trans
  simp only [Fintype.card_fin]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) (deformationSpatialDerivative_norm ht _) k)
    (pow_nonneg (norm_nonneg _) k) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  simpa only [ContinuousAlternatingMap.norm_curryLeft] using
    (ContinuousLinearMap.le_opNorm ((ω.val (x+t • (f x-x))).curryLeft) (f x-x))

private theorem straight_contraction_bound {d k} {f : E d → E d} (hf : ContDiff ℝ (⊤:ℕ∞) f)
    (b : ContDiffBump (0:E d)) {t : ℝ} (ht : t ∈ Icc 0 1) (x : E d) (ω : Test d (k+1))
    (hω : ∀ y, ‖ω.val y‖ ≤ 1) :
    ‖(timeTest (contractedForm d k) t (pullTest _ (deformationPath_smooth hf)
      (radialCut b) (radialCut_smooth b) (radialCut_compact b) ω)).val x‖ ≤
      ‖f x-x‖ * (max 1 ‖fderiv ℝ f x‖)^k := by
  exact (straight_contraction_norm hf b ht x ω).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) (hω _)) (by positivity))

/-- The mass of the homotopy is controlled by the displacement times the
spatial distortion to the degree of the input current. -/
theorem mass_straightHomotopy_le {d k} {f : E d → E d} (hf : ContDiff ℝ (⊤:ℕ∞) f)
    (b : ContDiffBump (0:E d)) (T : Functional d k) (hm : mass T ≠ ⊤)
    (μ : Measure (E d)) (hμ : ∀ ω : Test d k, ENNReal.ofReal |T ω| ≤ ∫⁻ x, ‖ω.val x‖ₑ ∂μ) :
    mass (straightHomotopy hf b T hm) ≤ ∫⁻ x, ‖f x-x‖ₑ * (max 1 ‖fderiv ℝ f x‖ₑ)^k ∂μ := by
  let M := ∫⁻ x, ‖f x-x‖ₑ * (max 1 ‖fderiv ℝ f x‖ₑ)^k ∂μ
  by_cases hM : M = ⊤
  · change _ ≤ M; rw [hM]; exact le_top
  apply iSup_le fun ω => iSup_le fun hω => ?_
  let Ω := pullTest _ (deformationPath_smooth hf) (radialCut b) (radialCut_smooth b) (radialCut_compact b) ω
  have H (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) : ‖T (timeTest (contractedForm d k) t Ω)‖ ≤ M.toReal := by
    rw [Real.norm_eq_abs]
    apply (ENNReal.ofReal_le_iff_le_toReal hM).mp
    apply (hμ _).trans (lintegral_mono fun x => ?_)
    have h := ENNReal.ofReal_le_ofReal (straight_contraction_bound hf b (by simpa using uIoc_subset_uIcc ht) x ω hω)
    simpa only [ENNReal.ofReal_mul (norm_nonneg _),ENNReal.ofReal_pow (le_max_of_le_right (norm_nonneg _)),
      ENNReal.ofReal_max,ENNReal.ofReal_one,ofReal_norm] using h
  have h := intervalIntegral.norm_integral_le_of_norm_le_const H
  change ENNReal.ofReal |∫ t in (0:ℝ)..1, T (timeTest _ t Ω)| ≤ M
  apply (ENNReal.ofReal_le_iff_le_toReal hM).mpr
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one,one_mul] using h

/-- The support of the homotopy is contained in the union of the actual line
segments swept out by the support of the original current. -/
theorem support_straightHomotopy {d k} {f : E d → E d} (hf : ContDiff ℝ (⊤:ℕ∞) f)
    (b : ContDiffBump (0:E d)) {T : Functional d k} (hT : normal T) :
    support (straightHomotopy hf b T (mass_finite hT)) ⊆
      (fun (p : ℝ × E d) => p.2+p.1 • (f p.2-p.2)) '' (Icc (0:ℝ) 1 ×ˢ support T) := by
  let G (p : ℝ × E d) := p.2+p.1 • (f p.2-p.2)
  have hG : Continuous G := continuous_snd.add (continuous_fst.smul ((hf.continuous.comp continuous_snd).sub continuous_snd))
  let K := G '' (Icc (0:ℝ) 1 ×ˢ support T)
  have hK : IsCompact K := (isCompact_Icc.prod (support_compact hT)).image hG
  intro z hz
  by_contra hn
  apply (notMem_support_iff _ _).mpr ⟨Kᶜ,hK.isClosed.isOpen_compl,hn,?_⟩ hz
  intro ω hω
  let Ω := pullTest _ (deformationPath_smooth hf) (radialCut b) (radialCut_smooth b) (radialCut_compact b) ω
  change (∫ t in (0:ℝ)..1, T (timeTest _ t Ω)) = 0
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  rw [←map_zero T]
  apply eval_eq_of_local T
  intro x hx
  have hnot : G (t,x) ∈ (tsupport ω.val)ᶜ := fun h => hω h ⟨(t,x),⟨⟨ht.1.le,ht.2⟩,hx⟩,rfl⟩
  have hv := (hG.comp (continuous_const.prodMk continuous_id)).continuousAt.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
  filter_upwards [hv] with y hy
  rw [show Ω = _ from rfl,straight_contraction hf]
  have he : ω.val (y+t • (f y-y)) = 0 := image_eq_zero_of_notMem_tsupport hy
  rw [he]
  ext v
  change radialCut b (spaceTime t y) * 0 = 0
  exact mul_zero _

end FIFN.Euclidean
