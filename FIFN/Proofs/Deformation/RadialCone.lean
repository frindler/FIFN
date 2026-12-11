module

public import FIFN.Proofs.Currents.SmoothPush
public import FIFN.Proofs.Deformation.VertexDeformation
public import FIFN.Proofs.Slicing.CylinderComparison

/-! # The straight radial homotopy for compact normal currents -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open Set MeasureTheory Filter
namespace FIFN.Euclidean

/-- The support of the cylinder lies over the support of the current at times in [0,1]. -/
theorem cylinder_support_subset {d k} {T : Functional d k} (hT : normal T) :
    support (cylinder T (mass_finite hT)) ⊆
      Function.uncurry spaceTime '' (Icc (0:ℝ) 1 ×ˢ support T) := by
  let K := Function.uncurry spaceTime '' (Icc (0:ℝ) 1 ×ˢ support T)
  have hK : IsCompact K := (isCompact_Icc.prod (support_compact hT)).image spaceTime_smooth.continuous
  intro z hz
  by_contra hn
  apply (notMem_support_iff _ _).mpr ⟨Kᶜ,hK.isClosed.isOpen_compl,hn,?_⟩ hz
  intro ω hω
  change (∫ t in (0:ℝ)..1, T (timeTest _ t ω)) = 0
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  apply eval_zero_off_support
  exact disjoint_left.mpr fun x hx hs => hω (timeTest_tsupport _ _ ω hx) ⟨(t,x),⟨⟨ht.1.le,ht.2⟩,hs⟩,rfl⟩

def radialMap {d} (a : E d) (z : E (d+1)) := a + (z 0) • (spaceProj d z - a)

theorem radialMap_smooth {d} (a : E d) : ContDiff ℝ (⊤ : ℕ∞) (radialMap a) :=
  contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d+1)) 0).contDiff.smul
    ((spaceProj d).contDiff.sub contDiff_const))

theorem radialMap_deriv {d} (a : E d) (z : E (d+1)) (v : E (d+1)) :
    fderiv ℝ (radialMap a) z v = v 0 • (spaceProj d z-a) + z 0 • spaceProj d v := by
  let τ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d+1)) 0
  have H := ((τ.hasFDerivAt (x := z)).smul ((spaceProj d).hasFDerivAt.sub_const a)).const_add a
  rw [show fderiv ℝ (radialMap a) z = _ from H.fderiv]
  exact add_comm _ _

/-- Spatial and time cutoffs. The former also bounds the length of radial segments. -/
def radialCut {d} {a : E d} (b : ContDiffBump a) (z : E (d+1)) : ℝ :=
  (⟨2,3,by norm_num,by norm_num⟩ : ContDiffBump (0:ℝ)) (z 0) * b (spaceProj d z)

theorem radialCut_smooth {d} {a : E d} (b : ContDiffBump a) : ContDiff ℝ (⊤ : ℕ∞) (radialCut b) :=
  ((⟨2,3,by norm_num,by norm_num⟩ : ContDiffBump (0:ℝ)).contDiff.comp
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d+1)) 0).contDiff).mul (b.contDiff.comp (spaceProj d).contDiff)

theorem radialCut_compact {d} {a : E d} (b : ContDiffBump a) : HasCompactSupport (radialCut b) := by
  let τ : ContDiffBump (0:ℝ) := ⟨2,3,by norm_num,by norm_num⟩
  apply HasCompactSupport.of_support_subset_isCompact
    ((τ.hasCompactSupport.prod b.hasCompactSupport).image spaceTime_smooth.continuous)
  intro z hz
  have hn : τ (z 0) * b (spaceProj d z) ≠ 0 := hz
  exact ⟨(z 0,spaceProj d z),⟨subset_tsupport _ (left_ne_zero_of_mul hn),
    subset_tsupport _ (right_ne_zero_of_mul hn)⟩,spaceTime_recover z⟩

theorem radialCut_one {d} {a x : E d} (b : ContDiffBump a) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hx : x ∈ Metric.ball a b.rIn) : radialCut b =ᶠ[𝓝 (spaceTime t x)] 1 := by
  let τ : ContDiffBump (0:ℝ) := ⟨2,3,by norm_num,by norm_num⟩
  let π := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d+1)) 0
  have hτ := τ.eventuallyEq_one_of_mem_ball (x := t) (by
    change dist t 0 < 2; rw [Real.dist_0_eq_abs,abs_of_nonneg ht.1]; linarith [ht.2])
  have hπ : Tendsto π (𝓝 (spaceTime t x)) (𝓝 t) := π.continuous.continuousAt
  have hp : Tendsto (spaceProj d) (𝓝 (spaceTime t x)) (𝓝 x) := (spaceProj d).continuous.continuousAt
  filter_upwards [hπ.eventually hτ,hp.eventually (b.eventuallyEq_one_of_mem_ball hx)] with z hz hz'
  change τ (π z) * b (spaceProj d z) = 1
  rw [show τ (π z) = 1 from hz,show b (spaceProj d z) = 1 from hz',one_mul]

def radialCone {d k} {a : E d} (b : ContDiffBump a) (T : Functional d k) (hm : mass T ≠ ⊤) :
    Functional d (k+1) :=
  pushWithCut (radialMap a) (radialMap_smooth a) (radialCut b) (radialCut_smooth b)
    (radialCut_compact b) (cylinder T hm)

private theorem radial_contract {d k} {a : E d} (b : ContDiffBump a) (ω : Test d (k+1))
    (t : ℝ) (x : E d) :
    (timeTest (contractedForm d k) t (pullTest (radialMap a) (radialMap_smooth a)
      (radialCut b) (radialCut_smooth b) (radialCut_compact b) ω)).val x =
      (radialCut b (spaceTime t x) * t^k) • (ω.val (segmentPath a x t)).curryLeft (x-a) := by
  ext v
  let w := ω.val (segmentPath a x t)
  change radialCut b (spaceTime t x) *
      w (fun i => fderiv ℝ (radialMap a) (spaceTime t x) (Fin.cons (α := fun _ : Fin (k+1) => E (d+1)) (timeVec d) (fun j => spaceTime 0 (v j)) i)) =
    (radialCut b (spaceTime t x) * t^k) * w (Fin.cons (x-a) v)
  have hd : (fun i => fderiv ℝ (radialMap a) (spaceTime t x) (Fin.cons (α := fun _ : Fin (k+1) => E (d+1)) (timeVec d) (fun j => spaceTime 0 (v j)) i)) =
      Fin.cons (α := fun _ : Fin (k+1) => E d) (x-a) (fun j => t • v j) := by
    funext i; cases i using Fin.cases <;> simp [radialMap_deriv,timeVec]
  rw [hd]
  have H := (w.curryLeft (x-a)).toAlternatingMap.map_smul_univ (fun _ : Fin k => t) v
  change _ * (w.curryLeft (x-a)) (fun j => t • v j) = _
  have hcons : Matrix.vecCons (x-a) v = Fin.cons (x-a) v := by
    funext i; cases i using Fin.cases <;> rfl
  rw [show (w.curryLeft (x-a)) (fun j => t • v j) = t^k * w (Fin.cons (x-a) v) by simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,ContinuousAlternatingMap.coe_toAlternatingMap,ContinuousAlternatingMap.curryLeft_apply_apply,hcons] using H]
  ring

theorem mass_radialCone {d k} {a : E d} (b : ContDiffBump a) (T : Functional d k) (hm : mass T ≠ ⊤) :
    mass (radialCone b T hm) ≤ ENNReal.ofReal b.rOut * mass T := by
  apply iSup_le fun ω => iSup_le fun hω => ?_
  let Ω := pullTest (radialMap a) (radialMap_smooth a) (radialCut b) (radialCut_smooth b) (radialCut_compact b) ω
  have hbound (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) (x : E d) :
      ‖(timeTest (contractedForm d k) t Ω).val x‖ ≤ b.rOut := by
    have hI : t ∈ Icc (0:ℝ) 1 := by simpa using uIoc_subset_uIcc ht
    rw [show Ω = _ from rfl,radial_contract,norm_smul,Real.norm_eq_abs]
    let τ : ContDiffBump (0:ℝ) := ⟨2,3,by norm_num,by norm_num⟩
    have hcut : radialCut b (spaceTime t x) ∈ Icc 0 1 := ⟨mul_nonneg τ.nonneg b.nonneg,
      (mul_le_of_le_one_left b.nonneg τ.le_one).trans b.le_one⟩
    by_cases hx : b.rOut ≤ dist x a
    · simp [radialCut,b.zero_of_le_dist hx,b.rOut_pos.le]
    · have hnorm := (ω.val (segmentPath a x t)).curryLeft.le_opNorm (x-a)
      have hc : ‖(ω.val (segmentPath a x t)).curryLeft (x-a)‖ ≤ dist x a := by
        apply hnorm.trans
        simpa [dist_eq_norm] using mul_le_mul_of_nonneg_right (hω (segmentPath a x t)) (norm_nonneg (x-a))
      exact (mul_le_of_le_one_left (norm_nonneg _) (by
        rw [abs_of_nonneg (mul_nonneg hcut.1 (pow_nonneg hI.1 _))]
        exact (mul_le_of_le_one_left (pow_nonneg hI.1 _) hcut.2).trans (pow_le_one₀ hI.1 hI.2))).trans (hc.trans (le_of_not_ge hx))
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (C := (mass T).toReal * b.rOut) (f := fun t => T (timeTest (contractedForm d k) t Ω))
    (fun t ht => by simpa only [Real.norm_eq_abs] using abs_eval_le hm _ b.rOut_pos.le (hbound t ht))
  change ENNReal.ofReal |∫ t in (0:ℝ)..1, T (timeTest _ t Ω)| ≤ _
  have h' := ENNReal.ofReal_le_ofReal H
  rw [mul_comm (ENNReal.ofReal b.rOut),←ENNReal.ofReal_toReal hm,←ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one,one_mul] using h'

private theorem radial_spatial {d k} {a : E d} (b : ContDiffBump a) (ω : Test d k)
    (t : ℝ) (x : E d) :
    (timeTest (spatialForm d k) t (pullTest (radialMap a) (radialMap_smooth a)
      (radialCut b) (radialCut_smooth b) (radialCut_compact b) ω)).val x =
      (radialCut b (spaceTime t x) * t^k) • ω.val (segmentPath a x t) := by
  ext v
  let w := ω.val (segmentPath a x t)
  change radialCut b (spaceTime t x) * w (fun i => fderiv ℝ (radialMap a)
    (spaceTime t x) (spaceTime 0 (v i))) = (radialCut b (spaceTime t x) * t^k) * w v
  simp only [radialMap_deriv,spaceTime_zero_coord,zero_smul,spaceProj_time,zero_add]
  have H := w.toAlternatingMap.map_smul_univ (fun _ : Fin k => t) v
  rw [show w (fun i => t • v i) = t^k * w v by simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,ContinuousAlternatingMap.coe_toAlternatingMap,ContinuousAlternatingMap.curryLeft_apply_apply] using H]
  ring

/-- The boundary of the radial homotopy is the input minus the homotopy of its boundary. -/
theorem bdry_radialCone {d k} {a : E d} (b : ContDiffBump a) (T : Functional d (k+1))
    (hn : normal T) (hs : support T ⊆ Metric.ball a b.rIn) :
    bdry (radialCone b T (mass_finite hn)) = T - radialCone b (bdry T) (mass_finite (normal_bdry hn)) := by
  have h1 : ∀ z ∈ support (cylinder T (mass_finite hn)), radialCut b =ᶠ[𝓝 z] 1 := by
    intro z hz
    obtain ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩ := cylinder_support_subset hn hz
    exact radialCut_one b ht (hs hx)
  rw [radialCone,bdry_pushWithCut _ _ _ _ _ _ h1,bdry_cylinder T hn]
  ext ω
  let Ω := pullTest (radialMap a) (radialMap_smooth a) (radialCut b) (radialCut_smooth b) (radialCut_compact b) ω
  have h₁ : timeEmbed 1 T Ω = T ω := by
    apply eval_eq_of_local T
    intro x hx
    have h := (radialCut_one b (t := 1) ⟨zero_le_one,le_rfl⟩ (hs hx)).comp_tendsto
      ((spaceTime_smooth.comp (contDiff_const.prodMk contDiff_id)).continuous.continuousAt
        (f := spaceTime (d := d) 1) (x := x))
    filter_upwards [h] with y hy
    change (timeTest _ 1 Ω).val y = ω.val y
    rw [show Ω = _ from rfl,radial_spatial,show radialCut b (spaceTime 1 y) = 1 from hy]
    simp [segmentPath]
  have h₀ : timeEmbed 0 T Ω = 0 := by
    have e : timeTest (spatialForm d (k+1)) 0 Ω = 0 := by
      apply Subtype.ext
      funext x
      rw [show Ω = _ from rfl,radial_spatial]; simp
    change T (timeTest _ 0 Ω) = 0
    rw [e,map_zero]
  change timeEmbed 1 T Ω - timeEmbed 0 T Ω - _ = T ω - _
  rw [h₁,h₀,sub_zero]; rfl

theorem support_radialCone {d k} {a : E d} (b : ContDiffBump a) (T : Functional d k)
    (hn : normal T) {r : ℝ} (hs : support T ⊆ Metric.closedBall a r) :
    support (radialCone b T (mass_finite hn)) ⊆ Metric.cthickening r (support T) := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := support_pushWithCut _ _ _ _ _ _ (cylinder_support_compact hn) hz
  obtain ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩ := cylinder_support_subset hn hu
  exact Metric.mem_cthickening_of_dist_le _ x r _ hx ((dist_segmentPath_right a x ht).trans (hs hx))

theorem radialCone_normal {d k} {a : E d} (b : ContDiffBump a) {T : Functional d (k+1)}
    (hn : normal T) (hs : support T ⊆ Metric.ball a b.rIn) : normal (radialCone b T (mass_finite hn)) := by
  have hc := cylinder_support_compact hn
  refine ⟨(hc.image (radialMap_smooth a).continuous).of_isClosed_subset (isClosed_support _)
    (support_pushWithCut _ _ _ _ _ _ hc),ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mass_finite hn)) (mass_radialCone ..),?_⟩
  rw [bdry_radialCone b T hn hs]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨mass_finite hn,
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mass_finite (normal_bdry hn))) (mass_radialCone ..)⟩) (mass_sub ..)

/-- The cone of an integral zero-current is a finite integer sum of radial segments. -/
theorem radialCone_integral_zeroDegree {d} {a : E d} (b : ContDiffBump a) {T : Functional d 0}
    (hi : integral T) (hs : support T ⊆ Metric.ball a b.rIn) :
    integral (radialCone b T (mass_finite (normal_of_integral hi))) := by
  obtain ⟨m,rfl⟩ := exists_atoms hi.2
  let q x := (m x:ℝ) • segmentCurrent a x
  have he : radialCone b (atomCurrent m) (mass_finite (normal_of_integral hi)) = ∑ x ∈ m.support, q x := by
    ext ω
    let Ω := pullTest (radialMap a) (radialMap_smooth a) (radialCut b) (radialCut_smooth b) (radialCut_compact b) ω
    change (∫ t in (0:ℝ)..1, atomCurrent m (timeTest (contractedForm d 0) t Ω)) = _
    rw [intervalIntegral.integral_congr (g := fun t => ∑ x ∈ m.support, (m x:ℝ) *
      ω.val (segmentPath a x t) (fun _ => x-a)) (by
      intro t ht
      dsimp only
      rw [atomCurrent_apply]
      apply Finset.sum_congr rfl
      intro x hx
      have h1 := (radialCut_one b (x := x) (by simpa using ht : t ∈ Icc 0 1)
        (hs (by rwa [support_atomCurrent]))).eq_of_nhds
      rw [show Ω = _ from rfl,radial_contract,show radialCut b (spaceTime t x) = 1 from h1]
      simp only [pow_zero,mul_one,one_smul]
      apply congrArg ((m x:ℝ) * ·)
      change ω.val (segmentPath a x t) (Fin.cons (x-a) (0 : Fin 0 → E d)) = _
      apply congrArg (ω.val (segmentPath a x t)); funext j; fin_cases j; rfl)]
    rw [intervalIntegral.integral_finsetSum (fun x _ =>
      ((segmentContinuous a x ω).intervalIntegrable ..).const_mul _)]
    simp only [LinearMap.sum_apply,intervalIntegral.integral_const_mul]
    rfl
  rw [he]
  apply integral_current_sum
  intro x _
  change integral ((m x:ℝ) • segmentCurrent a x)
  rw [Int.cast_smul_eq_zsmul ℝ (m x) (segmentCurrent a x)]
  exact integral_zsmul (segment_integral ..) _

end FIFN.Euclidean
