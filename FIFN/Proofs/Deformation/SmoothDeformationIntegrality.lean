module
public import FIFN.Proofs.Deformation.DeformationArea
public import FIFN.Proofs.Deformation.DeformationChartPieces
public import FIFN.Proofs.Slicing.IntegralCylinder

/-! # Integrality of each smooth stage of a deformation -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical NNReal ENNReal Topology
open Set Filter MeasureTheory
namespace FIFN.Euclidean

theorem deformation_smooth_extension_on_compact {a d} {F : E a → E d} (hF : ContDiff ℝ (⊤:ℕ∞) F)
    (K : Set (E a)) (hK : IsCompact K) :
    ∃ G : E a → E d, ContDiff ℝ (⊤:ℕ∞) G ∧ (∃ L, LipschitzWith L G) ∧
      ∀ x ∈ K, G =ᶠ[𝓝 x] F := by
  obtain ⟨r,hr⟩ := hK.isBounded.subset_ball (0:E a)
  let b : ContDiffBump (0:E a) := ⟨max 1 r,max 1 r + 1,lt_of_lt_of_le zero_lt_one (le_max_left ..),by linarith⟩
  let G (x : E a) := b x • F x
  have hG : ContDiff ℝ (⊤:ℕ∞) G := b.contDiff.smul hF
  refine ⟨G,hG,ContDiff.lipschitzWith_of_hasCompactSupport (b.hasCompactSupport.smul_right) hG (by simp),?_⟩
  intro x hx
  filter_upwards [b.eventuallyEq_one_of_mem_ball ((Metric.ball_subset_ball (le_max_right _ _)) (hr hx))] with y hy
  change b y • F y = F y
  rw [show b y = 1 from hy,one_smul]

/-- Smooth pushforward preserves integer rectifiability whenever the cutoff is
locally one on the support of the current. -/
theorem deformation_push_rectifiable {a d k} {F : E a → E d} (hF : ContDiff ℝ (⊤:ℕ∞) F)
    (χ : E a → ℝ) (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hc : HasCompactSupport χ)
    (hI : ∀ x, χ x ∈ Icc 0 1) {T : Functional a k} (hT : integerRectifiable T)
    (h1 : ∀ x ∈ support T, χ =ᶠ[𝓝 x] 1) : integerRectifiable (pushWithCut F hF χ hχ hc T) := by
  obtain ⟨p,rfl⟩ := exists_chartFamily hT
  obtain ⟨q,hq,hq1⟩ := p.restrictWeights_cutoff_one χ hχ hI h1
  rw [←hq]
  obtain ⟨G,hG,⟨L,hL⟩,he⟩ := deformation_smooth_extension_on_compact hF _ hc
  have hpush : pushWithCut G hG χ hχ hc q.current = pushWithCut F hF χ hχ hc q.current := by
    ext ω
    apply congrArg q.current
    apply Subtype.ext; funext x
    by_cases hx : χ x = 0
    · simp [pullTest,hx]
    · have h := he x (subset_tsupport _ hx)
      change χ x • (ω.val (G x)).compContinuousLinearMap _ = χ x • (ω.val (F x)).compContinuousLinearMap _
      rw [h.eq_of_nhds,h.fderiv_eq]
  rw [←hpush]
  obtain ⟨C,hC,hA⟩ := jacobian_comp_bound (k := k) hL (hG.differentiable (by simp))
  let D (i : ℕ) (x : E k) := C*paramArea (q.chart i) (q.weight i) x
  obtain ⟨S,hr,ht⟩ := q.exists_rectifiable_push_limit (fun _ => G) (fun _ => hG)
    χ hχ hc (fun i => Eventually.of_forall (hq1 i))
    (fun i => G ∘ q.chart i) (fun i => ⟨_,hL.comp (q.lipschitz i).choose_spec⟩)
    (fun _ => Eventually.of_forall fun _ _ => ⟨tendsto_const_nhds,tendsto_const_nhds⟩)
    D (fun i => (q.area_integrable i).const_mul _) (by simpa [D,integral_const_mul] using q.area_summable.mul_left C)
    (fun _ i => by
      filter_upwards [(q.lipschitz i).choose_spec.ae_differentiableAt] with x hx
      simpa only [D,paramArea,mul_left_comm] using mul_le_mul_of_nonneg_left (hA _ x hx) (abs_nonneg (q.weight i x : ℝ)))
  have eq : pushWithCut G hG χ hχ hc q.current = S := by
    ext ω
    exact tendsto_nhds_unique tendsto_const_nhds (ht ω)
  rwa [eq]

theorem mass_cut_push_finite {a d k} {F : E a → E d} (hF : ContDiff ℝ (⊤:ℕ∞) F)
    (χ : E a → ℝ) (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hc : HasCompactSupport χ)
    (hI : ∀ x, χ x ∈ Icc 0 1) {T : Functional a k} (hm : mass T ≠ ⊤) :
    mass (pushWithCut F hF χ hχ hc T) ≠ ⊤ := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (hF.continuous_fderiv (by simp)).continuousOn
  let C := (max 1 B)^k
  have hC : 0 ≤ C := pow_nonneg (zero_le_one.trans (le_max_left ..)) _
  apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top)
  refine iSup_le fun ω => iSup_le fun hω => ENNReal.ofReal_le_ofReal (abs_eval_le hm _ hC ?_)
  intro x
  change ‖χ x • (ω.val (F x)).compContinuousLinearMap (fderiv ℝ F x)‖ ≤ C
  by_cases hx : χ x = 0
  · simpa [hx] using hC
  rw [norm_smul,Real.norm_of_nonneg (hI x).1]
  apply (mul_le_of_le_one_left (norm_nonneg _) (hI x).2).trans
  apply (ContinuousAlternatingMap.norm_compContinuousLinearMap_le ..).trans
  simp only [Fintype.card_fin]
  exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) k) (hω _)).trans
    (pow_le_pow_left₀ (norm_nonneg _) ((hB _ (subset_tsupport _ hx)).trans (le_max_right _ _)) _)

theorem deformation_support_push_subset {a d k} {F : E a → E d} (hf : ContDiff ℝ (⊤:ℕ∞) F)
    (χ : E a → ℝ) (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hc : HasCompactSupport χ) (T : Functional a k) :
    support (pushWithCut F hf χ hχ hc T) ⊆ F '' tsupport χ := by
  let K := F '' tsupport χ
  have hK : IsCompact K := hc.image hf.continuous
  intro x hx
  by_contra hn
  apply (notMem_support_iff _ _).mpr ⟨Kᶜ,hK.isClosed.isOpen_compl,hn,?_⟩ hx
  intro ω hω
  change T (pullTest F hf χ hχ hc ω) = 0
  suffices he : pullTest F hf χ hχ hc ω = 0 by rw [he,map_zero]
  apply Subtype.ext; funext z
  change χ z • (ω.val (F z)).compContinuousLinearMap _ = 0
  by_cases h : χ z = 0
  · simp [h]
  · have hw : ω.val (F z) = 0 := image_eq_zero_of_notMem_tsupport
        (fun h' => hω h' ⟨z,subset_tsupport _ h,rfl⟩)
    rw [hw]; ext v; exact mul_zero _

theorem deformation_push_integral {a d k} {F : E a → E d} (hf : ContDiff ℝ (⊤:ℕ∞) F)
    (χ : E a → ℝ) (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hc : HasCompactSupport χ)
    (hI : ∀ x, χ x ∈ Icc 0 1) {T : Functional a k} (hT : integral T)
    (h1 : ∀ x ∈ support T, χ =ᶠ[𝓝 x] 1) : integral (pushWithCut F hf χ hχ hc T) := by
  have hM := mass_cut_push_finite hf χ hχ hc hI (mass_finite (normal_of_integral hT))
  have hK := (hc.image hf.continuous).of_isClosed_subset (isClosed_support _) (deformation_support_push_subset hf χ hχ hc T)
  have hr := deformation_push_rectifiable hf χ hχ hc hI (rectifiable_of_integral hT) h1
  cases k with
  | zero => exact ⟨⟨hK,hM⟩,hr⟩
  | succ k =>
    have hb := bdry_pushWithCut F hf χ hχ hc T h1
    refine ⟨⟨hK,hM,?_⟩,hr,?_⟩
    · rw [hb]; exact mass_cut_push_finite hf χ hχ hc hI hT.1.2.2
    · rw [hb]; exact deformation_push_rectifiable hf χ hχ hc hI hT.2.2 (fun x hx => h1 x (support_bdry_subset T hx))

/-- Every smooth straight homotopy of a compactly supported integral current
is integral, in every degree including degree zero. -/
theorem straightHomotopy_integral {d k} {f : E d → E d} (hf : ContDiff ℝ (⊤:ℕ∞) f)
    (b : ContDiffBump (0:E d)) {T : Functional d k} (hT : integral T)
    (hs : support T ⊆ Metric.ball 0 b.rIn) :
    integral (straightHomotopy hf b T (mass_finite (normal_of_integral hT))) := by
  refine deformation_push_integral _ _ _ _ ?_ (cylinder_integral hT) ?_
  · intro z
    let τ : ContDiffBump (0:ℝ) := ⟨2,3,by norm_num,by norm_num⟩
    change τ (z 0) * b (spaceProj d z) ∈ Icc 0 1
    exact ⟨mul_nonneg τ.nonneg b.nonneg,(mul_le_of_le_one_left b.nonneg τ.le_one).trans b.le_one⟩
  · intro z hz
    obtain ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩ := cylinder_support_subset (normal_of_integral hT) hz
    exact radialCut_one b ht (hs hx)

end FIFN.Euclidean
