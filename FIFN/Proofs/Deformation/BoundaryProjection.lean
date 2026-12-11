module
public import FIFN.Proofs.Deformation.CubeFamilyDeformation
public import FIFN.Proofs.Slicing.ProjectedSlice

/-! # The last projection acts on the integral boundary

The real current has the dimension of the face in this step. Only its
boundary is projected. Adding the integral sweep to the real current gives
the projected boundary without a singular estimate in the critical degree.
-/
@[expose] public section
noncomputable section
open scoped NNReal ENNReal Topology Classical
open Set Filter Metric MeasureTheory
namespace FIFN.Euclidean

private theorem straight_boundary_cycle {d k} {R : Functional d (k+1)} (hR : normal R)
    {f : E d → E d} (hf : ContDiff ℝ (⊤:ℕ∞) f) (b : ContDiffBump (0:E d))
    (hs : support (bdry R) ⊆ ball 0 b.rIn) :
    bdry (straightHomotopy hf b (bdry R) (mass_finite (normal_bdry hR))) =
       pushWithCut _ hf b b.contDiff b.hasCompactSupport (bdry R)-bdry R := by
  cases k with
  | zero => exact bdry_straightHomotopy_zeroDegree hf b (normal_bdry hR) hs
  | succ k =>
    rw [bdry_straightHomotopy hf b (normal_bdry hR) hs]
    have hz : straightHomotopy hf b (bdry (bdry R)) (mass_finite (normal_bdry (normal_bdry hR))) = 0 := by
      ext ω
      change (∫ t in (0:ℝ)..1, bdry (bdry R) (timeTest _ t _)) = 0
      simp [bdry_bdry]
    rw [hz,sub_zero]

theorem integral_boundary_projection {d m k} (S : CoordinateSection d m) (hk : k<m) :
    ∃ C : ℝ≥0, 0<C ∧ ∀ {ι : Type} [Fintype ι] (B : ι → MeshBox m),
    Pairwise (fun i j => Disjoint (interior (B i).carrier) (interior (B j).carrier)) →
    ∀ (r : ℝ≥0), (∀ i, 4*m*(B i).radius ≤ r) →
    ∀ (T : Functional d (k+1)), normal T → integral (bdry T) →
    ∀ Z : Set (E d), IsClosed Z → (∀ x ∈ support (bdry T), ∀ v, IsPatchEndpoint B (S.proj x) v → S.replace x v ∈ Z) →
    ∃ (U : Functional d k) (H : Functional d (k+1)), integral U ∧ integral H ∧ bdry H = U-bdry T ∧
      mass U ≤ C*mass (bdry T) ∧ mass H ≤ (r:ℝ≥0∞)*(C*mass (bdry T)) ∧ support U ⊆ Z ∧
      ∀ V : Set (E d), IsClosed V → (∀ x ∈ support (bdry T), ∀ v, IsPatchEndpoint B (S.proj x) v →
        ∀ t ∈ Icc (0:ℝ) 1, x+t • (S.replace x v-x) ∈ V) → support H ⊆ V := by
  obtain ⟨K,hK,he⟩ := unitBox_deformation_estimates m
  let L : ℝ≥0 := ⟨K,hK⟩
  obtain ⟨J,hJ⟩ := exists_patch_center_with_cost S hk hk
  let C : ℝ≥0 := 3^k*(1+(1+L)^k*(1+J))
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro ι _ B hd r hr T hT hi Z hZ htarget
  obtain ⟨w⟩ := exists_massRepresentation (bdry T) (normal_bdry hT)
  let μ := w.μ.map S.proj
  obtain ⟨s,hs⟩ := (support_compact (normal_bdry hT)).isBounded.subset_ball (0:E d)
  let b : ContDiffBump (0:E d) := ⟨|s|+1,|s|+2,by positivity,by linarith⟩
  have hs' : support (bdry T) ⊆ ball 0 b.rIn := hs.trans (ball_subset_ball (by change s ≤ |s|+1; linarith [le_abs_self s]))
  obtain ⟨p₀,hp₀⟩ := exists_chartFamily (rectifiable_of_integral hi)
  obtain ⟨p,hp,h1⟩ := p₀.restrictWeights_cutoff_one b b.contDiff (fun _ => ⟨b.nonneg,b.le_one⟩)
    (fun x hx => b.eventuallyEq_one_of_mem_ball (hs' (hp₀ ▸ hx)))
  have ep := hp.trans hp₀
  choose a ha hchart havoid hcost using fun i => hJ (B i) p L ((B i).localMeasure μ) ((B i).localMeasure μ)
  have ha' i j : |a i j| ≤ 1/2 := (PiLp.norm_apply_le (p := 2) (a i) j).trans (ha i)
  have hK' i n x (hx : x ≠ a i) : ‖fderiv ℝ (unitBoxStage (a i) n) x‖ ≤ 1+(L:ℝ)/‖x-a i‖ :=
    (he _ (ha' i) _ (boxScale_pos n) x).2 hx
  let F n := S.liftMap (radialPatch B a n)
  let hf n := S.liftMap_smooth (radialPatch_smooth B a n)
  let W (x : E d) := (3:ℝ≥0∞)^k * patchWeightWith B a (1+L) k (S.proj x)
  have Wmeas : Measurable W := ((patchWeightWith_measurable B a (1+L) k).comp S.proj.continuous.measurable).const_mul _
  have hW n x : (max 1 ‖fderiv ℝ (F n) x‖ₑ)^k ≤ W x :=
    (S.liftMap_derivative_pow (radialPatch_smooth B a n) x k).trans (mul_le_mul_right (radialPatch_derivative_pow B a hd ha' L hK' n k _) _)
  have hW' n x : ‖fderiv ℝ (F n) x‖ₑ^k ≤ W x := (pow_le_pow_left' (le_max_right ..) k).trans (hW n x)
  have hM : (∫⁻ x, W x ∂w.μ) ≤ C*mass (bdry T) := by
    have h := patchWeightWith_integral_le B a (1+L) hd μ k (fun i => by simpa only [MeshBox.localMeasure_univ] using (hcost i k le_rfl).2)
    have htotal : μ univ = mass (bdry T) := by simp [μ,Measure.map_apply S.proj.continuous.measurable MeasurableSet.univ,w.total]
    rw [htotal] at h
    unfold μ at h
    rw [lintegral_map (patchWeightWith_measurable ..) S.proj.continuous.measurable] at h
    have hm : Measurable (fun x => patchWeightWith B a (1+L) k (S.proj x)) := (patchWeightWith_measurable ..).comp S.proj.continuous.measurable
    unfold W
    rw [lintegral_const_mul _ hm]
    apply (mul_le_mul_right h _).trans_eq
    simp [C,mul_assoc]
  have hfin : (C:ℝ≥0∞)*mass (bdry T) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top (mass_finite (normal_bdry hT))
  have hw := ne_top_of_le_ne_top hfin hM
  have hmove n x : ‖F n x-x‖ ≤ r := by
    rw [←dist_eq_norm]; exact (S.replace_dist x _).trans (by rw [dist_eq_norm]; exact radialPatch_displacement B a hd ha' r hr n _)
  obtain ⟨U,H,rU,rH,ut,ht⟩ := patch_boundary_sweep S B a p (ep ▸ mass_finite (normal_bdry hT)) b h1 hd ha' r hr L hK' hchart
  simp only [ep] at ut ht
  have cycle : bdry H = U-bdry T := by
    ext ω
    apply tendsto_nhds_unique (ht (exterior ω))
    apply ((ut ω).sub tendsto_const_nhds).congr
    intro n; exact (DFunLike.congr_fun (straight_boundary_cycle hT (hf n) b hs') ω).symm
  have rs : integerRectifiable (bdry H) := by rw [cycle,sub_eq_add_neg]; exact integerRectifiable_add rU (integerRectifiable_neg (rectifiable_of_integral hi))
  have sH : support H ⊆ cthickening (r:ℝ) (support (bdry T)) := deformation_support_limit_in_closed ht isClosed_cthickening
    (fun n => support_straightHomotopy_in_thickening (hf n) _ (normal_bdry hT) (fun x _ => hmove n x))
  have iH : integral H := ⟨⟨((support_compact (normal_bdry hT)).cthickening (r := (r:ℝ))).of_isClosed_subset (isClosed_support _) sH,
    mass_finite_of_rectifiable rH,mass_finite_of_rectifiable rs⟩,rH,rs⟩
  have iU : integral U := by
    have eq : U = bdry H+bdry T := by rw [cycle]; abel
    rw [eq]; exact integral_add (integral_bdry iH) hi
  have he := ae_patch_endpoint_of_avoid B a μ hd ha' (fun i => (ae_restrict_iff' isOpen_interior.measurableSet).mp
    (ae_of_ae_map (B i).coord_measurable.aemeasurable (havoid i)))
  have hpt : ∀ᵐ x ∂w.μ, ∃ v, IsPatchEndpoint B (S.proj x) v ∧ Tendsto (fun n => F n x) atTop (𝓝 (S.replace x v)) := by
    filter_upwards [ae_of_ae_map S.proj.continuous.measurable.aemeasurable he] with x hx
    obtain ⟨v,hv,hl⟩ := hx
    exact ⟨v,hv,tendsto_const_nhds.add (S.incl.continuous.continuousAt.tendsto.comp (hl.sub tendsto_const_nhds))⟩
  have hm n := (mass_smoothPushSeq w hf b hW' n).trans hM
  have ht' n : mass (smoothPushSeq hf b n (bdry T)) ≤ (C*(mass (bdry T)).toNNReal : ℝ≥0) := by
    simpa only [ENNReal.coe_mul,ENNReal.coe_toNNReal (mass_finite (normal_bdry hT))] using hm n
  have eu : U = weakCurrentLimit _ ht' := by
    ext ω; exact tendsto_nhds_unique ((ut ω).mono_left currentLimitFilter_le) (tendsto_weakCurrentLimit _ ht' ω)
  refine ⟨U,H,iU,iH,cycle,?_,?_,?_,?_⟩
  · rw [eu]; simpa only [ENNReal.coe_mul,ENNReal.coe_toNNReal (mass_finite (normal_bdry hT))] using mass_weakCurrentLimit _ ht'
  · refine iSup_le fun ω => iSup_le fun hω => ?_
    apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht ω).abs)
    apply Eventually.of_forall; intro n
    apply (eval_le_mass _ ω hω).trans ((mass_straightHomotopy_le _ b _ _ w.μ (massRepresentation_dominates w)).trans _)
    apply le_trans _ (mul_le_mul_right hM _)
    rw [←lintegral_const_mul _ Wmeas]
    exact lintegral_mono fun x => mul_le_mul' (ENNReal.coe_le_coe.mpr (show ‖F n x-x‖₊ ≤ r from hmove n x)) (hW n x)
  · rw [eu]
    apply weak_smoothPush_support w hf b hZ _ Wmeas hw hW' ht'
    filter_upwards [hpt,w.ae_mem_support] with x hx hs
    obtain ⟨v,hv,hl⟩ := hx
    exact ⟨_,htarget _ hs _ hv,hl⟩
  · intro V hV hpath
    rw [←support_neg H]
    apply weak_straight_support w _ hf b r hmove W Wmeas hw hW hV _ currentLimitFilter_le
      (fun ω => by simpa only [LinearMap.neg_apply] using ((ht ω).mono_left currentLimitFilter_le).neg)
    filter_upwards [hpt,w.ae_mem_support] with x hx hs
    obtain ⟨v,hv,hl⟩ := hx
    exact ⟨_,hl,hpath _ hs _ hv⟩

end FIFN.Euclidean
