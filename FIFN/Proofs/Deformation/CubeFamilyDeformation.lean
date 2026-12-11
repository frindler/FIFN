module
public import FIFN.Proofs.Deformation.PatchChartControl
public import FIFN.Proofs.Deformation.SectionPatchTargets
public import FIFN.Proofs.Deformation.HomotopySupportLimit

/-! # Deformation across a finite family of full-dimensional cubes

The centres are chosen independently in each cube using the restrictions of
the two mass measures and the charts of the integral boundary. A single
homotopy then removes all the interiors with a constant independent of the
number, positions and radii of the cubes.
-/
@[expose] public section
noncomputable section
open scoped BigOperators NNReal ENNReal Topology Classical
open Set Filter Metric MeasureTheory
namespace FIFN.Euclidean

theorem exists_section_cube_deformation {d m k : ℕ} (S : CoordinateSection d m) (hk : k+1 < m) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {ι : Type} [Fintype ι] (B : ι → MeshBox m),
    Pairwise (fun i j => Disjoint (B i).carrier (interior (B j).carrier)) →
    ∀ (r : ℝ≥0), (∀ i, 4*m*(B i).radius ≤ r) →
    ∀ (T : Functional d (k+1)), normal T → integral (bdry T) →
    ∀ Z : Set (E d), IsClosed Z → (∀ x ∈ support T, ∀ v, IsPatchEndpoint B (S.proj x) v → S.replace x v ∈ Z) →
    ∃ (P Q : Functional d (k+1)) (X : Functional d (k+2)),
      T = P+Q+bdry X ∧ normal P ∧ integral (bdry P) ∧ integral Q ∧ normal X ∧
      mass P ≤ C*mass T ∧ mass (bdry P) ≤ C*mass (bdry T) ∧
      mass Q ≤ (r:ℝ≥0∞)*(C*mass (bdry T)) ∧ mass X ≤ (r:ℝ≥0∞)*(C*mass T) ∧
      support P ⊆ Z ∩ cthickening (r:ℝ) (support T) ∧
      support Q ⊆ cthickening (r:ℝ) (support (bdry T)) ∧ support X ⊆ cthickening (r:ℝ) (support T) ∧
      ∀ V : Set (E d), IsClosed V →
        (∀ x ∈ support T, ∀ v, IsPatchEndpoint B (S.proj x) v → ∀ t ∈ Icc (0:ℝ) 1,
          x+t • (S.replace x v-x) ∈ V) → support Q ⊆ V ∧ support X ⊆ V := by
  obtain ⟨K,hK,he⟩ := unitBox_deformation_estimates m
  let L : ℝ≥0 := ⟨K,hK⟩
  obtain ⟨J,hJ⟩ := exists_patch_center S hk
  let A (p : ℕ) : ℝ≥0 := 3^p * (1+(1+L)^p*(1+J))
  let C := max (A (k+1)) (A k)
  have hc : 0 < A k := by dsimp [A]; positivity
  refine ⟨C,hc.trans_le (le_max_right ..),?_⟩
  intro ι _ B hd r hr T hT hi Z hZ htarget
  have hd' : Pairwise (fun i j => Disjoint (interior (B i).carrier) (interior (B j).carrier)) :=
    fun _ _ h => (hd h).mono_left interior_subset
  obtain ⟨m⟩ := exists_massRepresentation T hT
  obtain ⟨v⟩ := exists_massRepresentation (bdry T) (normal_bdry hT)
  obtain ⟨s,hs⟩ := (support_compact hT).isBounded.subset_ball (0:E d)
  let b : ContDiffBump (0:E d) := ⟨|s|+1,|s|+2,by positivity,by linarith⟩
  have hs' : support T ⊆ ball 0 b.rIn := hs.trans (ball_subset_ball (by change s ≤ |s|+1; linarith [le_abs_self s]))
  obtain ⟨p₀,hp₀⟩ := exists_chartFamily (rectifiable_of_integral hi)
  obtain ⟨p,hp,h1⟩ := p₀.restrictWeights_cutoff_one b b.contDiff (fun _ => ⟨b.nonneg,b.le_one⟩)
    (fun x hx => b.eventuallyEq_one_of_mem_ball (hs' (support_bdry_subset T (hp₀ ▸ hx))))
  have ep := hp.trans hp₀
  let μ (w : Measure (E d)) := w.map S.proj
  choose a ha hchart hcost using fun i => hJ (B i) p L ((B i).localMeasure (μ m.μ)) ((B i).localMeasure (μ v.μ))
  have ha' i j : |a i j| ≤ 1/2 := (PiLp.norm_apply_le (p := 2) (a i) j).trans (ha i)
  have hK' i n x (hx : x ≠ a i) : ‖fderiv ℝ (unitBoxStage (a i) n) x‖ ≤ 1+(L:ℝ)/‖x-a i‖ :=
    (he _ (ha' i) _ (boxScale_pos n) x).2 hx
  let F n := S.liftMap (radialPatch B a n)
  let hf n := S.liftMap_smooth (radialPatch_smooth B a n)
  let W j (x : E d) := (3:ℝ≥0∞)^j * patchWeightWith B a (1+L) j (S.proj x)
  have Wmeas j : Measurable (W j) := ((patchWeightWith_measurable B a (1+L) j).comp S.proj.continuous.measurable).const_mul _
  have hW n j x : (max 1 ‖fderiv ℝ (F n) x‖ₑ)^j ≤ W j x :=
    (S.liftMap_derivative_pow (radialPatch_smooth B a n) x j).trans (mul_le_mul_right (radialPatch_derivative_pow B a hd' ha' L hK' n j _) _)
  have hW' n j x : ‖fderiv ℝ (F n) x‖ₑ^j ≤ W j x := (pow_le_pow_left' (le_max_right ..) j).trans (hW n j x)
  have hmass {j : ℕ} {S_ : Functional d j} (w : MassRepresentation S_) (hc : A j ≤ C)
      (cost : ∀ i, faceEnergy j ((B i).localMeasure (μ w.μ)) (a i) ≤ J*((B i).localMeasure (μ w.μ)) univ) :
      (∫⁻ x, W j x ∂w.μ) ≤ (C:ℝ≥0∞)*mass S_ := by
    have h := patchWeightWith_integral_le B a (1+L) hd' (μ w.μ) j (fun i => by simpa only [MeshBox.localMeasure_univ] using cost i)
    have htotal : μ w.μ univ = mass S_ := by simp [μ,Measure.map_apply S.proj.continuous.measurable MeasurableSet.univ,w.total]
    rw [htotal] at h
    unfold μ at h
    rw [lintegral_map (patchWeightWith_measurable ..) S.proj.continuous.measurable] at h
    unfold W
    have hm : Measurable (fun x => patchWeightWith B a (1+L) j (S.proj x)) := (patchWeightWith_measurable ..).comp S.proj.continuous.measurable
    rw [lintegral_const_mul _ hm]
    apply (mul_le_mul_right h _).trans
    rw [←mul_assoc]
    apply mul_le_mul_left
    simpa [A] using ENNReal.coe_le_coe.mpr hc
  have hM := hmass m (le_max_left _ (A k)) (fun i => (hcost i (k+1) le_rfl).1)
  have hB := hmass v (le_max_right (A (k+1)) _) (fun i => (hcost i k (by omega)).2)
  have hmove (n : ℕ) (x : E d) : ‖F n x-x‖ ≤ r := by
    rw [←dist_eq_norm]
    exact (S.replace_dist x _).trans (by rw [dist_eq_norm]; exact radialPatch_displacement B a hd' ha' r hr n _)
  have sweep {j} {S : Functional d j} (w : MassRepresentation S) (hm : mass S ≠ ⊤) (n : ℕ) :
      mass (straightHomotopy (hf n) b S hm) ≤ (r:ℝ≥0∞) * ∫⁻ x, W j x ∂w.μ := by
    apply (mass_straightHomotopy_le _ b S hm w.μ (massRepresentation_dominates w)).trans
    rw [←lintegral_const_mul _ (Wmeas _)]
    apply lintegral_mono fun x => mul_le_mul' (ENNReal.coe_le_coe.mpr (show ‖F n x-x‖₊ ≤ r from hmove n x)) (hW ..)
  have hfin : (C:ℝ≥0∞)*mass T ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top (mass_finite hT)
  have hfinB : (C:ℝ≥0∞)*mass (bdry T) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top (mass_finite (normal_bdry hT))
  have hstage n : mass (smoothPushSeq hf b n T) ≤ ((C*(mass T).toNNReal:ℝ≥0):ℝ≥0∞) := by
    rw [ENNReal.coe_mul,ENNReal.coe_toNNReal (mass_finite hT)]
    exact (mass_smoothPushSeq m hf b (hW' · _ ·) n).trans hM
  let P := weakCurrentLimit _ hstage
  have Pconv := tendsto_weakCurrentLimit _ hstage
  have mP : mass P ≤ C*mass T := by simpa only [ENNReal.coe_mul,ENNReal.coe_toNNReal (mass_finite hT)] using mass_weakCurrentLimit _ hstage
  have image {j : ℕ} {U : Functional d j} (w : MassRepresentation U)
      (cost : ∀ i, faceEnergy (k+1) ((B i).localMeasure (μ w.μ)) (a i) ≤ J*((B i).localMeasure (μ w.μ)) univ) :
      ∀ᵐ x ∂w.μ, ∃ v, IsPatchEndpoint B (S.proj x) v ∧ Tendsto (fun n => F n x) atTop (𝓝 (S.replace x v)) := by
    have he := ae_patch_endpoint B a (μ w.μ) hd' ha' (Nat.succ_pos k) (fun i => ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) (cost i))
    filter_upwards [ae_of_ae_map S.proj.continuous.measurable.aemeasurable he] with x hx
    obtain ⟨y,hy,ht⟩ := hx
    exact ⟨y,hy,tendsto_const_nhds.add (S.incl.continuous.continuousAt.tendsto.comp (ht.sub tendsto_const_nhds))⟩
  have sP : support P ⊆ Z ∩ cthickening (r:ℝ) (support T) := by
    apply weak_smoothPush_support m hf b (hZ.inter isClosed_cthickening) _ (Wmeas _) (ne_top_of_le_ne_top hfin hM) (hW' · _ ·) hstage
    filter_upwards [m.ae_mem_support,image m (fun i => (hcost i _ le_rfl).1)] with x hx hx'
    obtain ⟨y,hy,hl⟩ := hx'
    exact ⟨_,⟨htarget x hx y hy,mem_cthickening_of_dist_le _ x _ _ hx (le_of_tendsto
      (hl.dist tendsto_const_nhds) (Eventually.of_forall fun n => by rw [dist_eq_norm]; exact hmove n x))⟩,hl⟩
  obtain ⟨U,H,rU,rH,ut,ht⟩ := patch_boundary_sweep S B a p (ep ▸ mass_finite (normal_bdry hT)) b h1
    hd' ha' r hr L hK' hchart
  simp only [ep] at ut ht
  have eU : bdry P = U := by
    ext ω
    apply tendsto_nhds_unique (Pconv (exterior ω))
    apply ((ut ω).mono_left currentLimitFilter_le).congr'
    exact Eventually.of_forall fun n => (DFunLike.congr_fun (bdry_pushWithCut _ (hf n) b b.contDiff b.hasCompactSupport T
      (fun x hx => b.eventuallyEq_one_of_mem_ball (hs' hx))) ω).symm
  have mb : mass (bdry P) ≤ C*mass (bdry T) := by
    rw [eU]
    refine iSup_le fun ω => iSup_le fun hω => ?_
    apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ut ω).abs)
    exact Eventually.of_forall fun n => (eval_le_mass _ ω hω).trans ((mass_smoothPushSeq v hf b (hW' · _ ·) n).trans hB)
  have hP : normal P := ⟨((support_compact hT).cthickening (r := (r:ℝ))).of_isClosed_subset (isClosed_support _)
    (sP.trans inter_subset_right),ne_top_of_le_ne_top hfin mP,ne_top_of_le_ne_top hfinB mb⟩
  have hbI : integerRectifiable (bdry P) := eU ▸ rU
  obtain ⟨Q,X,dec,nQ,nX,mQ,mX,sQ,sX,qt,xt⟩ := exists_straight_deformation_limit currentLimitFilter hT hP b hs'
    F hf Pconv (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) (ENNReal.mul_ne_top ENNReal.coe_ne_top hfinB)
    (fun n => (sweep m (mass_finite hT) n).trans (mul_le_mul_right hM _))
    (fun n => (sweep v (mass_finite (normal_bdry hT)) n).trans (mul_le_mul_right hB _)) (fun n x _ => hmove n x)
  have eQ : Q = -H := by
    ext ω
    apply tendsto_nhds_unique (qt ω)
    simpa only [LinearMap.neg_apply] using ((ht ω).mono_left currentLimitFilter_le).neg
  have ebQ : bdry Q = bdry T-bdry P := by
    have h := congrArg bdry dec
    simp only [bdry_add,bdry_bdry,add_zero] at h
    rw [h]; abel
  have iQ : integral Q := by
    refine ⟨nQ,eQ ▸ integerRectifiable_neg rH,?_⟩
    rw [ebQ,sub_eq_add_neg]; exact integerRectifiable_add (rectifiable_of_integral hi) (integerRectifiable_neg hbI)
  have ibP : integral (bdry P) := by
    cases k with
    | zero => exact ⟨normal_bdry hP,hbI⟩
    | succ k => exact ⟨normal_bdry hP,hbI,by rw [bdry_bdry]; exact (rectifiable_of_integral integral_zero)⟩
  refine ⟨P,Q,X,dec,hP,ibP,iQ,nX,mP,mb,mQ,mX,sP,sQ,sX,?_⟩
  intro V hV hpath
  constructor
  · apply weak_straight_support v _ hf b r hmove _ (Wmeas _) (ne_top_of_le_ne_top hfinB hB) (hW · _ ·) hV _ currentLimitFilter_le qt
    filter_upwards [v.ae_mem_support,image v (fun i => (hcost i _ le_rfl).2)] with x hx he
    obtain ⟨y,hy,hl⟩ := he
    exact ⟨_,hl,hpath x (support_bdry_subset T hx) y hy⟩
  · apply weak_straight_support m _ hf b r hmove _ (Wmeas _) (ne_top_of_le_ne_top hfin hM) (hW · _ ·) hV _ currentLimitFilter_le xt
    filter_upwards [m.ae_mem_support,image m (fun i => (hcost i _ le_rfl).1)] with x hx he
    obtain ⟨y,hy,hl⟩ := he
    exact ⟨_,hl,hpath x hx y hy⟩

theorem exists_cube_family_deformation {d k : ℕ} (hk : k+1 < d) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {ι : Type} [Fintype ι] (B : ι → MeshBox d),
    Pairwise (fun i j => Disjoint (B i).carrier (interior (B j).carrier)) →
    ∀ (r : ℝ≥0), (∀ i, 4*d*(B i).radius ≤ r) →
    ∀ (T : Functional d (k+1)), normal T → integral (bdry T) →
    ∃ (P Q : Functional d (k+1)) (X : Functional d (k+2)),
      T = P+Q+bdry X ∧ normal P ∧ integral (bdry P) ∧ integral Q ∧ normal X ∧
      mass P ≤ C*mass T ∧ mass (bdry P) ≤ C*mass (bdry T) ∧
      mass Q ≤ (r:ℝ≥0∞)*(C*mass (bdry T)) ∧ mass X ≤ (r:ℝ≥0∞)*(C*mass T) ∧
      support P ⊆ patchTarget B (support T) r ∧
      support Q ⊆ cthickening (r:ℝ) (support (bdry T)) ∧ support X ⊆ cthickening (r:ℝ) (support T) := by
  obtain ⟨C,hC,h⟩ := exists_section_cube_deformation (CoordinateSection.identity d) hk
  refine ⟨C,hC,?_⟩
  intro ι _ B hd r hr T hT hi
  obtain ⟨P,Q,X,e,nP,iB,iQ,nX,mP,mB,mQ,mX,sP,sQ,sX,_⟩ := h B hd r hr T hT hi (patchTarget B (support T) r)
    (patchTarget_closed ..) (fun x hx v hv => by
      have ht := IsPatchEndpoint.mem_target B hv hd (fun i => (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) (Nat.cast_nonneg d)) (B i).positive.le).trans (hr i)) hx
      simpa [CoordinateSection.identity,CoordinateSection.replace] using ht)
  exact ⟨P,Q,X,e,nP,iB,iQ,nX,mP,mB,mQ,mX,sP.trans inter_subset_left,sQ,sX⟩

end FIFN.Euclidean
