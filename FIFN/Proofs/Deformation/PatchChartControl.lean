module
public import FIFN.Proofs.Deformation.CoordinateDeformation
public import FIFN.Proofs.Deformation.RadialChartMoment
public import FIFN.Proofs.Deformation.PatchProjection

/-! # Centres compatible with all integral boundary charts -/
@[expose] public section
noncomputable section
open scoped BigOperators NNReal ENNReal Topology Classical
open Set Filter Metric MeasureTheory
namespace FIFN.Euclidean

structure BoxChartControl {d m k} (S : CoordinateSection d m) (B : MeshBox m) (p : ChartFamily d k) (K : ℝ≥0) (a : E m) : Prop where
  regular : ∀ j, ∀ᵐ x ∂volume, B.coord (S.proj (p.chart j x)) ≠ a ∧
    ∃ n, B.coord (S.proj (p.chart j x)) ∈ stableDeformationSet (unitBoxStage a) n
  integrable : ∀ j, Integrable (fun x => radialMoment k K (B.coord (S.proj (p.chart j x))-a)*paramArea (p.chart j) (p.weight j) x)
  summable : Summable (fun j => ∫ x, radialMoment k K (B.coord (S.proj (p.chart j x))-a)*paramArea (p.chart j) (p.weight j) x)

theorem ae_boxChartControl {d m k} (S : CoordinateSection d m) (hk : k < m) (B : MeshBox m) (p : ChartFamily d k) (K : ℝ≥0) :
    ∀ᵐ a ∂volume.restrict (ball (0:E m) (1/2)), BoxChartControl S B p K a := by
  let g j x := B.coord (S.proj (p.chart j x))
  have hg j : Continuous (g j) := B.frame.continuous.comp (S.proj.continuous.comp (p.lipschitz j).choose_spec.continuous)
  let μ j := Measure.map (g j) volume
  have hst := ae_unitBoxStage_stable (by omega : 0 < m) μ
  let : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have hn j : ∀ᵐ a ∂volume, ∀ᵐ x ∂volume, g j x ≠ a := by
    apply (Measure.ae_ae_comm (μ := volume) (ν := volume) ?_).mpr
    · apply Eventually.of_forall; intro x
      apply ae_iff.mpr
      simpa only [not_not,show {a : E m | g j x = a} = {g j x} by ext a; exact eq_comm] using
        (measure_singleton (μ := (volume : Measure (E m))) (g j x))
    · exact (isClosed_eq ((hg j).comp continuous_snd) continuous_fst).measurableSet.compl
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball,ae_restrict_of_ae hst,
    ae_restrict_of_ae (ae_all_iff.mpr hn),p.ae_radial_chart_moment_map hk K g (fun j => (hg j).measurable)] with a ha hst hn hI
  have ha' i : |a i| ≤ 1/2 := (PiLp.norm_apply_le (p := 2) a i).trans (mem_ball_zero_iff.mp ha).le
  refine ⟨fun j => ?_,hI.1,hI.2⟩
  have hMeas : MeasurableSet {y | ∃ n, y ∈ stableDeformationSet (unitBoxStage a) n} := by
    rw [Set.ofPred_exists]; exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => isOpen_interior.measurableSet
  exact (hn j).and ((ae_map_iff (hg j).measurable.aemeasurable hMeas).mp (hst ha' j))

theorem exists_patch_center_with_cost {d m k q} (S : CoordinateSection d m) (hk : k < m) (hq : q < m) :
    ∃ C : ℝ≥0, ∀ (B : MeshBox m) (p : ChartFamily d k) (K : ℝ≥0)
      (μ ν : Measure (E m)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∃ a : E m, ‖a‖ ≤ 1/2 ∧ BoxChartControl S B p K a ∧ (∀ᵐ x ∂ν, x ≠ a) ∧ ∀ j ≤ q,
        faceEnergy j μ a ≤ C*μ univ ∧ faceEnergy j ν a ≤ C*ν univ := by
  obtain ⟨C,hC⟩ := exists_common_projection_center_ae hq hq 1 (by norm_num : (0:ℝ)<1/2)
  refine ⟨1+C,?_⟩
  intro B p K μ ν _ _
  let : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have hne : ∀ᵐ a ∂volume, ∀ᵐ x ∂ν, x ≠ a := by
    apply (Measure.ae_ae_comm (μ := volume) (ν := ν) ?_).mpr
    · apply Eventually.of_forall; intro x; apply ae_iff.mpr
      simpa only [not_not,show {a : E m | x = a} = {x} by ext a; exact eq_comm] using
        (measure_singleton (μ := (volume : Measure (E m))) x)
    · exact (isClosed_eq continuous_snd continuous_fst).measurableSet.compl
  obtain ⟨a,ha,⟨hgood,havoid⟩,hμ,hν⟩ := hC μ ν _ ((ae_boxChartControl S hk B p K).and (ae_restrict_of_ae hne))
  refine ⟨a,(mem_ball_zero_iff.mp ha).le,hgood,havoid,fun j hj => ?_⟩
  push_cast
  simp only [add_mul,one_mul]
  exact ⟨(faceEnergy_le hj μ a).trans (add_le_add_right hμ _),(faceEnergy_le hj ν a).trans (add_le_add_right hν _)⟩

theorem exists_patch_center {d m k} (S : CoordinateSection d m) (hk : k+1 < m) :
    ∃ C : ℝ≥0, ∀ (B : MeshBox m) (p : ChartFamily d k) (K : ℝ≥0)
      (μ ν : Measure (E m)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∃ a : E m, ‖a‖ ≤ 1/2 ∧ BoxChartControl S B p K a ∧ ∀ j ≤ k+1,
        faceEnergy j μ a ≤ C*μ univ ∧ faceEnergy j ν a ≤ C*ν univ := by
  obtain ⟨C,hC⟩ := exists_patch_center_with_cost S (by omega : k<m) hk
  refine ⟨C,fun B p K μ ν _ _ => ?_⟩
  obtain ⟨a,ha,hr,_,he⟩ := hC B p K μ ν
  exact ⟨a,ha,hr,he⟩

variable {d m k : ℕ} (S : CoordinateSection d m) {ι : Type*} [Fintype ι] (B : ι → MeshBox m) (a : ι → E m)

theorem patch_boundary_sweep (p : ChartFamily d k) (hm : mass p.current ≠ ⊤)
    (b : ContDiffBump (0:E d)) (hb : ∀ i x, p.weight i x ≠ 0 → b (p.chart i x) = 1)
    (hd : Pairwise (fun i j => Disjoint (interior (B i).carrier) (interior (B j).carrier)))
    (ha : ∀ i j, |a i j| ≤ 1/2) (r : ℝ≥0) (hr : ∀ i, 4*m*(B i).radius ≤ r)
    (K : ℝ≥0) (hK : ∀ i n x, x ≠ a i → ‖fderiv ℝ (unitBoxStage (a i) n) x‖ ≤ 1+K/‖x-a i‖)
    (hc : ∀ i, BoxChartControl S (B i) p K (a i)) :
    ∃ (U : Functional d k) (H : Functional d (k+1)), integerRectifiable U ∧ integerRectifiable H ∧
      (∀ ω, Tendsto (fun n => pushWithCut _ (S.liftMap_smooth (radialPatch_smooth B a n)) b b.contDiff b.hasCompactSupport p.current ω) atTop (𝓝 (U ω))) ∧
      (∀ ω, Tendsto (fun n => straightHomotopy (S.liftMap_smooth (radialPatch_smooth B a n)) b p.current hm ω) atTop (𝓝 (H ω))) := by
  let w j := paramArea (p.chart j) (p.weight j)
  have hw j x : 0 ≤ w j x := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  let t i j x := radialMoment k K ((B i).coord (S.proj (p.chart j x))-a i)*w j x
  have ht i j x : 0 ≤ t i j x := by dsimp [t,radialMoment]; positivity [hw j x]
  let D j x := w j x + ∑ i, t i j x
  have hD j : Integrable (D j) := (p.area_integrable j).add (integrable_finsetSum _ (fun i _ => (hc i).integrable j))
  have hS : Summable fun j => ∫ x, D j x := by
    have he j : (∫ x, D j x) = (∫ x, w j x) + ∑ i, ∫ x, t i j x := by
      rw [show (fun x => D j x) = (fun x => w j x + ∑ i, t i j x) from rfl,
        MeasureTheory.integral_add (p.area_integrable j) (integrable_finsetSum _ (fun i _ => (hc i).integrable j)),
        integral_finsetSum _ (fun i _ => (hc i).integrable j)]
    simp_rw [he]
    exact p.area_summable.add (summable_sum (fun i _ => (hc i).summable))
  let F := radialPatch B a
  have hmLift n x : ‖S.liftMap (F n) x-x‖ ≤ r := by
    rw [←dist_eq_norm]
    exact (S.replace_dist x _).trans (by rw [dist_eq_norm]; exact radialPatch_displacement B a hd ha r hr n _)
  refine p.exists_rectifiable_of_stable_stages hm b hb _ (fun n => S.liftMap_smooth (radialPatch_smooth B a n)) (fun n => ?_) ?_
    r hmLift (fun j x => 3^k*D j x) (fun j => (hD j).const_mul _) ?_ ?_
  · obtain ⟨L,hL⟩ := radialPatch_lipschitz B a hd ha n
    exact S.liftMap_lipschitz hL
  · intro j
    filter_upwards [Filter.eventually_all.mpr (fun i => (hc i).regular j)] with x hx _
    let y := S.proj (p.chart j x)
    by_cases h : ∃ i, y ∈ interior (B i).carrier
    · obtain ⟨i,hi⟩ := h
      obtain ⟨N,hN⟩ := (hx i).2
      refine ⟨N,S.liftMap_stable (mem_iInter.mpr fun n => mem_iInter.mpr fun h => mem_interior_iff_mem_nhds.mpr ?_)⟩
      apply (radialPatch_inside B a hd ha hi n).trans
      apply Filter.EventuallyEq.trans _ (radialPatch_inside B a hd ha hi N).symm
      filter_upwards [(B i).frame.continuous.continuousAt.eventually (stableDeformationSet_at hN h)] with z hz
      exact congrArg (B i).point hz
    · exact ⟨0,S.liftMap_stable (mem_iInter.mpr fun n => mem_iInter.mpr fun _ => mem_interior_iff_mem_nhds.mpr
        ((radialPatch_outside B a ha (not_exists.mp h) n).trans (radialPatch_outside B a ha (not_exists.mp h) 0).symm))⟩
  · simpa only [integral_const_mul] using hS.mul_left (3^k)
  · intro n j
    filter_upwards [Filter.eventually_all.mpr (fun i => (hc i).regular j)] with x hx
    have hdist := S.liftMap_fderiv_le (radialPatch_smooth B a n) (p.chart j x)
    have hmax : max 1 ‖fderiv ℝ (S.liftMap (F n)) (p.chart j x)‖ ≤ 3*max 1 ‖fderiv ℝ (F n) (S.proj (p.chart j x))‖ :=
      max_le (by linarith [le_max_left (1:ℝ) ‖fderiv ℝ (F n) (S.proj (p.chart j x))‖]) hdist
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) hmax k) (hw j x)).trans
    rw [mul_pow,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp only [F]
    by_cases h : ∃ i, S.proj (p.chart j x) ∈ interior (B i).carrier
    · obtain ⟨i,hi⟩ := h
      rw [(radialPatch_inside B a hd ha hi n).fderiv_eq,(B i).boxStage_fderiv]
      apply le_trans (b := t i j x)
      · apply mul_le_mul_of_nonneg_right _ (hw j x)
        apply pow_le_pow_left₀ (le_max_of_le_left zero_le_one)
        exact max_le (le_add_of_nonneg_right (div_nonneg K.coe_nonneg (norm_nonneg _))) (hK i n _ (hx i).1)
      · exact (Finset.single_le_sum (fun l _ => ht l j x) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (hw j x))
    · rw [(radialPatch_outside B a ha (not_exists.mp h) n).fderiv_eq,fderiv_id,max_eq_left ContinuousLinearMap.norm_id_le,one_pow,one_mul]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ht i j x)

end FIFN.Euclidean
