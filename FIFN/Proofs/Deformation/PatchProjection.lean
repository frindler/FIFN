module

public import FIFN.Proofs.Deformation.PatchEstimates
public import FIFN.Proofs.Deformation.WeakPush

/-! # Simultaneous deformation away from the interiors of a finite family of cubes -/
@[expose] public section
noncomputable section
open scoped Classical NNReal ENNReal Topology BigOperators
open Set Filter Metric MeasureTheory
namespace FIFN.Euclidean

theorem MeshBox.dist_le_diameter {d} (B : MeshBox d) {x y : E d} (hx : x ∈ B.carrier) (hy : y ∈ B.carrier) :
    dist x y ≤ 2*d*B.radius := by
  have H (i : Fin d) : |(B.coord x - B.coord y) i| ≤ 2 := by
    have hx' : |B.coord x i| ≤ 1 := by simpa using hx i
    have hy' : |B.coord y i| ≤ 1 := by simpa using hy i
    change |B.coord x i - B.coord y i| ≤ 2
    exact (abs_sub _ _).trans ((add_le_add hx' hy').trans (by norm_num))
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let z := B.coord x-B.coord y
  have hz : ‖z‖ ≤ d*2 := by
    calc
      _ = ‖∑ i, e.repr z i • e i‖ := congrArg _ (e.sum_repr z).symm
      _ ≤ ∑ i, ‖e.repr z i • e i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin d, (2:ℝ) := Finset.sum_le_sum fun i _ => by simpa [norm_smul,e,Real.norm_eq_abs,z] using H i
      _ = _ := by simp
  calc
    dist x y = dist (B.point (B.coord x)) (B.point (B.coord y)) := by simp
    _ = B.radius * ‖z‖ := by
      unfold MeshBox.point
      rw [dist_add_left,dist_smul₀,Real.norm_of_nonneg B.positive.le,dist_eq_norm]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hz B.positive.le]

variable {d : ℕ} {ι : Type*} [Fintype ι] (B : ι → MeshBox d)

def patchTarget (S : Set (E d)) (r : ℝ) :=
  cthickening r S ∩ (⋃ i, interior (B i).carrier)ᶜ

omit [Fintype ι] in
theorem patchTarget_closed (S : Set (E d)) (r : ℝ) : IsClosed (patchTarget B S r) :=
  isClosed_cthickening.inter (isOpen_iUnion (fun _ => isOpen_interior)).isClosed_compl

private theorem patch_images {p} {T : Functional d p} (m : MassRepresentation T) (a : ι → E d)
    (hd : Pairwise (fun i j => Disjoint (B i).carrier (interior (B j).carrier)))
    (ha : ∀ i, ‖a i‖ ≤ 1/2) {j : ℕ} (hj : 0 < j)
    (he : ∀ i, faceEnergy j ((B i).localMeasure m.μ) (a i) ≠ ⊤)
    {r : ℝ} (hr : ∀ i, 2*d*(B i).radius ≤ r) :
    ∀ᵐ x ∂m.μ, ∃ y ∈ patchTarget B (support T) r, Tendsto (fun n => patchMap B a n x) atTop (𝓝 y) := by
  have hd' : Pairwise (fun i j => Disjoint (interior (B i).carrier) (interior (B j).carrier)) :=
    fun _ _ h => (hd h).mono_left interior_subset
  have havoid (i : ι) : ∀ᵐ x ∂m.μ, x ∈ interior (B i).carrier → (B i).coord x ≠ a i := by
    apply (ae_restrict_iff' isOpen_interior.measurableSet).mp
    exact ae_of_ae_map (B i).coord_measurable.aemeasurable (ae_ne_faceCenter hj (he i))
  filter_upwards [m.ae_mem_support,Filter.eventually_all.mpr havoid] with x hx hax
  by_cases h : ∃ i, x ∈ interior (B i).carrier
  · obtain ⟨i,hi⟩ := h
    let v := singularFaceMap (a i) ((B i).coord x)
    let y := (B i).point v
    have hwall : y ∈ frontier (B i).carrier := (B i).point_mem_frontier (singularFaceMap_mem_frontier (ha i) (hax i hi))
    have hcell := (B i).closed_carrier.frontier_subset hwall
    refine ⟨y,⟨mem_cthickening_of_dist_le _ x _ _ hx (((B i).dist_le_diameter hcell (interior_subset hi)).trans (hr i)),?_⟩,?_⟩
    · intro hy
      obtain ⟨l,hl⟩ := mem_iUnion.mp hy
      by_cases hil : i=l
      · subst l; exact hwall.2 hl
      · exact (hd hil).le_bot ⟨hcell,hl⟩
    · have H := (B i).frame.symm.continuous.continuousAt.tendsto.comp (relativeFaceMap_tendsto (ha i) ((B i).coord x))
      exact H.congr' (Eventually.of_forall fun n => (patchMap_inside B a hd' ha hi n).eq_of_nhds.symm)
  · have hn := not_exists.mp h
    exact ⟨x,⟨self_subset_cthickening _ hx,fun h' => h (mem_iUnion.mp h')⟩,
      tendsto_const_nhds.congr' (Eventually.of_forall fun n => (patchMap_outside B a ha hn n).eq_of_nhds.symm)⟩

private theorem patch_push_fixes {p} {S : Functional d p} (a : ι → E d) (ha : ∀ i, ‖a i‖ ≤ 1/2)
    (b : ContDiffBump (0:E d)) (hb : support S ⊆ ball 0 b.rIn)
    (hs : ∀ i, Disjoint (support S) (interior (B i).carrier)) (n : ℕ) :
    smoothPushSeq (patchMap_smooth B a ha) b n S = S := by
  ext ω
  apply eval_eq_of_local S
  intro x hx
  have he := patchMap_outside B a ha (fun i hi => (hs i).le_bot ⟨hx,hi⟩) n
  filter_upwards [he.eventually_nhds,b.eventuallyEq_one_of_mem_ball (hb hx)] with y hy hb'
  change patchMap B a n =ᶠ[𝓝 y] id at hy
  change b y • (ω.val (patchMap B a n y)).compContinuousLinearMap _ = _
  rw [show b y = 1 from hb',one_smul,hy.fderiv_eq,hy.eq_of_nhds,fderiv_id]
  ext v; rfl


/-- A common sequence of smooth images for a current and its boundary. The
derivative majorants are retained for subsequent homotopy estimates. -/
structure CubesProjection {d k} {ι : Type*} [Fintype ι] (B : ι → MeshBox d)
    (T : Functional d (k+1)) (C : ℝ≥0) (r : ℝ) where
  centers : ι → E d
  central : ∀ i, ‖centers i‖ ≤ 1/2
  cut : ContDiffBump (0:E d)
  cut_one : support T ⊆ ball 0 cut.rIn
  current : Functional d (k+1)
  isNormal : normal current
  supported : support current ⊆ patchTarget B (support T) r
  mass_le : mass current ≤ C*mass T
  boundary_mass_le : mass (bdry current) ≤ C*mass (bdry T)
  converges : ∀ ω, Tendsto (fun n => smoothPushSeq (patchMap_smooth B centers central) cut n T ω)
    currentLimitFilter (𝓝 (current ω))
  boundary_converges : ∀ ω, Tendsto (fun n => smoothPushSeq (patchMap_smooth B centers central) cut n (bdry T) ω)
    currentLimitFilter (𝓝 (bdry current ω))
  fixes_boundary : (∀ i, Disjoint (support (bdry T)) (interior (B i).carrier)) → bdry current = bdry T

/-- Simultaneous projection onto the complement of all cube interiors. Its
constant depends only on the dimensions, independently of the family and
its radii. The support moves by at most the largest cube diameter bound. -/
theorem exists_cubes_projection {d k : ℕ} (hk : k+1 < d) : ∃ C : ℝ≥0, ∀ {ι : Type*} [Fintype ι]
    (B : ι → MeshBox d), Pairwise (fun i j => Disjoint (B i).carrier (interior (B j).carrier)) →
    ∀ (r : ℝ), (∀ i, 2*d*(B i).radius ≤ r) →
    ∀ (T : Functional d (k+1)), normal T → Nonempty (CubesProjection B T C r) := by
  obtain ⟨K,hK⟩ := exists_face_energy_center hk
  let A (p : ℕ) : ℝ≥0 := 1+relativeDistortion d^p*(1+K)
  let C := max (A (k+1)) (A k)
  refine ⟨C,?_⟩
  intro ι _ B hd r hr T hT
  obtain ⟨m⟩ := exists_massRepresentation T hT
  obtain ⟨b⟩ := exists_massRepresentation (bdry T) (normal_bdry hT)
  choose a ha he using fun i => hK ((B i).localMeasure m.μ) ((B i).localMeasure b.μ)
  have hd' : Pairwise (fun i j => Disjoint (interior (B i).carrier) (interior (B j).carrier)) :=
    fun _ _ h => (hd h).mono_left interior_subset
  obtain ⟨s,hs⟩ := (Metric.isBounded_iff_subset_ball (0:E d)).mp (support_compact hT).isBounded
  let χ : ContDiffBump (0:E d) := ⟨|s|+1,|s|+2,by positivity,by linarith⟩
  have hs' : support T ⊆ ball 0 χ.rIn := hs.trans (ball_subset_ball (by change s ≤ |s|+1; linarith [le_abs_self s]))
  let f := patchMap_smooth B a ha
  have H {p : ℕ} {S : Functional d p} (m₀ : MassRepresentation S) (hC : A p ≤ C)
      (hE : ∀ i, faceEnergy p ((B i).localMeasure m₀.μ) (a i) ≤ K * ((B i).localMeasure m₀.μ) univ) :
      ∫⁻ x, patchWeight B a p x ∂m₀.μ ≤ ((C*(mass S).toNNReal : ℝ≥0):ℝ≥0∞) := by
    have ht : mass S ≠ ⊤ := m₀.total ▸ measure_ne_top _ _
    rw [ENNReal.coe_mul,ENNReal.coe_toNNReal ht,←m₀.total]
    apply (patchWeight_integral_le B a hd' m₀.μ p (fun i => by simpa only [MeshBox.localMeasure_univ] using hE i)).trans
    exact mul_le_mul_left (by exact_mod_cast hC) _
  have hm := H m (le_max_left _ (A k)) (fun i => (he i (k+1) le_rfl).1)
  have hb := H b (le_max_right (A (k+1)) _) (fun i => (he i k (by omega)).2)
  have ht n := (mass_smoothPushSeq m f χ (patchMap_derivative_pow B a hd' ha · (k+1)) n).trans hm
  have htB n := (mass_smoothPushSeq b f χ (patchMap_derivative_pow B a hd' ha · k) n).trans hb
  let U := weakCurrentLimit _ ht
  have comm n : bdry (smoothPushSeq f χ n T) = smoothPushSeq f χ n (bdry T) :=
    bdry_pushWithCut _ _ _ _ _ _ fun _ hx => χ.eventuallyEq_one_of_mem_ball (hs' hx)
  have hb' n : mass (bdry (smoothPushSeq f χ n T)) ≤ (C*(mass (bdry T)).toNNReal : ℝ≥0) := by rw [comm]; exact htB n
  have hU : mass U ≤ C * mass T := by simpa only [ENNReal.coe_mul,ENNReal.coe_toNNReal (mass_finite hT)] using mass_weakCurrentLimit _ ht
  have eqB : bdry U = _ := bdry_weakCurrentLimit _ ht hb'
  have hB : mass (bdry U) ≤ C * mass (bdry T) := by
    rw [eqB]; simpa only [ENNReal.coe_mul,ENNReal.coe_toNNReal (mass_finite (normal_bdry hT))] using mass_weakCurrentLimit _ hb'
  have hsup : support U ⊆ patchTarget B (support T) r := by
    apply weak_smoothPush_support m f χ (patchTarget_closed ..)
      (patch_images B m a hd ha (Nat.succ_pos k) (fun i => ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) (he i (k+1) le_rfl).1) hr)
      (patchWeight_measurable B a (k+1)) (ne_top_of_le_ne_top ENNReal.coe_ne_top hm)
      (patchMap_derivative_pow B a hd' ha · (k+1)) ht
  have hlim (ω : Test d k) : Tendsto (fun n => smoothPushSeq f χ n (bdry T) ω) currentLimitFilter (𝓝 (bdry U ω)) := by
    rw [eqB]; simpa only [←comm] using tendsto_weakCurrentLimit _ hb' ω
  refine ⟨⟨a,ha,χ,hs',U,⟨((support_compact hT).cthickening (r := r)).of_isClosed_subset (isClosed_support U) (hsup.trans inter_subset_left),
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (mass_finite hT)) hU,
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (mass_finite (normal_bdry hT))) hB⟩,
    hsup,hU,hB,tendsto_weakCurrentLimit _ ht,hlim,?_⟩⟩
  intro hsB
  ext ω
  have e := hlim ω
  exact tendsto_nhds_unique e (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    congrArg (fun V : Functional d k => V ω) (patch_push_fixes B a ha χ ((support_bdry_subset T).trans hs') hsB n).symm))

end FIFN.Euclidean
