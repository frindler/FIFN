module
public import FIFN.Proofs.Deformation.CoordinateDeformation

/-! # The possible endpoints of a coordinate projection -/
@[expose] public section
noncomputable section
open scoped BigOperators NNReal ENNReal Topology Classical
open Set Filter Metric MeasureTheory
namespace FIFN.Euclidean

variable {d m : ℕ} {ι : Type*} [Fintype ι] (B : ι → MeshBox m)

omit [Fintype ι] in
def IsPatchEndpoint (x y : E m) : Prop :=
  ((∀ i, x ∉ interior (B i).carrier) ∧ y = x) ∨
  ∃ i, x ∈ interior (B i).carrier ∧ y ∈ frontier (B i).carrier

theorem ae_patch_endpoint_of_avoid (a : ι → E m) (μ : Measure (E m)) [IsFiniteMeasure μ]
    (hd : Pairwise (fun i j => Disjoint (interior (B i).carrier) (interior (B j).carrier)))
    (ha : ∀ i j, |a i j| ≤ 1/2)
    (havoid : ∀ i, ∀ᵐ x ∂μ, x ∈ interior (B i).carrier → (B i).coord x ≠ a i) :
    ∀ᵐ x ∂μ, ∃ v, IsPatchEndpoint B x v ∧ Tendsto (fun n => radialPatch B a n x) atTop (𝓝 v) := by
  filter_upwards [Filter.eventually_all.mpr havoid] with x hx
  by_cases h : ∃ i, x ∈ interior (B i).carrier
  · obtain ⟨i,hi⟩ := h
    obtain ⟨v,hv,hl⟩ := unitBoxStage_exit (ha i) ((B i).coord_mem_interior.mpr hi) (hx i hi)
    exact ⟨(B i).point v,Or.inr ⟨i,hi,(B i).point_mem_frontier hv⟩,
      ((B i).frame.symm.continuous.continuousAt.tendsto.comp hl).congr'
        (Eventually.of_forall fun n => (radialPatch_inside B a hd ha hi n).eq_of_nhds.symm)⟩
  · exact ⟨x,Or.inl ⟨not_exists.mp h,rfl⟩,
      tendsto_const_nhds.congr' (Eventually.of_forall fun n => (radialPatch_outside B a ha (not_exists.mp h) n).eq_of_nhds.symm)⟩

theorem ae_patch_endpoint (a : ι → E m) (μ : Measure (E m)) [IsFiniteMeasure μ]
    (hd : Pairwise (fun i j => Disjoint (interior (B i).carrier) (interior (B j).carrier)))
    (ha : ∀ i j, |a i j| ≤ 1/2) {j : ℕ} (hj : 0 < j)
    (he : ∀ i, faceEnergy j ((B i).localMeasure μ) (a i) ≠ ⊤) :
    ∀ᵐ x ∂μ, ∃ v, IsPatchEndpoint B x v ∧ Tendsto (fun n => radialPatch B a n x) atTop (𝓝 v) := by
  have havoid (i : ι) : ∀ᵐ x ∂μ, x ∈ interior (B i).carrier → (B i).coord x ≠ a i := by
    apply (ae_restrict_iff' isOpen_interior.measurableSet).mp
    exact ae_of_ae_map (B i).coord_measurable.aemeasurable (ae_ne_faceCenter hj (he i))
  exact ae_patch_endpoint_of_avoid B a μ hd ha havoid

omit [Fintype ι] in
theorem IsPatchEndpoint.mem_target {x y : E m} (hx : IsPatchEndpoint B x y)
    (hd : Pairwise (fun i j => Disjoint (B i).carrier (interior (B j).carrier)))
    {r : ℝ} (hr : ∀ i, 2*m*(B i).radius ≤ r) {K : Set (E m)} (hK : x ∈ K) :
    y ∈ patchTarget B K r := by
  rcases hx with ⟨he,rfl⟩ | ⟨i,hi,hy⟩
  · exact ⟨self_subset_cthickening _ hK,fun hg => by obtain ⟨j,hj⟩ := mem_iUnion.mp hg; exact he j hj⟩
  have hcell := (B i).closed_carrier.frontier_subset hy
  refine ⟨mem_cthickening_of_dist_le _ x _ _ hK (((B i).dist_le_diameter hcell (interior_subset hi)).trans (hr i)),?_⟩
  intro hg
  obtain ⟨j,hj⟩ := mem_iUnion.mp hg
  by_cases hij : i=j
  · subst j; exact hy.2 hj
  · exact (hd hij).le_bot ⟨hcell,hj⟩

end FIFN.Euclidean
