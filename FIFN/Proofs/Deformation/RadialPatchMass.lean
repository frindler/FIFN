module
public import FIFN.Proofs.Deformation.StableCubePatches
public import FIFN.Proofs.Deformation.PatchProjection

/-! # Uniform mass and support bounds for the stable radial maps -/
@[expose] public section
noncomputable section
open scoped BigOperators NNReal ENNReal Topology Classical
open Set Filter Metric MeasureTheory
namespace FIFN.Euclidean

theorem massRepresentation_dominates {d k} {T : Functional d k} (m : MassRepresentation T) (ω : Test d k) :
    ENNReal.ofReal |T ω| ≤ ∫⁻ x, ‖ω.val x‖ₑ ∂m.μ := by
  have h := m.restrict_eval_bound univ MeasurableSet.univ ω
  rw [m.restrict_univ,Measure.restrict_univ] at h
  apply (ENNReal.ofReal_le_ofReal h).trans_eq
  rw [ofReal_integral_eq_lintegral_ofReal (test_integrable m.μ ω).norm (Eventually.of_forall fun _ => norm_nonneg _)]
  simp only [ofReal_norm]

private theorem radial_power_le {u v K : ℝ≥0∞} (h : u ≤ 1+K*v) (p : ℕ) :
    u^p ≤ (1+K)^p*(1+v^p) := by
  by_cases hv : v ≤ 1
  · have h' : u ≤ 1+K := h.trans (add_le_add_right (mul_le_of_le_one_right' hv) _)
    exact (pow_le_pow_left' h' _).trans (le_mul_of_one_le_right' (by exact le_self_add))
  · have hv' : 1 ≤ v := le_of_not_ge hv
    have h' : u ≤ (1+K)*v := by rw [add_mul,one_mul]; exact h.trans (add_le_add_left hv' _)
    exact (pow_le_pow_left' h' _).trans (by rw [mul_pow]; exact mul_le_mul_right le_add_self _)

variable {d : ℕ} {ι : Type*} [Fintype ι] (B : ι → MeshBox d) (a : ι → E d)

theorem radialPatch_derivative_pow (hd : Pairwise (fun i j => Disjoint (interior (B i).carrier) (interior (B j).carrier)))
    (ha : ∀ i j, |a i j| ≤ 1/2) (K : ℝ≥0)
    (hK : ∀ i n x, x ≠ a i → ‖fderiv ℝ (unitBoxStage (a i) n) x‖ ≤ 1+K/‖x-a i‖)
    (n p : ℕ) (x : E d) :
    (max 1 ‖fderiv ℝ (radialPatch B a n) x‖ₑ)^p ≤ patchWeightWith B a (1+K) p x := by
  by_cases hx : ∃ i, x ∈ interior (B i).carrier
  · obtain ⟨i,hi⟩ := hx
    rw [(radialPatch_inside B a hd ha hi n).fderiv_eq,(B i).boxStage_fderiv]
    apply le_trans (b := ((1+K:ℝ≥0):ℝ≥0∞)^p*patchSummand B a i p x) _ (le_add_self.trans' (mul_le_mul_right (Finset.single_le_sum (f := fun j => patchSummand B a j p x) (fun _ _ => zero_le) (Finset.mem_univ i)) _))
    simp only [patchSummand,indicator_of_mem hi,ENNReal.coe_add,ENNReal.coe_one]
    by_cases hp : p = 0
    · simp [hp]
    by_cases he : (B i).coord x = a i
    · simp [he,zero_pow hp,ENNReal.mul_top,add_eq_zero]
    · rw [ENNReal.inv_pow]
      apply radial_power_le
      apply max_le le_self_add
      have H := ENNReal.ofReal_le_ofReal (hK i n _ he)
      rw [ofReal_norm,ENNReal.ofReal_add (by norm_num) (by positivity),ENNReal.ofReal_one,
          ENNReal.ofReal_div_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)),
          ENNReal.ofReal_coe_nnreal,ofReal_norm,div_eq_mul_inv,enorm_sub_rev] at H
      exact H
  · rw [(radialPatch_outside B a ha (not_exists.mp hx) n).fderiv_eq,fderiv_id]
    have H : ‖ContinuousLinearMap.id ℝ (E d)‖ₑ ≤ 1 := by rw [←ofReal_norm,←ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.norm_id_le
    rw [max_eq_left H,one_pow]; exact le_self_add

theorem radialPatch_images {p} {T : Functional d p} (m : MassRepresentation T)
    (hd : Pairwise (fun i j => Disjoint (B i).carrier (interior (B j).carrier)))
    (ha : ∀ i j, |a i j| ≤ 1/2) {j : ℕ} (hj : 0 < j)
    (he : ∀ i, faceEnergy j ((B i).localMeasure m.μ) (a i) ≠ ⊤)
    {r : ℝ} (hr : ∀ i, 2*d*(B i).radius ≤ r) :
    ∀ᵐ x ∂m.μ, ∃ y ∈ patchTarget B (support T) r, Tendsto (fun n => radialPatch B a n x) atTop (𝓝 y) := by
  have hd' : Pairwise (fun i j => Disjoint (interior (B i).carrier) (interior (B j).carrier)) :=
    fun _ _ h => (hd h).mono_left interior_subset
  have havoid (i : ι) : ∀ᵐ x ∂m.μ, x ∈ interior (B i).carrier → (B i).coord x ≠ a i := by
    apply (ae_restrict_iff' isOpen_interior.measurableSet).mp
    exact ae_of_ae_map (B i).coord_measurable.aemeasurable (ae_ne_faceCenter hj (he i))
  filter_upwards [m.ae_mem_support,Filter.eventually_all.mpr havoid] with x hx hax
  by_cases h : ∃ i, x ∈ interior (B i).carrier
  · obtain ⟨i,hi⟩ := h
    obtain ⟨v,hv,hl⟩ := unitBoxStage_exit (ha i) ((B i).coord_mem_interior.mpr hi) (hax i hi)
    have hwall := (B i).point_mem_frontier hv
    have hcell := (B i).closed_carrier.frontier_subset hwall
    refine ⟨(B i).point v,⟨mem_cthickening_of_dist_le _ x _ _ hx (((B i).dist_le_diameter hcell (interior_subset hi)).trans (hr i)),?_⟩,?_⟩
    · intro hy
      obtain ⟨l,hl⟩ := mem_iUnion.mp hy
      by_cases e : i = l
      · subst l; exact hwall.2 hl
      · exact (hd e).le_bot ⟨hcell,hl⟩
    · exact ((B i).frame.symm.continuous.continuousAt.tendsto.comp hl).congr'
        (Eventually.of_forall fun n => (radialPatch_inside B a hd' ha hi n).eq_of_nhds.symm)
  · exact ⟨x,⟨self_subset_cthickening _ hx,fun h' => h (mem_iUnion.mp h')⟩,
      tendsto_const_nhds.congr' (Eventually.of_forall fun n => (radialPatch_outside B a ha (not_exists.mp h) n).eq_of_nhds.symm)⟩

end FIFN.Euclidean
