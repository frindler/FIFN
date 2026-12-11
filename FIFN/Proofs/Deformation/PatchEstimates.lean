module

public import FIFN.Proofs.Deformation.CubePatches

/-! # Mass estimates for simultaneous face projections

The contribution of each singular center is charged only to its cube's
interior. Disjointness makes the bound independent of the number of cubes.
-/
@[expose] public section
noncomputable section
open scoped Classical NNReal ENNReal Topology BigOperators
open Set Filter Metric MeasureTheory
namespace FIFN.Euclidean

def MeshBox.localMeasure {d} (B : MeshBox d) (μ : Measure (E d)) :=
  (μ.restrict (interior B.carrier)).map B.coord

instance {d} (B : MeshBox d) (μ : Measure (E d)) [IsFiniteMeasure μ] : IsFiniteMeasure (B.localMeasure μ) := by
  unfold MeshBox.localMeasure; infer_instance

theorem MeshBox.coord_measurable {d} (B : MeshBox d) : Measurable B.coord := B.frame.continuous.measurable

theorem MeshBox.localMeasure_univ {d} (B : MeshBox d) (μ : Measure (E d)) :
    B.localMeasure μ univ = μ (interior B.carrier) := by
  simp [MeshBox.localMeasure,Measure.map_apply B.coord_measurable MeasurableSet.univ]

variable {d : ℕ} {ι : Type*} [Fintype ι] (B : ι → MeshBox d) (a : ι → E d)

def patchSummand (i : ι) (p : ℕ) := (interior (B i).carrier).indicator
  (fun x => 1 + (‖a i - (B i).coord x‖ₑ ^ p)⁻¹)

omit [Fintype ι] in
theorem patchSummand_measurable (i : ι) (p : ℕ) : Measurable (patchSummand B a i p) :=
  ((measurable_const.add (measurable_faceWeight p (a i))).comp (B i).coord_measurable).indicator
    isOpen_interior.measurableSet

def patchWeightWith (K : ℝ≥0) (p : ℕ) (x : E d) : ℝ≥0∞ :=
  1 + (K : ℝ≥0∞)^p * ∑ i, patchSummand B a i p x

def patchWeight (p : ℕ) := patchWeightWith B a (relativeDistortion d) p

theorem patchWeightWith_measurable (K : ℝ≥0) (p : ℕ) : Measurable (patchWeightWith B a K p) :=
  (Finset.measurable_fun_sum _ (fun i _ => patchSummand_measurable B a i p)).const_mul _ |>.const_add 1

theorem patchWeight_measurable (p : ℕ) : Measurable (patchWeight B a p) :=
  patchWeightWith_measurable B a _ p

theorem patchMap_derivative_pow (hd : Pairwise (fun i j => Disjoint (interior (B i).carrier) (interior (B j).carrier)))
    (ha : ∀ i, ‖a i‖ ≤ 1/2) (n p : ℕ) (x : E d) :
    ‖fderiv ℝ (patchMap B a n) x‖ₑ^p ≤ patchWeight B a p x := by
  unfold patchWeight patchWeightWith
  by_cases hx : ∃ i, x ∈ interior (B i).carrier
  · obtain ⟨i,hi⟩ := hx
    rw [(patchMap_inside B a hd ha hi n).fderiv_eq,(B i).affineProjection_fderiv (ha i)]
    apply (relativeFaceMap_derivative_pow (ha i) n p _).trans
    apply le_trans (b := (relativeDistortion d : ℝ≥0∞)^p * ∑ j, patchSummand B a j p x) _ (by exact le_add_self)
    apply mul_le_mul_right
    apply le_trans _ (Finset.single_le_sum (f := fun j => patchSummand B a j p x) (fun _ _ => zero_le) (Finset.mem_univ i))
    simp [patchSummand,hi]
  · rw [(patchMap_outside B a ha (not_exists.mp hx) n).fderiv_eq,fderiv_id]
    apply le_trans (b := (1:ℝ≥0∞)) _ (by exact le_self_add)
    apply pow_le_one₀ zero_le
    rw [←ofReal_norm,←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.norm_id_le

theorem patchWeightWith_integral_le (L : ℝ≥0) (hd : Pairwise (fun i j => Disjoint (interior (B i).carrier) (interior (B j).carrier)))
    (μ : Measure (E d)) (p : ℕ) {K : ℝ≥0}
    (he : ∀ i, faceEnergy p ((B i).localMeasure μ) (a i) ≤ K * μ (interior (B i).carrier)) :
    ∫⁻ x, patchWeightWith B a L p x ∂μ ≤ (1 + (L : ℝ≥0∞)^p * (1+K)) * μ univ := by
  have hi (i : ι) : ∫⁻ x, patchSummand B a i p x ∂μ ≤ (1+(K:ℝ≥0∞)) * μ (interior (B i).carrier) := by
    rw [patchSummand,lintegral_indicator isOpen_interior.measurableSet,lintegral_add_left measurable_const]
    have H := he i
    unfold faceEnergy MeshBox.localMeasure at H
    rw [lintegral_map (measurable_faceWeight p (a i)) (B i).coord_measurable] at H
    simpa only [lintegral_const,one_mul,Measure.restrict_apply_univ,add_mul] using add_le_add (le_refl (μ (interior (B i).carrier))) H
  have hs : ∑ i, μ (interior (B i).carrier) ≤ μ univ := by
    have h := measure_iUnion (μ := μ) hd (fun _ => isOpen_interior.measurableSet)
    rw [tsum_fintype] at h
    exact h ▸ measure_mono (subset_univ _)
  have hm : Measurable (fun x => ∑ i, patchSummand B a i p x) :=
    Finset.measurable_fun_sum _ (fun i _ => patchSummand_measurable B a i p)
  simp only [patchWeightWith,lintegral_add_left measurable_const,lintegral_const,one_mul,
    lintegral_const_mul _ hm,lintegral_finsetSum _ (fun i _ => patchSummand_measurable B a i p)]
  rw [add_mul,one_mul,mul_assoc]
  apply add_le_add le_rfl
  apply mul_le_mul_right
  exact (Finset.sum_le_sum (fun i _ => hi i)).trans (by rw [←Finset.mul_sum]; exact mul_le_mul_right hs _)

theorem patchWeight_integral_le (hd : Pairwise (fun i j => Disjoint (interior (B i).carrier) (interior (B j).carrier)))
    (μ : Measure (E d)) (p : ℕ) {K : ℝ≥0}
    (he : ∀ i, faceEnergy p ((B i).localMeasure μ) (a i) ≤ K * μ (interior (B i).carrier)) :
    ∫⁻ x, patchWeight B a p x ∂μ ≤ (1 + (relativeDistortion d : ℝ≥0∞)^p * (1+K)) * μ univ :=
  patchWeightWith_integral_le B a _ hd μ p he

end FIFN.Euclidean
