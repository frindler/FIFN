module
public import FIFN.Proofs.Deformation.BoxProjectionGeometry
public import FIFN.Proofs.Deformation.PatchEstimates

/-! # Simultaneous smooth radial maps with stable face restrictions -/
@[expose] public section
noncomputable section
open scoped BigOperators NNReal ENNReal Topology Classical
open Set Filter Metric MeasureTheory
namespace FIFN.Euclidean
namespace MeshBox
variable {d} (B : MeshBox d)

theorem coord_mem_interior {x} : B.coord x ∈ interior (centeredFace 0) ↔ x ∈ interior B.carrier := by
  change x ∈ B.frame ⁻¹' interior _ ↔ _
  rw [B.frame.preimage_interior]; rfl

def boxStage (a : E d) (n : ℕ) (x : E d) := B.point (unitBoxStage a n (B.coord x))

theorem boxStage_smooth (a : E d) (n : ℕ) : ContDiff ℝ (⊤:ℕ∞) (B.boxStage a n) := by
  apply contDiff_const.add
  apply (contDiff_const (c := B.radius)).smul
  exact (unitBoxStage_smooth a n).comp ((contDiff_const (c := B.radius⁻¹)).smul (contDiff_id.sub contDiff_const))

theorem boxStage_fderiv (a : E d) (n : ℕ) (x : E d) :
    fderiv ℝ (B.boxStage a n) x = fderiv ℝ (unitBoxStage a n) (B.coord x) := by
  let L := fderiv ℝ (unitBoxStage a n) (B.coord x)
  have hc : HasFDerivAt B.coord (B.radius⁻¹ • ContinuousLinearMap.id ℝ (E d)) x :=
    ((hasFDerivAt_id x).sub_const B.center).const_smul B.radius⁻¹
  have hf := (unitBoxStage_smooth a n).differentiable (by simp) (B.coord x)
  have H := ((hf.hasFDerivAt.comp (f := B.coord) x hc).const_smul B.radius).const_add B.center
  rw [show fderiv ℝ (B.boxStage a n) x = _ from H.fderiv]
  ext v
  simp [smul_smul,B.positive.ne']


theorem boxStage_outside {a x : E d} (ha : ∀ i, |a i| ≤ 1/2) (n : ℕ)
    (hx : x ∉ interior B.carrier) : B.boxStage a n =ᶠ[𝓝 x] id := by
  have h := unitBoxStage_fixes ha (mt B.coord_mem_interior.mp hx) n
  filter_upwards [B.frame.continuous.continuousAt.eventually h] with y hy
  change unitBoxStage a n (B.coord y) = B.coord y at hy
  simp [boxStage,hy]

end MeshBox

variable {d : ℕ} {ι : Type*} [Fintype ι] (B : ι → MeshBox d) (a : ι → E d)

def radialPatch (n : ℕ) (x : E d) := x+∑ i, ((B i).boxStage (a i) n x-x)

theorem radialPatch_smooth (n : ℕ) : ContDiff ℝ (⊤:ℕ∞) (radialPatch B a n) :=
  contDiff_id.add (ContDiff.sum fun i _ => ((B i).boxStage_smooth (a i) n).sub contDiff_id)

theorem radialPatch_inside (hd : Pairwise (fun i j => Disjoint (interior (B i).carrier) (interior (B j).carrier)))
    (ha : ∀ i j, |a i j| ≤ 1/2) {i x} (hx : x ∈ interior (B i).carrier) (n : ℕ) :
    radialPatch B a n =ᶠ[𝓝 x] (B i).boxStage (a i) n := by
  have H (j : ι) : ∀ᶠ y in 𝓝 x, j ≠ i → (B j).boxStage (a j) n y = y := by
    by_cases e : j = i
    · simp [e]
    · exact ((B j).boxStage_outside (ha j) n (fun h => (hd e).le_bot ⟨h,hx⟩)).mono fun _ hy _ => hy
  filter_upwards [Filter.eventually_all.mpr H] with y hy
  rw [radialPatch,Finset.sum_eq_single i (fun j _ hj => sub_eq_zero.mpr (hy j hj)) (by simp)]
  abel

theorem radialPatch_outside (ha : ∀ i j, |a i j| ≤ 1/2) {x} (hx : ∀ i, x ∉ interior (B i).carrier) (n : ℕ) :
    radialPatch B a n =ᶠ[𝓝 x] id := by
  have H (i : ι) := (B i).boxStage_outside (ha i) n (hx i)
  filter_upwards [Filter.eventually_all.mpr H] with y hy
  change y+∑ i, ((B i).boxStage (a i) n y-y) = y
  simp only [show ∀ i, (B i).boxStage (a i) n y = y from hy,sub_self,Finset.sum_const_zero,add_zero]

theorem radialPatch_lipschitz (hd : Pairwise (fun i j => Disjoint (interior (B i).carrier) (interior (B j).carrier)))
    (ha : ∀ i j, |a i j| ≤ 1/2) (n : ℕ) : ∃ L, LipschitzWith L (radialPatch B a n) := by
  choose L hL using fun i => unitBox_smoothStage_lipschitz (ha i) _ (boxScale_pos n)
  refine ⟨1+∑ i, L i,lipschitzWith_of_nnnorm_fderiv_le ((radialPatch_smooth B a n).differentiable (by simp)) ?_⟩
  intro x
  by_cases h : ∃ i, x ∈ interior (B i).carrier
  · obtain ⟨i,hi⟩ := h
    rw [(radialPatch_inside B a hd ha hi n).fderiv_eq,(B i).boxStage_fderiv]
    have hw : ‖fderiv ℝ (unitBoxStage (a i) n) ((B i).coord x)‖₊ ≤ L i :=
      norm_fderiv_le_of_lipschitz ℝ (hL i)
    exact hw.trans ((Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)).trans le_add_self)
  · rw [(radialPatch_outside B a ha (not_exists.mp h) n).fderiv_eq,fderiv_id]
    have h : ‖ContinuousLinearMap.id ℝ (E d)‖₊ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact h.trans le_self_add

theorem radialPatch_displacement (hd : Pairwise (fun i j => Disjoint (interior (B i).carrier) (interior (B j).carrier)))
    (ha : ∀ i j, |a i j| ≤ 1/2) (r : ℝ≥0) (hr : ∀ i, 4*d*(B i).radius ≤ r) (n : ℕ) (x : E d) :
    ‖radialPatch B a n x-x‖ ≤ r := by
  obtain ⟨_,_,he⟩ := unitBox_deformation_estimates d
  by_cases h : ∃ i, x ∈ interior (B i).carrier
  · obtain ⟨i,hi⟩ := h
    rw [(radialPatch_inside B a hd ha hi n).eq_of_nhds,←dist_eq_norm]
    change dist ((B i).point _) x ≤ _
    conv_lhs => rhs; rw [←(B i).point_coord x]
    unfold MeshBox.point
    rw [dist_add_left,dist_smul₀,Real.norm_of_nonneg (B i).positive.le,dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (he _ (ha i) _ (boxScale_pos n) _).1 (B i).positive.le).trans (by simpa only [mul_comm (B i).radius] using hr i)
  · rw [(radialPatch_outside B a ha (not_exists.mp h) n).eq_of_nhds]; simp

end FIFN.Euclidean
