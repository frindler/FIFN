module
public import FIFN.Proofs.Deformation.SmoothRadialGauge
public import FIFN.Proofs.Deformation.StraightHomotopy

/-! # A smooth family for the radial projection of a box

At a boundary point every smooth map equals the identity locally. At an
interior point with a strictly winning face the maps eventually agree locally
with the exact projection onto that face. The derivative estimate is uniform
in the regularization scale.
-/
@[expose] public section
noncomputable section
open scoped Classical NNReal ENNReal Topology
open Set Filter
namespace FIFN.Euclidean

def radialCoefficient (δ s : ℝ) := 1 + Real.smoothTransition ((1-δ-s)/δ) * (s⁻¹-1)

def smoothFaceProjection {d} (a : E d) (fs : List (E d → ℝ)) (δ : ℝ) (x : E d) :=
  a + radialCoefficient δ (smoothGauge δ fs x) • (x-a)

theorem smoothFaceProjection_smooth {d} (a : E d) (fs : List (E d → ℝ))
    (hf : ∀ f ∈ fs, ContDiff ℝ (⊤:ℕ∞) f) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (⊤:ℕ∞) (smoothFaceProjection a fs δ) := by
  have hq := smoothGauge_smooth δ fs hf
  have hpos x : 0 < smoothGauge δ fs x := hδ.trans_le (smoothGauge_scale_le hδ fs x)
  unfold smoothFaceProjection radialCoefficient
  exact contDiff_const.add ((contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub hq).div_const δ)).mul ((hq.inv (fun x => (hpos x).ne')).sub contDiff_const))).smul
      (contDiff_id.sub contDiff_const))

theorem smoothFaceProjection_eq_id_near {d} {a : E d} {fs : List (E d → ℝ)}
    (hf : ∀ f ∈ fs, ContDiff ℝ (⊤:ℕ∞) f) {δ : ℝ} (hδ : 0 < δ) {v : E d → ℝ}
    (hv : v ∈ fs) {x} (hx : 1 ≤ v x) : smoothFaceProjection a fs δ =ᶠ[𝓝 x] id := by
  have he : 1-δ < smoothGauge δ fs x := (sub_le_sub_right hx _).trans_lt (smoothGauge_face_lt hδ hv x)
  filter_upwards [((smoothGauge_smooth δ fs hf).continuous.continuousAt.eventually (lt_mem_nhds he))] with y hy
  change a + (1 + Real.smoothTransition ((1-δ-smoothGauge δ fs y)/δ)*_) • (y-a) = y
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) hδ.le),zero_mul,add_zero,one_smul]
  abel

theorem smoothFaceProjection_eq_face_near {d} (a : E d) {fs : List (E d → ℝ)} (hc : ∀ f ∈ fs, Continuous f)
    {w : E d → ℝ} (hw : w ∈ fs) {x : E d} (hx : w x ∈ Ioo (0:ℝ) 1)
    (hgap : ∀ v ∈ fs, v ≠ w → v x < w x) :
    ∃ η > 0, ∀ᶠ y in 𝓝 x, ∀ δ, 0 < δ → δ ≤ η →
      smoothFaceProjection a fs δ y = a+(w y)⁻¹ • (y-a) := by
  obtain ⟨η,hη,he⟩ := smoothGauge_locally_eq_face hc hw hx.1 hgap
  let b := (1-w x)/4
  have hb : 0 < b := div_pos (sub_pos.mpr hx.2) (by norm_num)
  refine ⟨min η b,lt_min hη hb,?_⟩
  have hm : w x < 1-2*b := by dsimp [b]; linarith [hx.2]
  filter_upwards [he,(hc w hw).continuousAt.eventually (gt_mem_nhds hm)] with y hy hwy
  intro δ hδ hd
  have h : 1 ≤ (1-δ-w y)/δ := (le_div_iff₀ hδ).mpr (by linarith [hd.trans (min_le_right ..)])
  simp only [smoothFaceProjection,hy δ hδ (hd.trans (min_le_left ..)),radialCoefficient,
    Real.smoothTransition.one_of_one_le h,one_mul]
  rw [show 1+((w y)⁻¹-1) = (w y)⁻¹ by ring]

private theorem transition_deriv_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((show ContDiff ℝ (⊤:ℕ∞) Real.smoothTransition from Real.smoothTransition.contDiff).continuous_deriv (by simp)).continuousOn
  refine ⟨max B 0,le_max_right ..,?_⟩
  intro x
  by_cases h : x < 0
  · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := (gt_mem_nhds h).mono fun _ hu => Real.smoothTransition.zero_of_nonpos hu.le
    rw [he.deriv_eq]; simp
  by_cases h' : 1 < x
  · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := (lt_mem_nhds h').mono fun _ hu => Real.smoothTransition.one_of_one_le hu.le
    rw [he.deriv_eq]; simp
  exact (hB _ ⟨le_of_not_gt h,le_of_not_gt h'⟩).trans (le_max_left ..)

private theorem radialCoefficient_hasDerivAt {δ s : ℝ} (hs : 0 < s) :
    HasDerivAt (radialCoefficient δ)
      (deriv Real.smoothTransition ((1-δ-s)/δ)*(-1/δ)*(s⁻¹-1) +
       Real.smoothTransition ((1-δ-s)/δ)*(-s⁻¹^2)) s := by
  have h := ((hasDerivAt_const s (1-δ)).sub (hasDerivAt_id s)).div_const δ
  have h' := (((show ContDiff ℝ (⊤:ℕ∞) Real.smoothTransition from Real.smoothTransition.contDiff).differentiable (by simp) _).hasDerivAt.comp s h).mul
    ((hasDerivAt_inv hs.ne').sub_const 1)
  convert! h'.const_add 1 using 1
  simp [inv_pow]

/-- The derivative of the collar cutoff costs at most a fixed multiple of
the inverse square of the gauge, uniformly in the smoothing scale. -/
theorem radialCoefficient_deriv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ s : ℝ}, 0 < δ → 0 < s →
    |deriv (radialCoefficient δ) s| ≤ C/s^2 := by
  obtain ⟨B,hB,hder⟩ := transition_deriv_bound
  refine ⟨2*B+1,by linarith,?_⟩
  intro δ s hδ hs
  let u := (1-δ-s)/δ
  by_cases hi : u < 0
  · have H : radialCoefficient δ =ᶠ[𝓝 s] fun _ => 1 := by
      have h : Continuous (fun t : ℝ => (1-δ-t)/δ) := by fun_prop
      filter_upwards [h.continuousAt.eventually (gt_mem_nhds hi)] with t ht
      simp [radialCoefficient,Real.smoothTransition.zero_of_nonpos ht.le]
    rw [H.deriv_eq]; simp; positivity
  by_cases hj : 1 < u
  · have H : radialCoefficient δ =ᶠ[𝓝 s] fun t => t⁻¹ := by
      have h : Continuous (fun t : ℝ => (1-δ-t)/δ) := by fun_prop
      filter_upwards [h.continuousAt.eventually (lt_mem_nhds hj)] with t ht
      simp only [radialCoefficient,Real.smoothTransition.one_of_one_le ht.le,one_mul]; ring
    rw [H.deriv_eq,deriv_inv,abs_neg,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s))]
    have hC : 1 ≤ 2*B+1 := by linarith
    simpa [one_div,inv_pow] using div_le_div_of_nonneg_right hC (sq_nonneg s)
  have hu₀ : 0 ≤ u := le_of_not_gt hi
  have hu₁ : u ≤ 1 := le_of_not_gt hj
  have hsmall : 1-s ≤ 2*δ := by have H := (div_le_iff₀ hδ).mp hu₁; linarith
  have hs₁ : s ≤ 1 := by have H := (le_div_iff₀ hδ).mp (show 0 ≤ (1-δ-s)/δ from hu₀); linarith
  rw [(radialCoefficient_hasDerivAt hs).deriv]
  apply (abs_add_le ..).trans
  simp only [abs_mul,abs_div,abs_neg,abs_one,abs_of_pos hδ,
    abs_of_nonneg (sub_nonneg.mpr ((one_le_inv₀ hs).mpr hs₁)),abs_of_nonneg (sq_nonneg s⁻¹),
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  calc
    _ ≤ B*(1/δ)*(s⁻¹-1) + 1*(s⁻¹^2) := by gcongr <;> first | exact hder _ | exact Real.smoothTransition.le_one _ | positivity | exact sub_nonneg.mpr ((one_le_inv₀ hs).mpr hs₁)
    _ ≤ (2*B+1)/s^2 := by
      field_simp
      nlinarith [mul_nonneg hB (mul_nonneg hs.le (sub_nonneg.mpr hsmall)),
        mul_nonneg (mul_nonneg hB (sub_nonneg.mpr hs₁)) (show 0 ≤ 2*δ by positivity)]

theorem radialCoefficient_norm_le {δ s : ℝ} (hs : 0 < s) : |radialCoefficient δ s| ≤ 1+s⁻¹ := by
  let w := Real.smoothTransition ((1-δ-s)/δ)
  have h₀ : 0 ≤ w := Real.smoothTransition.nonneg _
  have h₁ : w ≤ 1 := Real.smoothTransition.le_one _
  change |1+w*(s⁻¹-1)| ≤ _
  rw [abs_of_nonneg (by nlinarith [mul_nonneg h₀ (inv_nonneg.mpr hs.le)])]
  nlinarith [mul_le_of_le_one_left (inv_nonneg.mpr hs.le) h₁]

/-- A geometric bound on distance from the centre divided by the gauge gives
a scale-independent displacement and a first-order pole in the derivative. -/
theorem smoothFaceProjection_estimates_of_deriv_bound {d} (a : E d) (fs : List (E d → ℝ))
    (hf : ∀ f ∈ fs, ContDiff ℝ (⊤:ℕ∞) f) (S : ℝ≥0) (L : ℝ≥0)
    (hL : ∀ δ, 0 < δ → LipschitzWith L (smoothGauge δ fs))
    (hS : ∀ δ, 0 < δ → ∀ x, ‖x-a‖ ≤ S*smoothGauge δ fs x) :
    ∀ (C : ℝ), 0 ≤ C → (∀ {δ s : ℝ}, 0 < δ → 0 < s → |deriv (radialCoefficient δ) s| ≤ C/s^2) →
    ∀ δ, 0 < δ → ∀ x,
      ‖smoothFaceProjection a fs δ x-x‖ ≤ S ∧
      ‖fderiv ℝ (smoothFaceProjection a fs δ) x‖ ≤ 1+(1+C*L*S)/(smoothGauge δ fs x) := by
  intro C hC hc δ hδ x
  let q := smoothGauge δ fs
  let s := q x
  have hs : 0 < s := hδ.trans_le (smoothGauge_scale_le hδ fs x)
  have hx := hS δ hδ x
  change ‖x-a‖ ≤ S*s at hx
  constructor
  · change ‖a+radialCoefficient δ s • (x-a)-x‖ ≤ _
    rw [show a+radialCoefficient δ s • (x-a)-x = (radialCoefficient δ s-1) • (x-a) by rw [sub_smul,one_smul]; abel,norm_smul,Real.norm_eq_abs]
    by_cases hl : 1 ≤ s
    · have h : (1-δ-s)/δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      simp [radialCoefficient,Real.smoothTransition.zero_of_nonpos h]
    · have h : 0 ≤ s⁻¹-1 := sub_nonneg.mpr ((one_le_inv₀ hs).mpr (le_of_not_ge hl))
      simp only [radialCoefficient,add_sub_cancel_left,abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _),abs_of_nonneg h]
      have H := mul_le_of_le_one_left h (Real.smoothTransition.le_one ((1-δ-s)/δ))
      exact (mul_le_mul (H.trans (by linarith : s⁻¹-1 ≤ s⁻¹)) hx (norm_nonneg _) (inv_nonneg.mpr hs.le)).trans_eq (by field_simp)
  · have hq := (smoothGauge_smooth δ fs hf).differentiable (by simp) x
    have hR := (radialCoefficient_hasDerivAt (δ := δ) hs).differentiableAt.hasDerivAt
    have h := (hR.comp_hasFDerivAt x hq.hasFDerivAt).smul ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a)
    have he := h.const_add a
    rw [show fderiv ℝ (smoothFaceProjection a fs δ) x = _ from he.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖radialCoefficient δ s • v + (deriv (radialCoefficient δ) s * fderiv ℝ q x v) • (x-a)‖ ≤ _
    rw [add_comm (radialCoefficient δ s • v)]
    apply (norm_add_le ..).trans
    simp only [norm_smul,Real.norm_eq_abs,abs_mul]
    have hd : |fderiv ℝ q x v| ≤ L*‖v‖ := ((fderiv ℝ q x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (hL δ hδ)) (norm_nonneg _))
    calc
      _ ≤ (C/s^2)*(L*‖v‖)*(S*s)+(1+s⁻¹)*‖v‖ := by
        gcongr <;> first | exact hc hδ hs | exact hd | exact hx | exact radialCoefficient_norm_le hs
      _ = _ := by change _ = (1+(1+C*L*S)/s)*‖v‖; field_simp; ring

end FIFN.Euclidean
