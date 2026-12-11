module
public import FIFN.Proofs.Deformation.SmoothUnitBoxProjection

/-! # Smooth radial deformations of the unit box

The centres lie in the half-sized box. The displacement bound and the constant
in the derivative bound depend only on the dimension.
-/
@[expose] public section
noncomputable section
open scoped Classical NNReal ENNReal Topology BigOperators
open Set Filter MeasureTheory
namespace FIFN.Euclidean

def unitBoxSide (b : Bool) : ℝ := if b then 1 else -1

def unitBoxRatio {d} (a : E d) (face : Fin d × Bool) (x : E d) : ℝ :=
  (x face.1-a face.1)/(unitBoxSide face.2-a face.1)

def unitBoxFaces {d} (a : E d) := (Finset.univ : Finset (Fin d × Bool)).toList.map (unitBoxRatio a)

theorem unitBoxRatio_mem {d} (a : E d) (f : Fin d × Bool) : unitBoxRatio a f ∈ unitBoxFaces a := by
  simp [unitBoxFaces]

theorem unitBoxRatio_smooth {d} (a : E d) (f : Fin d × Bool) : ContDiff ℝ (⊤:ℕ∞) (unitBoxRatio a f) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) f.1).contDiff.sub contDiff_const).div_const _

private theorem unitBoxFaces_smooth {d} (a : E d) : ∀ w ∈ unitBoxFaces a, ContDiff ℝ (⊤:ℕ∞) w := by
  intro w hw
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hw
  exact unitBoxRatio_smooth a f

private theorem unitBoxDenominator {d} {a : E d} (ha : ∀ i, |a i| ≤ 1/2) (f : Fin d × Bool) :
    1/2 ≤ |unitBoxSide f.2-a f.1| ∧ |unitBoxSide f.2-a f.1| ≤ 2 := by
  obtain ⟨i,b⟩ := f
  have h := abs_le.mp (ha i)
  cases b <;> simp only [unitBoxSide,Bool.false_eq_true,ite_false,ite_true] <;>
    constructor <;> first | rw [abs_of_nonneg (by linarith : 0 ≤ 1-a i)]; linarith | rw [abs_of_nonpos (by linarith : -1-a i ≤ 0)]; linarith

private theorem unitBoxRatio_lipschitz {d} {a : E d} (ha : ∀ i, |a i| ≤ 1/2) (f : Fin d × Bool) :
    LipschitzWith 2 (unitBoxRatio a f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hden := (unitBoxDenominator ha f).1
  have hd : 0 < |unitBoxSide f.2-a f.1| := by linarith
  rw [Real.dist_eq,unitBoxRatio,unitBoxRatio,←sub_div,sub_sub_sub_cancel_right,abs_div,div_le_iff₀ hd]
  have hxy : |x f.1-y f.1| ≤ dist x y := PiLp.norm_apply_le (p := 2) (x-y) f.1
  exact hxy.trans (by norm_num; nlinarith [mul_nonneg (dist_nonneg (x := x) (y := y)) (sub_nonneg.mpr hden)])

private theorem norm_le_sum_unitBox_coords {d} (v : E d) : ‖v‖ ≤ ∑ i, |v i| := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  calc
    ‖v‖ = ‖∑ i, b.repr v i • b i‖ := by rw [b.sum_repr]
    _ ≤ ∑ i, ‖b.repr v i • b i‖ := norm_sum_le ..
    _ = _ := by apply Finset.sum_congr rfl; intro i _; simp [norm_smul,b,Real.norm_eq_abs]

private theorem exists_nonnegative_ratio {d} {a : E d} (ha : ∀ i, |a i| ≤ 1/2) (x : E d) (i : Fin d) :
    ∃ e : Bool, 0 ≤ unitBoxRatio a (i,e) x ∧ |x i-a i| ≤ 2*unitBoxRatio a (i,e) x := by
  let e := decide (a i ≤ x i)
  let w := unitBoxRatio a (i,e) x
  have h := abs_le.mp (ha i)
  have hw : 0 ≤ w := by
    by_cases hh : a i ≤ x i
    · apply div_nonneg (sub_nonneg.mpr hh); simp [unitBoxSide,e,hh]; linarith
    · apply div_nonneg_iff.mpr (Or.inr ⟨sub_nonpos.mpr (le_of_not_ge hh),?_⟩); simp [unitBoxSide,e,hh]; linarith
  have hd := unitBoxDenominator ha (i,e)
  have hn : unitBoxSide e-a i ≠ 0 := fun hz => by rw [hz,abs_zero] at hd; norm_num at hd
  refine ⟨e,hw,?_⟩
  have he : x i-a i = w*(unitBoxSide e-a i) := by dsimp [w,unitBoxRatio]; field_simp
  rw [he,abs_mul,abs_of_nonneg hw,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left hd.2 hw

theorem unitBoxGauge_distance {d} {a : E d} (ha : ∀ i, |a i| ≤ 1/2) (δ : ℝ) (hδ : 0 < δ) (x : E d) :
    ‖x-a‖ ≤ ((4:ℝ)*d)*smoothGauge δ (unitBoxFaces a) x := by
    apply (norm_le_sum_unitBox_coords _).trans
    let q := smoothGauge δ (unitBoxFaces a) x
    have hδq := smoothGauge_scale_le hδ (unitBoxFaces a) x
    calc
      _ ≤ ∑ _ : Fin d, 4*q := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨e,_,he⟩ := exists_nonnegative_ratio ha x i
        have h := smoothGauge_face_lt hδ (unitBoxRatio_mem a (i,e)) x
        change |x i-a i| ≤ 4*q
        dsimp [q]; linarith
      _ = _ := by simp [q]; ring

/-- Uniform in the choice of the centre and the scale. The final estimate has
the integrable first-order singularity used in the centre-selection argument. -/
theorem unitBox_deformation_estimates (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : E d), (∀ i, |a i| ≤ 1/2) → ∀ δ, 0 < δ → ∀ x,
      ‖smoothFaceProjection a (unitBoxFaces a) δ x-x‖ ≤ 4*d ∧
      (x ≠ a → ‖fderiv ℝ (smoothFaceProjection a (unitBoxFaces a) δ) x‖ ≤ 1+K/‖x-a‖) := by
  obtain ⟨L,hL⟩ := smoothGauge_uniform_family d (Fintype.card (Fin d × Bool)) 2
  obtain ⟨C,hC,hc⟩ := radialCoefficient_deriv_bound
  let S : ℝ≥0 := 4*d
  let K := 1 + C*(L:ℝ)*S
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K*S,mul_nonneg hK S.coe_nonneg,?_⟩
  intro a ha
  have hL' := hL (unitBoxFaces a) (by simp [unitBoxFaces]) (by
    intro w hw; obtain ⟨f,_,rfl⟩ := List.mem_map.mp hw; exact unitBoxRatio_lipschitz ha f)
  have hs (δ : ℝ) (hδ : 0 < δ) (x : E d) : ‖x-a‖ ≤ (S:ℝ)*smoothGauge δ (unitBoxFaces a) x := by
    simpa only [S,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast] using unitBoxGauge_distance ha δ hδ x
  have H := smoothFaceProjection_estimates_of_deriv_bound a (unitBoxFaces a) (unitBoxFaces_smooth a) S L hL' hs C hC hc
  intro δ hδ x
  obtain ⟨hmove,hder⟩ := H δ hδ x
  refine ⟨by simpa [S] using hmove,?_⟩
  intro hx
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hq := hδ.trans_le (smoothGauge_scale_le hδ (unitBoxFaces a) x)
  apply hder.trans
  apply add_le_add_right
  apply (div_le_div_iff₀ hq hd).mpr
  exact (mul_le_mul_of_nonneg_left (hs δ hδ x) hK).trans_eq (by ring)

theorem unitBox_smoothStage_lipschitz {d} {a : E d} (ha : ∀ i, |a i| ≤ 1/2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ L, LipschitzWith L (smoothFaceProjection a (unitBoxFaces a) δ) := by
  obtain ⟨B,hB⟩ := smoothGauge_uniform_lipschitz (unitBoxFaces a) (fun w hw => by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw; exact ⟨2,unitBoxRatio_lipschitz ha j⟩)
  obtain ⟨C,hC,hc⟩ := radialCoefficient_deriv_bound
  let S : ℝ≥0 := 4*d
  have hs (t : ℝ) (ht : 0 < t) (y : E d) : ‖y-a‖ ≤ (S:ℝ)*smoothGauge t (unitBoxFaces a) y := by
    simpa [S] using unitBoxGauge_distance ha t ht y
  have H := smoothFaceProjection_estimates_of_deriv_bound a _ (unitBoxFaces_smooth a) S B hB hs C hC hc
  let K := 1+C*B*S
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨⟨1+K/δ,by positivity⟩,lipschitzWith_of_nnnorm_fderiv_le
    ((smoothFaceProjection_smooth _ _ (unitBoxFaces_smooth a) hδ).differentiable (by simp)) ?_⟩
  intro x
  exact (H δ hδ x).2.trans (add_le_add le_rfl (div_le_div_of_nonneg_left hK hδ (smoothGauge_scale_le hδ (unitBoxFaces a) x)))

end FIFN.Euclidean
