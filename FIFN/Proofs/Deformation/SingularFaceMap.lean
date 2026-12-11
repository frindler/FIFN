module

public import FIFN.Proofs.Deformation.FaceProjectionMass

/-! # Removing the cutoff from one face projection
For every point except the center, the smooth approximations converge to the
radial retraction onto the boundary of the original cube.
-/
@[expose] public section
noncomputable section
open scoped NNReal ENNReal Topology
open Set Metric MeasureTheory Filter
namespace FIFN.Euclidean

def faceScale (n : ℕ) : ℝ≥0 := ((n:ℝ≥0)+1)⁻¹

theorem faceScale_pos (n : ℕ) : 0 < faceScale n := by simp [faceScale]

theorem faceScale_le_one (n : ℕ) : faceScale n ≤ 1 := by
  rw [faceScale,inv_le_one₀ (by positivity)]; simp

theorem faceScale_tendsto_zero : Tendsto (fun n => (faceScale n : ℝ)) atTop (𝓝 0) := by
  simpa [faceScale,Function.comp_def] using (tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop))

def faceMollifier (d n : ℕ) : ContDiffBump (0 : E d) where
  rIn := (faceScale n : ℝ)^2 / 2
  rOut := (faceScale n : ℝ)^2
  rIn_pos := by positivity [faceScale_pos n]
  rIn_lt_rOut := by have := (show (0:ℝ)<faceScale n from faceScale_pos n); nlinarith [sq_pos_of_pos this]

theorem faceMollifier_radius (d n : ℕ) : (faceMollifier d n).rOut ≤ (2*d+1 : ℝ) * faceScale n := by
  change (faceScale n:ℝ)^2 ≤ _
  have h : (faceScale n:ℝ) ≤ 1 := faceScale_le_one n
  nlinarith [mul_le_mul_of_nonneg_left h (faceScale n).2, mul_nonneg (Nat.cast_nonneg d : 0 ≤ (d:ℝ)) (faceScale n).2]

def faceMapSeq {d} (a : E d) (n : ℕ) := smoothFaceMap a (faceScale n) (faceMollifier d n)

theorem faceMapSeq_smooth {d} {a : E d} (ha : ‖a‖ ≤ 1/2) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (faceMapSeq a n) := smoothFaceMap_smooth ha (faceScale_pos n) _

def singularFaceMap {d} (a x : E d) := a + faceProjection (centeredFace a) 0 (x-a)

private theorem face_gauge_pos {d} {a x : E d} (ha : ‖a‖ ≤ 1/2) (hx : x ≠ a) :
    0 < gauge (centeredFace a) (x-a) := by
  have hR : 0 < (2*d+1:ℝ) := by positivity
  exact (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) hR).trans_le
    (le_gauge_of_subset_closedBall ((absorbent_ball_zero (by norm_num : 0<(1/2:ℝ))).mono
      (centeredFace_inner ha)) hR.le (centeredFace_outer ha))

theorem singularFaceMap_mem_frontier {d} {a x : E d} (ha : ‖a‖ ≤ 1/2) (hx : x ≠ a) :
    singularFaceMap a x ∈ frontier (centeredFace (0 : E d)) := by
  let e := Homeomorph.addLeft a
  have he : e ⁻¹' centeredFace (0 : E d) = centeredFace a := by
    ext v; simp [e,centeredFace,add_comm]
  have h0 : centeredFace a ∈ 𝓝 0 := mem_of_superset (ball_mem_nhds _ (by norm_num : 0<(1/2:ℝ))) (centeredFace_inner ha)
  have hg := face_gauge_pos ha hx
  change faceProjection (centeredFace a) 0 (x-a) ∈ e ⁻¹' frontier (centeredFace 0)
  rw [e.preimage_frontier,he]
  exact faceProjection_mem_frontier (convex_centeredFace _) h0 hg hg.le

theorem singularFaceMap_fixes_frontier {d} {a x : E d} (ha : ‖a‖ ≤ 1/2)
    (hx : x ∈ frontier (centeredFace (0:E d))) : singularFaceMap a x = x := by
  let e := Homeomorph.addLeft a
  have he : e ⁻¹' centeredFace (0:E d) = centeredFace a := by
    ext v; simp [e,centeredFace,add_comm]
  have hy : x-a ∈ frontier (centeredFace a) := by
    rw [←he,←e.preimage_frontier]
    change a+(x-a) ∈ frontier (centeredFace (0:E d))
    rwa [show a+(x-a) = x by abel]
  have h0 : centeredFace a ∈ 𝓝 0 := mem_of_superset (ball_mem_nhds _ (by norm_num : 0<(1/2:ℝ))) (centeredFace_inner ha)
  rw [singularFaceMap,faceProjection_boundary (convex_centeredFace _) h0 zero_le_one hy]
  abel

theorem faceMapSeq_error {d} {a : E d} (ha : ‖a‖ ≤ 1/2) (n : ℕ) (x : E d) :
    dist (faceMapSeq a n x) (a + faceProjection (centeredFace a) (faceScale n) (x-a)) ≤
      (1 + 2*(2*(d:ℝ)+1)) * faceScale n := by
  simp only [faceMapSeq,smoothFaceMap,dist_add_left]
  apply (mollifyMap_error (faceMollifier d n) (faceProjection_lip ha (faceScale_pos n)) (x-a)).trans
  change ((↑((1 + (2*(d:ℝ≥0)+1) / (1/2)) / faceScale n) : ℝ) * (faceScale n:ℝ)^2) ≤ _
  push_cast
  have hs : (0:ℝ) < faceScale n := faceScale_pos n
  field_simp
  nlinarith

theorem faceMapSeq_tendsto {d} {a x : E d} (ha : ‖a‖ ≤ 1/2) (hx : x ≠ a) :
    Tendsto (fun n => faceMapSeq a n x) atTop (𝓝 (singularFaceMap a x)) := by
  let G := gauge (centeredFace a) (x-a)
  have hG : 0 < G := face_gauge_pos ha hx
  have hev := faceScale_tendsto_zero.eventually (gt_mem_nhds hG)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (g := fun n => (1 + 2*(2*(d:ℝ)+1)) * faceScale n)
  · filter_upwards [hev] with n hn
    have hP : faceProjection (centeredFace a) 0 (x-a) =
        faceProjection (centeredFace a) (faceScale n) (x-a) := by
      change (max G 0)⁻¹ • _ = (max G (faceScale n : ℝ))⁻¹ • _
      rw [max_eq_left hG.le,max_eq_left hn.le]
    simpa only [singularFaceMap,hP] using faceMapSeq_error ha n x
  · simpa using faceScale_tendsto_zero.const_mul (1 + 2*(2*(d:ℝ)+1))

theorem faceMapSeq_tendsto_all {d} {a : E d} (ha : ‖a‖ ≤ 1/2) (x : E d) :
    Tendsto (fun n => faceMapSeq a n x) atTop (𝓝 (singularFaceMap a x)) := by
  by_cases hx : x = a
  · subst x
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg)
      (g := fun n => (1 + 2*(2*(d:ℝ)+1)) * faceScale n)
    · intro n
      simpa [singularFaceMap,faceProjection] using faceMapSeq_error ha n a
    · simpa using faceScale_tendsto_zero.const_mul (1 + 2*(2*(d:ℝ)+1))
  · exact faceMapSeq_tendsto ha hx

end FIFN.Euclidean
