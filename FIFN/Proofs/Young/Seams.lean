module

public import FIFN.Proofs.Young.Neighbours

/-! # Weighted estimate for neighbouring faces with different labels

For a fixed earlier label and charged corner, compare the meshes of
any two possible endpoints using the same patch point. The anchor count
then bounds both endpoints together. Sum first over corners, then over
the disjoint labels using the packing estimate.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

/-- At most eleven levels per endpoint. Squaring counts ordered pairs. -/
def changeOverlap (d k : ℕ) : ℕ := (11 * boxCount d (k+1) 201)^2

/-- Cost per unit of the earlier label's radius to the power k+1. -/
def labelChangeConstant (d k : ℕ) : ℝ :=
  4^(k+1) * (changeOverlap d k * (((2:ℝ)^d)^8 * cornerUpper d k)) / graphLower d k

def seamConstant (d k : ℕ) : ℝ := labelChangeConstant d k * packingConstant d k

theorem labelChangeConstant_nonneg (d k : ℕ) : 0 ≤ labelChangeConstant d k := by
  have hg := graphLower_pos d k
  have hc := cornerUpper_pos d k
  unfold labelChangeConstant
  positivity

variable {d k R : ℕ} {A D : Chain d (k+1) (ZMod 2)} {b : Fin d → ℤ} {ε : ℝ}

namespace GraphLabels

variable (L : GraphLabels A D b R) {i : LevelFace d (k+1)}

/-- All changes charged to one created label. -/
def changesAt (i : LevelFace d (k+1)) := L.changes.filter fun e => L.chargeLabel e = i

/-- Compare directly through the witness for the second endpoint. -/
theorem Endpoint.comparable {L : GraphLabels A D b R} {z : Fin d → ℤ}
    {a c : LevelFace d (k+1)} (ha : L.Endpoint i z a) (hc : L.Endpoint i z c) :
    faceMesh a ≤ 2^10 * faceMesh c := by
  obtain ⟨w,hw,hd⟩ := hc.upper
  have := ha.lower w hw
  omega

/-- Bound how many pairs can charge one corner for the same earlier label.
The two ends may occur at different levels and may share their anchors. -/
theorem charge_overlap (hd : fits b R D) (i : LevelFace d (k+1)) (z : Fin d → ℤ) :
    ((L.changesAt i).filter (fun e => z ∈ L.chargeSites e)).card ≤ changeOverlap d k := by
  let E := (L.changesAt i).filter fun e => z ∈ L.chargeSites e
  have ends (e) (he : e ∈ E) : ∀ a, a = e.1 ∨ a = e.2 → L.Endpoint i z a := by
    obtain ⟨he,hz⟩ := Finset.mem_filter.mp he
    obtain ⟨he,eq⟩ := Finset.mem_filter.mp he
    rw [← eq]
    exact (L.charge_geometry he hz).2
  have valid (a) (ha : a ∈ E.image Prod.fst ∪ E.image Prod.snd) : L.Endpoint i z a := by
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      exact ends e he _ (.inl rfl)
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      exact ends e he _ (.inr rfl)
  apply card_le_sq_of_endpoints
  exact hd.face_count (fun a ha => (valid a ha).occupied) z 10 201
    (fun a ha c hc => (valid a ha).comparable (valid c hc)) (fun a ha => (valid a ha).near)

/-- Sum the incidences with charged corners for one label. -/
private theorem count_charges (hd : fits b R D) (i : LevelFace d (k+1)) :
    (∑ e ∈ L.changesAt i, (L.chargeSites e).card) ≤ changeOverlap d k *
      (cornerBall (cornerSet A D) (faceAnchor b D i) (2^8 * faceMesh i)).card := by
  apply sum_card_le_overlap
  · intro e he z hz
    obtain ⟨he,eq⟩ := Finset.mem_filter.mp he
    rw [← eq]
    exact (L.charge_geometry he hz).1
  · exact fun z _ => L.charge_overlap hd i z

/-- The weight of the changes charged to i is controlled by its own
radius, with no factor depending on the total number of levels. -/
theorem weighted_changes_at (hs : Stop A ε b R D) (ha : boundary A = 0)
    (he : ε ≤ patchThreshold d k) (hi : i ∈ L.created) :
    (∑ e ∈ L.changesAt i, (pairMesh e : ℝ)^(k+1)) ≤
      labelChangeConstant d k * (faceMesh i : ℝ)^(k+1) := by
  have hf := hs.contained.mem_levelFaces.mp (L.mem_created.mp hi).1
  have hε := he.trans ((patchThreshold_le d k).trans (stopThreshold_le_one d k))
  have upper := hs.corner_expanded ha hε (faceAnchor b D i)
    (show 0 < faceMesh i by unfold faceMesh; positivity) (hs.contained.mesh_le hf) 8
  have hc := (Nat.cast_le (α := ℝ)).mpr (L.count_charges hs.contained i)
  rw [Nat.cast_sum, Nat.cast_mul] at hc
  rw [labelChangeConstant, div_mul_eq_mul_div, le_div_iff₀' (graphLower_pos d k), Finset.mul_sum]
  calc
    _ ≤ ∑ e ∈ L.changesAt i, (4:ℝ)^(k+1) * ((L.chargeSites e).card : ℝ) :=
      Finset.sum_le_sum fun _ h => L.charge_size hs ha he (Finset.mem_filter.mp h).1
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc ((4:ℝ)^(k+1)), mul_assoc (changeOverlap d k : ℝ)]
      exact mul_le_mul_of_nonneg_left
        (hc.trans (mul_le_mul_of_nonneg_left upper (by positivity))) (by positivity)

/-- The seam estimate. Each ordered neighbouring pair with distinct
labels contributes the larger mesh to the power of the cycle dimension. -/
theorem weighted_changes (hs : Stop A ε b R D) (ha : boundary A = 0)
    (he : ε ≤ patchThreshold d k) :
    (∑ e ∈ L.changes, (pairMesh e : ℝ)^(k+1)) ≤ seamConstant d k * (R:ℝ)^(k+1) := by
  have hε := he.trans ((patchThreshold_le d k).trans (stopThreshold_le_one d k))
  rw [← Finset.sum_fiberwise_of_maps_to (fun _ h => L.chargeLabel_mem h), seamConstant, mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (L.packing hs ha hε) (labelChangeConstant_nonneg d k))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ hi => L.weighted_changes_at hs ha he hi

/-- Faces incident to at least one change. Both orders occur in
`changes`, so projecting to the first endpoint suffices. -/
def changedFaces := L.changes.image Prod.fst

theorem mem_changedFaces {a : LevelFace d (k+1)} :
    a ∈ L.changedFaces ↔ ∃ c, (a,c) ∈ L.changes := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,he,rfl⟩ := Finset.mem_image.mp h
    exact ⟨v,he⟩
  · rintro ⟨c,h⟩
    exact Finset.mem_image_of_mem Prod.fst h

/-- For estimates made one face at a time, repeated neighbours can be
discarded without increasing the bound. -/
theorem weighted_changedFaces (hs : Stop A ε b R D) (ha : boundary A = 0)
    (he : ε ≤ patchThreshold d k) :
    (∑ a ∈ L.changedFaces, (faceMesh a : ℝ)^(k+1)) ≤ seamConstant d k * (R:ℝ)^(k+1) := by
  apply le_trans _ (L.weighted_changes hs ha he)
  apply le_trans (Finset.sum_image_le_of_nonneg (fun _ _ => by positivity))
  apply Finset.sum_le_sum
  intro e _
  exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (le_max_left _ _)) _

end GraphLabels

/-- A single assignment satisfies both the patch packing bound and
the weighted estimate for changes of label. -/
theorem Stop.labels_with_seams (hs : Stop A ε b R D) (ha : boundary A = 0)
    (he : ε ≤ patchThreshold d k) :
    ∃ L : GraphLabels A D b R,
      (∑ i ∈ L.created, (faceMesh i : ℝ)^(k+1)) ≤ packingConstant d k * (R:ℝ)^(k+1) ∧
      (∑ e ∈ L.changes, (pairMesh e : ℝ)^(k+1)) ≤ seamConstant d k * (R:ℝ)^(k+1) := by
  obtain ⟨L,hp⟩ := hs.packed_labels ha he
  exact ⟨L,hp,L.weighted_changes hs ha he⟩

end FIFN.Young
