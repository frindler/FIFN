module

public import FIFN.Proofs.Young.Labels

/-! # Packing the newly created graph patches

Count each corner at most once. Labels with centres in a ball of radius
r and meshes at most r use only corners in the doubled ball. Apply the
existing upper density estimate there, even when 2r exceeds the box side.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

def packingConstant (d k : ℕ) : ℝ := 2^d * cornerUpper d k / graphLower d k

theorem packingConstant_pos (d k : ℕ) : 0 < packingConstant d k :=
  div_pos (mul_pos (by positivity) (cornerUpper_pos d k)) (graphLower_pos d k)

variable {d k R : ℕ} {A D : Chain d (k+1) (ZMod 2)} {b : Fin d → ℤ} {ε : ℝ}

namespace GraphLabels

variable (L : GraphLabels A D b R) {I : Finset (LevelFace d (k+1))}

/-- Charge any subfamily to the distinct corners of its union. -/
theorem charge (hi : I ⊆ L.created) :
    graphLower d k * (∑ i ∈ I, (faceMesh i : ℝ)^(k+1)) ≤
      ((I.biUnion L.patch).card : ℝ) := by
  rw [Finset.card_biUnion (L.disjoint.subset hi), Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i h => L.large i (L.mem_created.mp (hi h)).1

/-- Local packing, uniform in the choice of graphs and the number of levels. -/
theorem packing_in (hs : Stop A ε b R D) (ha : boundary A = 0) (he : ε ≤ 1)
    (hi : I ⊆ L.created) (x : Fin d → ℤ) {r : ℕ} (hr : 0 < r) (hle : r ≤ R)
    (inside : ∀ i ∈ I, gridDist x (faceAnchor b D i) ≤ r ∧ faceMesh i ≤ r) :
    (∑ i ∈ I, (faceMesh i : ℝ)^(k+1)) ≤ packingConstant d k * (r:ℝ)^(k+1) := by
  have sub : I.biUnion L.patch ⊆ (cornerSet A D).filter (nearVertex x (2*r)) := by
    intro z hz
    obtain ⟨i,hiz,hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hm,hd,_⟩ := L.mem_patch.mp hz
    obtain ⟨hx,hsz⟩ := inside i hiz
    refine Finset.mem_filter.mpr ⟨hm,nearVertex_iff_gridDist.mpr ?_⟩
    exact (gridDist_triangle x (faceAnchor b D i) z).trans
      (by rw [two_mul]; exact Nat.add_le_add hx (hd.trans hsz))
  have upper := hs.corner_expanded ha he x hr hle 1
  simp only [pow_one] at upper
  rw [packingConstant, div_mul_eq_mul_div, le_div_iff₀' (graphLower_pos d k)]
  exact (L.charge hi).trans ((Nat.cast_le.mpr (Finset.card_le_card sub)).trans upper)

/-- All creation centres lie in the stopping box and all meshes are at
most its side. The sum counts one radius per newly created label. -/
theorem packing (hs : Stop A ε b R D) (ha : boundary A = 0) (he : ε ≤ 1) :
    (∑ i ∈ L.created, (faceMesh i : ℝ)^(k+1)) ≤ packingConstant d k * (R:ℝ)^(k+1) := by
  apply L.packing_in hs ha he (Finset.Subset.refl _) b hs.positive le_rfl
  intro i hi
  have hf := hs.contained.mem_levelFaces.mp (L.mem_created.mp hi).1
  refine ⟨nearVertex_iff_gridDist.mp ?_,hs.contained.mesh_le hf⟩
  intro a
  have := (hs.anchor_mem hf).2 a
  unfold faceAnchor
  omega

end GraphLabels

/-- Choose one coarse-to-fine assignment for all occupied faces, with
the dimensional packing bound for its created labels. -/
theorem Stop.packed_labels (hs : Stop A ε b R D) (ha : boundary A = 0)
    (he : ε ≤ patchThreshold d k) :
    ∃ L : GraphLabels A D b R,
      (∑ i ∈ L.created, (faceMesh i : ℝ)^(k+1)) ≤ packingConstant d k * (R:ℝ)^(k+1) := by
  obtain ⟨L⟩ := hs.exists_graph_labels ha he
  exact ⟨L,L.packing hs ha (he.trans ((patchThreshold_le d k).trans (stopThreshold_le_one d k)))⟩

end FIFN.Young
