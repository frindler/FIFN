module

public import FIFN.Proofs.Young.Closing
public import FIFN.Proofs.Young.PrismLocal

/-! # A changed neighbour behind each correction face

The same correction face occurs under another label. Trace each copy
through the local formula. The two sources lie on the current grid or
the next, and both anchors are near the lower corner of the correction.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young.GraphLabels

variable {d k R : ℕ} {A D : Chain d (k+1) (ZMod 2)} {b : Fin d → ℤ}
  (L : GraphLabels A D b R) {i : LevelFace d (k+1)} {n : ℕ} {Q : Cube d (k+1)}

/-- Lower corner of a source from level n or n+1, in units of mesh 2^n. -/
def sourceBase (n : ℕ) (a : LevelFace d (k+1)) (j : Fin d) : ℤ :=
  if a.1 = n then a.2.base j else 2 * a.2.base j

private structure Source (i : LevelFace d (k+1)) (n : ℕ) (Q : Cube d (k+1))
    (a : LevelFace d (k+1)) : Prop where
  mem : a ∈ levelFaces b D R
  label : L.assign a = i
  level : a.1 = n ∨ a.1 = n+1
  near : nearVertex (sourceBase n a) 2 Q.base

private theorem exists_source (hd : fits b R D) (hq : Q ∈ (L.groupCorrection i n).support) :
    ∃ a, L.Source i n Q a := by
  rw [groupCorrection] at hq
  rcases Finset.mem_union.mp (Finsupp.support_add hq) with h | h
  · obtain ⟨F,hf,hq⟩ := exists_incident_of_boundary _ (Finsupp.mem_support_iff.mp h)
    obtain ⟨P,hp,near⟩ := dyadicHomotopy_source hf
    obtain ⟨hp,eq⟩ := L.mem_groupLevel.mp hp
    refine ⟨(n,P),hd.mem_levelFaces.mpr hp,eq,.inl rfl,?_⟩
    obtain ⟨⟨u,t⟩,_,rfl⟩ := Finset.mem_image.mp hq
    intro j
    have := near j
    simp only [sourceBase, ite_true, Cube.face, Nat.cast_ofNat]
    split <;> omega
  rcases Finset.mem_union.mp (Finsupp.support_sub h) with h | h
  · rw [Finsupp.mem_support_iff, subdivide_two_coeff] at h
    split at h
    · obtain ⟨hp,eq⟩ := L.mem_groupLevel.mp (Finsupp.mem_support_iff.mpr h)
      refine ⟨(n+1,ancestor Q),hd.mem_levelFaces.mpr hp,eq,.inr rfl,?_⟩
      intro j
      simp [sourceBase, ancestor, withBase]
      omega
    · exact (h rfl).elim
  · obtain ⟨hp,eq⟩ := L.mem_groupLevel.mp h
    exact ⟨(n,Q),hd.mem_levelFaces.mpr hp,eq,.inl rfl,by simp [nearVertex,sourceBase]⟩

variable {L} {a : LevelFace d (k+1)}

private theorem Source.mesh (h : L.Source i n Q a) :
    2^n ≤ faceMesh a ∧ faceMesh a ≤ 2 * 2^n := by
  unfold faceMesh
  rcases h.level with e | e
  · rw [e]
    omega
  · rw [e, pow_succ']
    omega

private theorem Source.anchor_near (hd : fits b R D) (h : L.Source i n Q a) :
    gridDist (faceAnchor b D a) (fun j => b j + ↑(2^n : ℕ) * Q.base j) ≤ 4 * 2^n := by
  apply gridDist_le_iff.mpr
  apply mem_latticeBox.mpr
  intro j
  obtain ⟨lo,hi⟩ := h.near j
  have hl := mul_le_mul_of_nonneg_left lo (show 0 ≤ (↑(2^n : ℕ) : ℤ) by positivity)
  have hu := mul_le_mul_of_nonneg_left hi (show 0 ≤ (↑(2^n : ℕ) : ℤ) by positivity)
  have ha := anchor_interval (hd.mem_levelFaces.mp h.mem) j
  unfold faceAnchor
  rcases h.level with e | e <;>
    simp only [sourceBase, e, pow_succ' (2:ℕ), Nat.cast_mul, Nat.cast_ofNat, Nat.add_one_ne_self,
      ↓reduceIte, mul_sub, mul_assoc, mul_left_comm (↑(2^n : ℕ) : ℤ) 2] at hl hu ha ⊢ <;> omega

variable (L)

/-- One changed source of the right label suffices for counting. -/
theorem correction_source (hd : fits b R D) (hc : boundary D = 0) (hi : i ∈ L.created)
    (hq : Q ∈ (L.groupCorrection i n).support) :
    ∃ a ∈ L.changedFaces, L.assign a = i ∧ (a.1 = n ∨ a.1 = n+1) ∧
      nearVertex (sourceBase n a) 2 Q.base := by
  obtain ⟨a,ha⟩ := L.exists_source hd hq
  obtain ⟨j,_,ne,hj⟩ := L.other_label hd hc hi hq
  obtain ⟨c,hc⟩ := L.exists_source hd hj
  refine ⟨a,L.mem_changedFaces.mpr ⟨c,L.mem_changes.mpr
    ⟨ha.mem,hc.mem,?_,by rw [ha.label,hc.label]; exact ne.symm⟩⟩,ha.label,ha.level,ha.near⟩
  change Neighbours b D a c
  have := ha.mesh
  have := hc.mesh
  refine ⟨by omega,by omega,?_⟩
  apply (gridDist_triangle _ (fun j => b j + ↑(2^n : ℕ) * Q.base j) _).trans
  rw [gridDist_comm _ (faceAnchor b D c)]
  have := ha.anchor_near hd
  have := hc.anchor_near hd
  omega

/-- For an original group face the anchor costs at most one mesh
and the hit on the patch costs at most one more. -/
theorem groupLevel_near_patch (hd : fits b R D) (hq : Q ∈ (L.groupLevel i n).support) :
    ∃ z ∈ L.patch i, gridDist (fun j => b j + ↑(2^n : ℕ) * Q.base j) z ≤ 2 * 2^n := by
  obtain ⟨hp,rfl⟩ := L.mem_groupLevel.mp hq
  obtain ⟨z,hz,near⟩ := L.hit ((hd.mem_levelFaces (i := (n,Q))).mpr hp)
  refine ⟨z,hz,(gridDist_triangle _ (anchor b D n Q) _).trans ?_⟩
  rw [gridDist_comm _ (anchor b D n Q)]
  change gridDist (anchor b D n Q) z ≤ 2^n at near
  have := anchor_dist hp
  omega

/-- The physical lower corner is within six meshes of the assigned
graph patch, even when the correction came from the next grid. -/
theorem correction_near_patch (hd : fits b R D) (hq : Q ∈ (L.groupCorrection i n).support) :
    ∃ z ∈ L.patch i, gridDist (fun j => b j + ↑(2^n : ℕ) * Q.base j) z ≤ 6 * 2^n := by
  obtain ⟨a,h⟩ := L.exists_source hd hq
  obtain ⟨z,hz,near⟩ := L.hit h.mem
  refine ⟨z,h.label ▸ hz,(gridDist_triangle _ (faceAnchor b D a) _).trans ?_⟩
  rw [gridDist_comm _ (faceAnchor b D a)]
  have := h.mesh
  have := h.anchor_near hd
  omega

end FIFN.Young.GraphLabels
