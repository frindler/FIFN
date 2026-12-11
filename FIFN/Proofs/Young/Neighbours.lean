module

public import FIFN.Proofs.Young.Charge

/-! # Where a change of graph label can charge a corner

Order the ends by their labels. Charge the earlier patch at corners within
half a mesh of the later end. Every such corner sees the earlier patch at
a distance comparable to either mesh. This comparison uses just one
witness from the earlier patch and the failed test at the later end.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p k R : ℕ} {b : Fin d → ℤ}

def pairMesh (e : LevelFace d p × LevelFace d p) := max (faceMesh e.1) (faceMesh e.2)

/-- The same relation includes neighbours at one level and across one
dyadic step. Occupancy is imposed when forming the finite family. -/
structure Neighbours (b : Fin d → ℤ) (D : Chain d p (ZMod 2))
    (i j : LevelFace d p) : Prop where
  left : faceMesh i ≤ 2 * faceMesh j
  right : faceMesh j ≤ 2 * faceMesh i
  close : gridDist (faceAnchor b D i) (faceAnchor b D j) ≤ 100 * max (faceMesh i) (faceMesh j)

theorem Neighbours.symm {D : Chain d p (ZMod 2)} {i j : LevelFace d p}
    (h : Neighbours b D i j) : Neighbours b D j i :=
  ⟨h.right,h.left,by rw [gridDist_comm, max_comm]; exact h.close⟩

namespace GraphLabels

variable {A D : Chain d (k+1) (ZMod 2)} (L : GraphLabels A D b R)
  {i j : LevelFace d (k+1)} {e : LevelFace d (k+1) × LevelFace d (k+1)} {z : Fin d → ℤ}

/-- Count both orders, so later applications can distinguish the two ends. -/
def changes :=
  ((levelFaces b D R) ×ˢ (levelFaces b D R)).filter fun e =>
    Neighbours b D e.1 e.2 ∧ L.assign e.1 ≠ L.assign e.2

theorem mem_changes : e ∈ L.changes ↔
    e.1 ∈ levelFaces b D R ∧ e.2 ∈ levelFaces b D R ∧
    Neighbours b D e.1 e.2 ∧ L.assign e.1 ≠ L.assign e.2 := by
  rw [changes, Finset.mem_filter, Finset.mem_product, and_assoc]

theorem swap_mem_changes (h : e ∈ L.changes) : e.swap ∈ L.changes := by
  obtain ⟨hi,hj,hn,he⟩ := L.mem_changes.mp h
  exact L.mem_changes.mpr ⟨hj,hi,hn.symm,he.symm⟩

/-- Put the end with the earlier *label* first, independently of which
face has larger mesh. -/
def ordered (e : LevelFace d (k+1) × LevelFace d (k+1)) :=
  if faceKey (L.assign e.1) < faceKey (L.assign e.2) then e else e.swap

theorem ordered_spec (h : e ∈ L.changes) :
    let q := L.ordered e
    (q = e ∨ q = e.swap) ∧ q ∈ L.changes ∧ faceKey (L.assign q.1) < faceKey (L.assign q.2) := by
  have ne := faceKey_injective.ne (L.mem_changes.mp h).2.2.2
  unfold ordered
  split
  next he => exact ⟨.inl rfl,h,he⟩
  next he => exact ⟨.inr rfl,L.swap_mem_changes h,(lt_or_gt_of_ne ne).resolve_left he⟩

def chargeLabel (e : LevelFace d (k+1) × LevelFace d (k+1)) := L.assign (L.ordered e).1

def chargeSites (e : LevelFace d (k+1) × LevelFace d (k+1)) :=
  let j := (L.ordered e).2
  cornerBall (cornerSet A D) (faceAnchor b D j) (faceMesh j / 2)

theorem chargeLabel_mem (h : e ∈ L.changes) : L.chargeLabel e ∈ L.created :=
  L.assigned (L.mem_changes.mp (L.ordered_spec h).2.1).1

theorem charge_size {ε : ℝ} (hs : Stop A ε b R D) (ha : boundary A = 0)
    (he : ε ≤ patchThreshold d k) (h : e ∈ L.changes) :
    graphLower d k * (pairMesh e : ℝ)^(k+1) ≤
      (4:ℝ)^(k+1) * ((L.chargeSites e).card : ℝ) := by
  obtain ⟨ho,hq,_⟩ := L.ordered_spec h
  obtain ⟨_,hj,hn,_⟩ := L.mem_changes.mp hq
  apply hs.half_mesh_lower ha he hj
  have ht : pairMesh e = pairMesh (L.ordered e) := by
    rcases ho with h' | h' <;> rw [h']
    exact max_comm _ _
  rw [ht]
  exact max_le hn.left (by omega)

/-- Conditions on either endpoint when z receives a charge for label i.
The two patch bounds avoid choosing a nearest point or defining distance
to an empty set. -/
structure Endpoint (i : LevelFace d (k+1)) (z : Fin d → ℤ) (a : LevelFace d (k+1)) : Prop where
  occupied : a ∈ levelFaces b D R
  near : gridDist z (faceAnchor b D a) ≤ 201 * faceMesh a
  lower : ∀ w ∈ L.patch i, faceMesh a < 4 * gridDist z w
  upper : ∃ w ∈ L.patch i, gridDist z w ≤ 203 * faceMesh a

private theorem ordered_geometry (hi : i ∈ levelFaces b D R) (hj : j ∈ levelFaces b D R)
    (hn : Neighbours b D i j) (he : faceKey (L.assign i) < faceKey (L.assign j))
    (hz : gridDist (faceAnchor b D j) z ≤ faceMesh j / 2) :
    gridDist (faceAnchor b D (L.assign i)) z ≤ 2^8 * faceMesh (L.assign i) ∧
    ∀ a, a = i ∨ a = j → L.Endpoint (L.assign i) z a := by
  obtain ⟨hij,hji,hd⟩ := hn
  obtain ⟨w,hw,hiw⟩ := L.hit hi
  have hzi := gridDist_triangle (faceAnchor b D i) (faceAnchor b D j) z
  rw [gridDist_comm (faceAnchor b D i) z] at hzi
  have hzw := gridDist_triangle z (faceAnchor b D i) w
  constructor
  · have hr := L.mesh_le hi
    have hw' := (L.mem_patch.mp hw).2.1
    apply (gridDist_triangle _ w z).trans
    rw [gridDist_comm w]
    omega
  · have far (y) (hy : y ∈ L.patch (L.assign i)) :
        faceMesh j < 2 * gridDist z y := by
      have hmiss := L.miss (L.assigned hi) hj he hy
      have := gridDist_triangle (faceAnchor b D j) z y
      omega
    rintro a (rfl | rfl)
    · refine ⟨hi,by omega,?_,w,hw,by omega⟩
      intro y hy
      have := far y hy
      omega
    · refine ⟨hj,by rw [gridDist_comm]; omega,?_,w,hw,by omega⟩
      intro y hy
      have := far y hy
      omega

/-- The whole charge stays in a fixed enlargement of the earlier ball.
The factor 256 is a convenient dyadic upper bound for 203. -/
theorem charge_geometry (h : e ∈ L.changes) (hz : z ∈ L.chargeSites e) :
    let i := L.chargeLabel e
    z ∈ cornerBall (cornerSet A D) (faceAnchor b D i) (2^8 * faceMesh i) ∧
    ∀ a, a = e.1 ∨ a = e.2 → L.Endpoint i z a := by
  obtain ⟨ho,hq,he⟩ := L.ordered_spec h
  obtain ⟨hi,hj,hn,_⟩ := L.mem_changes.mp hq
  obtain ⟨hs,hd⟩ := mem_cornerBall.mp hz
  obtain ⟨hb,ends⟩ := L.ordered_geometry hi hj hn he hd
  refine ⟨mem_cornerBall.mpr ⟨hs,hb⟩, fun a ha => ends a ?_⟩
  rcases ho with eq | eq <;> rw [eq]
  · exact ha
  · exact ha.symm

end GraphLabels
end FIFN.Young
