module

public import FIFN.Proofs.Young.FaceOrder
public import FIFN.Proofs.Young.Greedy

/-! # Assign graph patches in decreasing mesh order

A label is the occupied face that first requested its graph. Give it to
all remaining faces whose own mesh balls meet its patch. The resulting
assignment remembers every failed test against an earlier label.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d k : ℕ}

/-- The base direction and the global integer height function travel
together. All graphs have the same dimensional Lipschitz bound. -/
structure LatticeGraph (d k : ℕ) where
  dir : Fin (k+1) ↪o Fin d
  height : (Fin (k+1) → ℤ) → Height dir
  bound : GridLipschitz (graphLip d k) height

def LatticeGraph.patch (G : LatticeGraph d k) (A D : Chain d (k+1) (ZMod 2))
    (b : Fin d → ℤ) (i : LevelFace d (k+1)) :=
  graphPatch (cornerSet A D) (faceAnchor b D i) (faceMesh i) G.dir G.height

variable {A D : Chain d (k+1) (ZMod 2)} {b : Fin d → ℤ} {R : ℕ} {ε : ℝ}
  {i j : LevelFace d (k+1)} {z : Fin d → ℤ}

theorem nearVertex_iff_gridDist {x z : Fin d → ℤ} {r : ℕ} :
    nearVertex x r z ↔ gridDist x z ≤ r :=
  mem_latticeBox.symm.trans gridDist_le_iff.symm

theorem LatticeGraph.mem_patch {G : LatticeGraph d k} :
    z ∈ G.patch A D b i ↔ z ∈ cornerSet A D ∧
      gridDist (faceAnchor b D i) z ≤ faceMesh i ∧ OnGraph G.dir G.height z := by
  rw [patch, graphPatch, Finset.mem_filter, Finset.mem_filter, and_assoc, nearVertex_iff_gridDist]

/-- Prepare a candidate graph at each occupied face. Only the candidates
whose faces label themselves are used. -/
structure GraphLabels (A D : Chain d (k+1) (ZMod 2)) (b : Fin d → ℤ) (R : ℕ) where
  graph : LevelFace d (k+1) → LatticeGraph d k
  assign : LevelFace d (k+1) → LevelFace d (k+1)
  large : ∀ i ∈ levelFaces b D R, graphLower d k * (faceMesh i : ℝ)^(k+1) ≤
    (((graph i).patch A D b i).card : ℝ)
  rule : Greedy (levelFaces b D R) faceKey
    (fun i j => ∃ z ∈ (graph i).patch A D b i, gridDist (faceAnchor b D j) z ≤ faceMesh j) assign

theorem Stop.exists_graph_labels (hs : Stop A ε b R D) (ha : boundary A = 0)
    (he : ε ≤ patchThreshold d k) : Nonempty (GraphLabels A D b R) := by
  have candidates (i : LevelFace d (k+1)) :
      ∃ G : LatticeGraph d k, i ∈ levelFaces b D R →
        graphLower d k * (faceMesh i : ℝ)^(k+1) ≤ ((G.patch A D b i).card : ℝ) := by
    by_cases hi : i ∈ levelFaces b D R
    · obtain ⟨J,g,hl,hc⟩ := hs.anchor_graph ha he (hs.contained.mem_levelFaces.mp hi)
      exact ⟨⟨J,g,hl⟩, fun _ => by simpa [LatticeGraph.patch,faceMesh,faceAnchor] using hc⟩
    · -- Off the occupied family the graph is immaterial.
      refine ⟨⟨i.2.dir, fun _ _ => 0, ?_⟩, fun h => (hi h).elim⟩
      intro x y a
      simp only [sub_self, abs_zero]
      positivity
  choose G hG using candidates
  let covers (i j : LevelFace d (k+1)) :=
    ∃ z ∈ (G i).patch A D b i, gridDist (faceAnchor b D j) z ≤ faceMesh j
  have self (i) (hi : i ∈ levelFaces b D R) : covers i i := by
    have hp := graphLower_pos d k
    have hc : 0 < (((G i).patch A D b i).card : ℝ) :=
      lt_of_lt_of_le (by unfold faceMesh; positivity) (hG i hi)
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hc)
    exact ⟨z,hz,(LatticeGraph.mem_patch.mp hz).2.1⟩
  obtain ⟨f,hf⟩ := exists_greedy _ faceKey covers self
  exact ⟨⟨G,f,hG,hf⟩⟩

namespace GraphLabels

variable (L : GraphLabels A D b R)

/-- Exactly the faces that create labels, one per label. -/
def created := (levelFaces b D R).filter fun i => L.assign i = i

def patch (i : LevelFace d (k+1)) := (L.graph i).patch A D b i

theorem mem_created : i ∈ L.created ↔ i ∈ levelFaces b D R ∧ L.assign i = i :=
  Finset.mem_filter

theorem mem_patch : z ∈ L.patch i ↔ z ∈ cornerSet A D ∧
    gridDist (faceAnchor b D i) z ≤ faceMesh i ∧ OnGraph (L.graph i).dir (L.graph i).height z :=
  LatticeGraph.mem_patch

theorem assigned (hj : j ∈ levelFaces b D R) : L.assign j ∈ L.created :=
  Finset.mem_filter.mpr ⟨L.rule.mem j hj,L.rule.fixed j hj⟩

/-- Summing over created labels counts every label used by an occupied
face exactly once. -/
theorem created_eq_image : L.created = (levelFaces b D R).image L.assign := by
  ext i
  constructor
  · intro hi
    obtain ⟨hi,he⟩ := L.mem_created.mp hi
    exact Finset.mem_image.mpr ⟨i,hi,he⟩
  · intro hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact L.assigned hj

theorem mesh_le (hj : j ∈ levelFaces b D R) : faceMesh j ≤ faceMesh (L.assign j) :=
  faceKey_mesh (L.rule.earlier j hj)

/-- Each anchor is within its own mesh of its assigned patch. -/
theorem hit (hj : j ∈ levelFaces b D R) :
    ∃ z ∈ L.patch (L.assign j), gridDist (faceAnchor b D j) z ≤ faceMesh j :=
  L.rule.hit j hj

/-- The strict inequality is useful when charging changes of label. -/
theorem miss (hi : i ∈ L.created) (hj : j ∈ levelFaces b D R)
    (he : faceKey i < faceKey (L.assign j)) (hz : z ∈ L.patch i) :
    faceMesh j < gridDist (faceAnchor b D j) z := by
  obtain ⟨hi,hfix⟩ := L.mem_created.mp hi
  have hn := L.rule.miss j hj i hi (by rwa [hfix])
  rw [hfix] at hn
  exact lt_of_not_ge (fun h => hn ⟨z,hz,h⟩)

/-- Equivalently, the assigned label is the first created label that meets
the mesh ball, even if we search among all labels after the construction. -/
theorem first (hj : j ∈ levelFaces b D R) (hi : i ∈ L.created)
    (hz : z ∈ L.patch i) (hd : gridDist (faceAnchor b D j) z ≤ faceMesh j) :
    faceKey (L.assign j) ≤ faceKey i :=
  le_of_not_gt fun he => (L.miss hi hj he hz).not_ge hd

/-- A face creates its own label precisely when its mesh ball misses
every previously created patch. -/
theorem created_iff (hj : j ∈ levelFaces b D R) :
    j ∈ L.created ↔ ∀ i ∈ L.created, faceKey i < faceKey j →
      ∀ z ∈ L.patch i, faceMesh j < gridDist (faceAnchor b D j) z := by
  constructor
  · intro h i hi he z hz
    exact L.miss hi hj (by rwa [(L.mem_created.mp h).2]) hz
  · intro h
    refine L.mem_created.mpr ⟨hj,faceKey_injective ?_⟩
    obtain ⟨z,hz,hd⟩ := L.hit hj
    exact (L.rule.earlier j hj).eq_of_not_lt fun he =>
      (h _ (L.assigned hj) he z hz).not_ge hd

/-- A new label's entire ball misses all earlier patches. In particular
the patches are pairwise disjoint, even when the balls overlap. -/
theorem disjoint : (L.created : Set (LevelFace d (k+1))).PairwiseDisjoint L.patch := by
  have sep {i j} (hi : i ∈ L.created) (hj : j ∈ L.created) (he : faceKey i < faceKey j) :
      Disjoint (L.patch i) (L.patch j) := by
    have miss := (L.created_iff (L.mem_created.mp hj).1).mp hj i hi he
    exact Finset.disjoint_left.mpr fun z hzi hzj => (miss z hzi).not_ge (L.mem_patch.mp hzj).2.1
  intro i hi j hj hne
  rcases lt_or_gt_of_ne (faceKey_injective.ne hne) with h | h
  · exact sep hi hj h
  · exact (sep hj hi h).symm

end GraphLabels
end FIFN.Young
