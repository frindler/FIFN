module

public import FIFN.Proofs.Young.Levels
public import FIFN.Proofs.Young.Graph

/-! # Anchors for occupied dyadic faces

Choose one surviving original face over each occupied coarse face. Its
lower corner is in the original coordinates. Rounding the centre of a
ball in exactly the same way as these corners gives a count at one mesh
with no enlargement of the radius in mesh units.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p n : ℕ}

/-- Fix the source once for each occupied face. The fallback value outside
the support is unused. -/
def anchorFace (b : Fin d → ℤ) (T : Chain d p (ZMod 2)) (n : ℕ) (P : Cube d p) :=
  if hp : P ∈ (dyadicLevel b T n).support then (exists_level_source hp).choose else P

def anchor (b : Fin d → ℤ) (T : Chain d p (ZMod 2)) (n : ℕ) (P : Cube d p) :=
  (anchorFace b T n P).base

variable {b : Fin d → ℤ} {T : Chain d p (ZMod 2)} {P : Cube d p}

theorem anchorFace_spec (hp : P ∈ (dyadicLevel b T n).support) :
    anchorFace b T n P ∈ T.support ∧
    live (fun _ : Fin n => fun _ => false) (moveCube (-b) (anchorFace b T n P)) ∧
    target (fun _ : Fin n => fun _ => false) (moveCube (-b) (anchorFace b T n P)) = P := by
  rw [anchorFace, dite_eq_left hp]
  exact (exists_level_source hp).choose_spec

theorem anchor_index (hp : P ∈ (dyadicLevel b T n).support) (a : Fin d) :
    idx (fun _ : Fin n => fun _ => false) a (-b a + anchor b T n P a) = P.base a :=
  congrArg (fun Q => Q.base a) (anchorFace_spec hp).2.2

/-- In physical coordinates the anchor belongs to the half-open mesh
box based at the lower corner of the coarse face. -/
theorem anchor_interval (hp : P ∈ (dyadicLevel b T n).support) (a : Fin d) :
    b a + ↑(2^n : ℕ) * P.base a ≤ anchor b T n P a ∧
    anchor b T n P a < b a + ↑(2^n : ℕ) * P.base a + ↑(2^n : ℕ) := by
  push_cast
  have := (idx_zero_eq ..).mp (anchor_index hp a)
  omega

theorem anchor_dist (hp : P ∈ (dyadicLevel b T n).support) :
    gridDist (anchor b T n P) (fun a => b a + ↑(2^n : ℕ) * P.base a) < 2^n := by
  have h : 0 < (2:ℕ)^n := by positivity
  suffices gridDist (anchor b T n P) (fun a => b a + ↑(2^n : ℕ) * P.base a) ≤ 2^n - 1 by omega
  apply gridDist_le_iff.mpr
  apply mem_latticeBox.mpr
  intro a
  have := anchor_interval hp a
  omega

/-- Every closed unit tile of the coarse face, including its upper
endpoints, is within one mesh of the anchor in the original coordinates. -/
theorem anchor_tile (hp : P ∈ (dyadicLevel b T n).support) (t : Fin p → Fin (2^n)) :
    entryRadius (anchor b T n P) (moveCube b (tile (2^n) P t)) ≤ 2^n := by
  apply (entryRadius_le_iff ..).mpr
  simp only [moveCube]
  constructor
  · intro a
    have := anchor_interval hp a
    by_cases ha : a ∈ activeAxes P
    · obtain ⟨i,rfl⟩ := axis_index P ha
      rw [tile_on_axis]
      omega
    · rw [tile_off_axis P t a ha]
      omega
  · intro i
    have := anchor_interval hp (P.dir i)
    change b (P.dir i) + (tile (2^n) P t).base (P.dir i) + 1 - anchor b T n P (P.dir i) ≤ _
    rw [tile_on_axis]
    omega

/-- Count faces, so repeated anchors count with their full multiplicity.
For any radius at most L mesh lengths the bound is (2L+1)^d d^p,
independent of the level and the chain. -/
theorem anchor_count (b : Fin d → ℤ) (T : Chain d p (ZMod 2)) (n : ℕ)
    (x : Fin d → ℤ) {r L : ℕ} (hr : r ≤ L * 2^n) :
    ((dyadicLevel b T n).support.filter
      (fun P => nearVertex x r (anchor b T n P))).card ≤ boxCount d p L := by
  apply card_le_boxCount (x := fun a => idx (fun _ : Fin n => fun _ => false) a (-b a + x a))
  intro P hp a
  obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
  rw [← anchor_index hp a]
  apply idx_near
  have := hn a
  have h : (r:ℤ) ≤ (L:ℤ) * 2^n := by exact_mod_cast hr
  omega

/-- At a single vertex only the direction can vary. This is the
radius-zero case of the same count. -/
theorem anchor_multiplicity (b : Fin d → ℤ) (T : Chain d p (ZMod 2)) (n : ℕ)
    (x : Fin d → ℤ) :
    ((dyadicLevel b T n).support.filter (fun P => anchor b T n P = x)).card ≤ d^p := by
  have hz (y : Fin d → ℤ) : nearVertex x 0 y ↔ y = x := by
    unfold nearVertex
    rw [← mem_latticeBox, latticeBox_zero, Finset.mem_singleton]
  simpa [boxCount,hz] using anchor_count b T n x (show 0 ≤ 0 * 2^n from Nat.zero_le _)

variable {k R : ℕ} {A D : Chain d (k+1) (ZMod 2)} {ε : ℝ} {F : Cube d (k+1)}

/-- Every anchor is an original corner in the stopping box. -/
theorem Stop.anchor_mem (hs : Stop A ε b R D) (hf : F ∈ (dyadicLevel b D n).support) :
    anchor b D n F ∈ cornerSet A D ∧
    ∀ a, b a ≤ anchor b D n F a ∧ anchor b D n F a ≤ b a + R := by
  have h := (anchorFace_spec hf).1
  exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem Cube.base h), (hs.contained _ h).1⟩

/-- Apply (G) at exactly the anchor and mesh of an occupied face. Both
the centre and the scale hypotheses follow from occupancy. -/
theorem Stop.anchor_graph (hs : Stop A ε b R D) (ha : boundary A = 0)
    (he : ε ≤ patchThreshold d k) (hf : F ∈ (dyadicLevel b D n).support) :
    ∃ (J : Fin (k+1) ↪o Fin d) (g : (Fin (k+1) → ℤ) → Height J),
      GridLipschitz (graphLip d k) g ∧
      graphLower d k * ((2:ℝ)^n)^(k+1) ≤
        ((graphPatch (cornerSet A D) (anchor b D n F) (2^n) J g).card : ℝ) := by
  obtain ⟨J,g,hl,hc,_⟩ := hs.graph_estimate ha he (hs.anchor_mem hf).1
    (show 1 ≤ 2^n from Nat.one_le_pow _ _ (by decide)) (hs.contained.mesh_le hf)
  exact ⟨J,g,hl,by simpa using hc⟩

end FIFN.Young
