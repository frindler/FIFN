module

public import FIFN.Proofs.Young.GraphSweep
public import FIFN.Proofs.Young.BaseProjection

/-! # A cubical chain map onto a lattice graph

The full push kills transverse cubes. Applied to the boundary of a
transverse prism it therefore identifies its two ends. This factors
the push through the base. The section sends vertices to the prescribed
graph and is a right inverse of coordinate projection in every degree.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young.LatticeGraph

variable {d k p : ℕ} (g : LatticeGraph d k) {G F : Type*} [AddCommGroup G] [AddCommGroup F]

/-- Start at height zero. The factorisation below proves that any
other starting height would give the same map on a parallel cube. -/
def graphMap : Chain (k+1) p G →+ Chain d p G :=
  (g.pushAlong g.order).comp (baseInclude g.dir)

theorem boundary_graphMap (T : Chain (k+1) (p+1) G) :
    boundary (g.graphMap T) = g.graphMap (boundary T) := by
  simp only [graphMap, AddMonoidHom.comp_apply, boundary_pushAlong, boundary_baseInclude]

theorem mapCoeff_graphMap (φ : G →+ F) (T : Chain (k+1) p G) :
    mapCoeff φ (g.graphMap T) = g.graphMap (mapCoeff φ T) := by
  simp only [graphMap, AddMonoidHom.comp_apply, mapCoeff_pushAlong, mapCoeff_baseInclude]

theorem graphMap_project (T : Chain d p G) :
    g.graphMap (baseProject g.dir T) = g.pushAlong g.order T := by
  have kill {q} (Q : Cube d q) (a) (ha : a ∉ axes g.dir) (hq : a ∈ activeAxes Q) (x : G) :
      g.pushAlong g.order (Finsupp.single Q x) = 0 :=
    g.pushAlong_kills _ (g.mem_order ⟨a,ha⟩) Q hq x
  apply factor_baseProject g.dir (g.pushAlong g.order) kill _ T
  apply same_of_slide
  intro a ha n Q x
  exact slide_fixed_of_kills a (fun {_} => g.pushAlong g.order)
    (fun {_} => g.boundary_pushAlong g.order) (fun {_} P => kill P a ha) Q n x

/-- The same signed identity works integrally and after coefficient reduction. -/
theorem graphHomotopy_identity (T : Chain d (p+1) G) :
    boundary (g.graphHomotopy T) + g.graphHomotopy (boundary T) =
      T - g.graphMap (baseProject g.dir T) := by
  rw [graphMap_project]
  exact g.sweepAlong_identity _ T

theorem graphHomotopy_vertices (T : Chain d 0 G) :
    boundary (g.graphHomotopy T) = T - g.graphMap (baseProject g.dir T) := by
  rw [graphMap_project]
  exact g.sweepAlong_vertices _ T

theorem project_graphHomotopy (T : Chain d p G) : baseProject g.dir (g.graphHomotopy T) = 0 := by
  unfold graphHomotopy
  generalize g.order = s
  induction s generalizing T with
  | nil => simp [sweepAlong]
  | cons a s ih =>
    rw [sweepAlong, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add, ih, add_zero]
    apply map_zero_of_singles
    exact fun _ h => baseProject_transverse g.dir a.property (vertical_active _ _ h) _

theorem project_graphMap (T : Chain (k+1) p G) : baseProject g.dir (g.graphMap T) = T := by
  let U := baseInclude g.dir T
  have h : baseProject g.dir (U - g.graphMap (baseProject g.dir U)) = 0 := by
    cases p with
    | zero => rw [← graphHomotopy_vertices, ← boundary_baseProject, project_graphHomotopy]; simp [boundary]
    | succ p =>
      rw [← graphHomotopy_identity, map_add, ← boundary_baseProject, project_graphHomotopy,
        project_graphHomotopy]
      simp [boundary]
  rw [map_sub, show baseProject g.dir U = T from baseProject_include _ _] at h
  exact (sub_eq_zero.mp h).symm

private theorem push_vertex (s : List g.Normal) (Q : Cube d 0) (x : G) :
    ∃ P : Cube d 0, g.pushAlong s (Finsupp.single Q x) = Finsupp.single P x ∧
      (∀ j, P.base (g.dir j) = Q.base (g.dir j)) ∧
      ∀ c : g.Normal, P.base c = if c ∈ s then g.targetHeight c Q.base else Q.base c := by
  induction s generalizing Q with
  | nil => exact ⟨Q,rfl,fun _ => rfl,by simp⟩
  | cons a s ih =>
    rw [pushAlong, AddMonoidHom.comp_apply, reset_vertex a.val (g.targetHeight a) (g.target_shift a a)]
    obtain ⟨P,hp,hb,ht⟩ := ih (slide Q a (g.targetHeight a Q.base - Q.base a))
    refine ⟨P,hp,fun j => (hb j).trans ?_,fun c => (ht c).trans ?_⟩
    · have ne : a.val ≠ g.dir j := fun h => a.property (h ▸ mem_axes g.dir j)
      simp [slide, withBase, shiftVertex, ne]
    · simp only [slide, withBase, g.target_shift c a, List.mem_cons]
      by_cases e : c = a
      · subst c
        simp [shiftVertex]
      · simp [shiftVertex, e, show a.val ≠ c.val from fun h => e (Subtype.ext h.symm)]

/-- On a base vertex the section is exactly the prescribed graph. -/
theorem graphMap_vertex (Q : Cube (k+1) 0) (x : G) :
    ∃ P : Cube d 0, g.graphMap (Finsupp.single Q x) = Finsupp.single P x ∧
      (∀ j, P.base (g.dir j) = Q.base j) ∧ OnGraph g.dir g.height P.base := by
  rw [graphMap, AddMonoidHom.comp_apply, baseInclude_single]
  obtain ⟨P,hp,hb,ht⟩ := g.push_vertex g.order (includeCube g.dir Q) x
  refine ⟨P,hp,fun j => (hb j).trans (includeCube_base g.dir Q j),?_⟩
  funext c
  rw [ht c, ite_eq_left (g.mem_order c)]
  simp only [targetHeight,hb]

end FIFN.Young.LatticeGraph
