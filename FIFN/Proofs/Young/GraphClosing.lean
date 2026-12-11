module

public import FIFN.Proofs.Cubical.CellularLifts
public import FIFN.Proofs.Young.GraphBounds

/-! # Closing a chain using one graph

Take the boundary of the graph homotopy. This gives closure in every
coefficient group. On a cycle of the base dimension, the projected cycle
vanishes in top degree, so the operator fixes the input. For the estimate
use the homotopy identity to put the boundary on the input instead.
-/

@[expose] public section
noncomputable section
namespace FIFN.Young.LatticeGraph

variable {d k : ℕ} (g : LatticeGraph d k) {G F : Type*} [AddCommGroup G] [AddCommGroup F]

def close : Chain d (k+1) G →+ Chain d (k+1) G :=
  boundaryHom.comp g.graphHomotopy

theorem close_eq (T : Chain d (k+1) G) :
    g.close T = T - g.graphMap (baseProject g.dir T) - g.graphHomotopy (boundary T) :=
  eq_sub_of_add_eq (g.graphHomotopy_identity T)

theorem boundary_close (T : Chain d (k+1) G) : boundary (g.close T) = 0 :=
  boundary_boundary (g.graphHomotopy T)

theorem close_cycle {T : Chain d (k+1) G} (h : boundary T = 0) : g.close T = T := by
  have hz := top_cycle_zero (baseProject g.dir T) (by rw [boundary_baseProject, h, map_zero])
  rw [close_eq,hz,h,map_zero,map_zero,sub_zero,sub_zero]

theorem mapCoeff_close (φ : G →+ F) (T : Chain d (k+1) G) :
    mapCoeff φ (g.close T) = g.close (mapCoeff φ T) := by
  change mapCoeff φ (boundary (g.graphHomotopy T)) = boundary (g.graphHomotopy (mapCoeff φ T))
  rw [← boundary_mapCoeff, mapCoeff_graphHomotopy]

/-- Only the boundary must be near the graph. In particular all the
interior facets of a subdivided face cancel before this estimate. -/
theorem l1_close_le {E : Type*} [NormedAddCommGroup E] (T : Chain d (k+1) E) {r : ℕ}
    (near : ∀ P ∈ (boundary T).support, ∃ z, OnGraph g.dir g.height z ∧ gridDist P.base z ≤ r) :
    l1 (g.close T) ≤ (1 + resetFactor d k (k+1)^d) * l1 T +
      sweepFactor d k k ^ d * ((r:ℝ)+1) * l1 (boundary T) := by
  rw [close_eq, sub_eq_add_neg, sub_eq_add_neg, add_mul, one_mul]
  apply (l1_add_le _ _).trans
  rw [l1_neg]
  refine add_le_add ((l1_add_le _ _).trans ?_) (g.l1_graphHomotopy _ near)
  rw [l1_neg]
  exact add_le_add le_rfl (g.l1_graphMap_project T)

end FIFN.Young.LatticeGraph
