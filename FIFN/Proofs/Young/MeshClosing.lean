module

public import FIFN.Proofs.Young.GraphClosing
public import FIFN.Proofs.Young.MeshBoundary

/-! # The cost of closing a whole mesh face

The outer facets cost order m^k. Each is within seven mesh lengths
of the graph and so costs order m under the homotopy. This gives the
required m^(k+1) bound even when the mesh is large.
-/

@[expose] public section
noncomputable section
namespace FIFN.Young.LatticeGraph

def closeConstant (d k : ℕ) : ℝ :=
  1 + resetFactor d k (k+1)^d + 8 * sweepFactor d k k ^ d * (2 * ((k:ℝ)+1))

theorem closeConstant_pos (d k : ℕ) : 0 < closeConstant d k := by
  unfold closeConstant sweepFactor resetFactor
  positivity

theorem l1_close_mesh {d k : ℕ} (g : LatticeGraph d k) (b : Fin d → ℤ)
    (m : ℕ) (hm : 1 ≤ m) (Q : Cube d (k+1)) {z : Fin d → ℤ}
    (hz : OnGraph g.dir g.height z)
    (hr : gridDist (fun j => b j + (m:ℤ) * Q.base j) z ≤ 6*m) :
    l1 (g.close (moveChain b (subdivide m (Finsupp.single Q (1:ℤ))))) ≤
      closeConstant d k * (m:ℝ)^(k+1) := by
  let T := moveChain b (subdivide m (Finsupp.single Q (1:ℤ)))
  have near (P) (hp : P ∈ (boundary T).support) :
      ∃ y, OnGraph g.dir g.height y ∧ gridDist P.base y ≤ 7*m := by
    refine ⟨z,hz,(gridDist_triangle _ (fun j => b j + (m:ℤ) * Q.base j) _).trans ?_⟩
    have := boundary_mesh_near b m Q 1 hp
    omega
  have hT : l1 T ≤ (m:ℝ)^(k+1) := by simpa [T] using l1_mesh_single b m Q 1
  have hB : l1 (boundary T) ≤ (m:ℝ)^k * (2 * ((k:ℝ)+1)) := by
    simpa [T] using l1_boundary_mesh_single b m Q 1
  have hdist : ((7*m:ℕ):ℝ) + 1 ≤ 8 * (m:ℝ) := by
    exact_mod_cast (show 7*m + 1 ≤ 8*m by omega)
  have ha := zero_le_one.trans (one_le_resetFactor d k (k+1))
  have hb := zero_le_one.trans (one_le_sweepFactor d k k)
  apply (g.l1_close_le T near).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hT (by positivity))
    (mul_le_mul_of_nonneg_left hB (by positivity))).trans
  unfold closeConstant
  calc
    _ ≤ (1 + resetFactor d k (k+1)^d) * (m:ℝ)^(k+1) +
        sweepFactor d k k ^ d * (8 * (m:ℝ)) * ((m:ℝ)^k * (2 * ((k:ℝ)+1))) := by
      gcongr
    _ = _ := by ring

end FIFN.Young.LatticeGraph
