module

public import FIFN.Definitions.Currents

/-! # The lattice and its Euclidean skeleta -/

@[expose] public section
noncomputable section
open scoped Classical
open Set

namespace FIFN.Euclidean

def onMesh (h t : ℝ) : Prop := ∃ z : ℤ, t = h*z

/-- A point of the j-skeleton has at most j coordinates outside the lattice. -/
def meshSkeleton {d} (h : ℝ) (j : ℕ) : Set (E d) :=
  {x | (Finset.univ.filter (fun i : Fin d => ¬onMesh h (x i))).card ≤ j}

end FIFN.Euclidean
