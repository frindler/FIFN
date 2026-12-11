module

public import FIFN.Proofs.Young.GraphAxes
public import FIFN.Proofs.Young.VerticalBounds

/-! # Moving to a graph one transverse coordinate at a time

Apply the first reset, then the remaining resets to its output. The
homotopy is the first strip plus the remaining homotopy on that output.
All degrees use the same list. No commutation between resets is needed.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

theorem map_zero_of_singles {d p : ℕ} {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    (P : Chain d p G →+ M) (T : Chain d p G)
    (h : ∀ Q ∈ T.support, P (Finsupp.single Q (T Q)) = 0) : P T = 0 := by
  have e : T = ∑ Q ∈ T.support, Finsupp.single Q (T Q) := T.sum_single.symm
  rw [e, map_sum]
  exact Finset.sum_eq_zero h

namespace LatticeGraph

variable {d k p : ℕ} (g : LatticeGraph d k) {G F : Type*} [AddCommGroup G] [AddCommGroup F]

def pushAlong : List g.Normal → (Chain d p G →+ Chain d p G)
  | [] => AddMonoidHom.id _
  | a :: s => (pushAlong s).comp (reset a (g.targetHeight a))

def sweepAlong : List g.Normal → (Chain d p G →+ Chain d (p+1) G)
  | [] => 0
  | a :: s => vertical a (g.targetHeight a) + (sweepAlong s).comp (reset a (g.targetHeight a))

theorem boundary_pushAlong (s : List g.Normal) (T : Chain d (p+1) G) :
    boundary (g.pushAlong s T) = g.pushAlong s (boundary T) := by
  induction s generalizing T with
  | nil => rfl
  | cons a s ih => simp only [pushAlong, AddMonoidHom.comp_apply, ih, boundary_reset]

theorem sweepAlong_identity (s : List g.Normal) (T : Chain d (p+1) G) :
    boundary (g.sweepAlong s T) + g.sweepAlong s (boundary T) = T - g.pushAlong s T := by
  induction s generalizing T with
  | nil => simp [sweepAlong, pushAlong, boundary]
  | cons a s ih =>
    simp only [sweepAlong, pushAlong, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
      boundary_add, ← boundary_reset]
    linear_combination (norm := abel) vertical_identity a (g.targetHeight a) T +
      ih (reset a (g.targetHeight a) T)

theorem sweepAlong_vertices (s : List g.Normal) (T : Chain d 0 G) :
    boundary (g.sweepAlong s T) = T - g.pushAlong s T := by
  induction s generalizing T with
  | nil => simp [sweepAlong, pushAlong, boundary]
  | cons a s ih =>
    simp only [sweepAlong, pushAlong, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
      boundary_add, vertical_vertices, ih]
    abel

theorem mapCoeff_pushAlong (φ : G →+ F) (s : List g.Normal) (T : Chain d p G) :
    mapCoeff φ (g.pushAlong s T) = g.pushAlong s (mapCoeff φ T) := by
  induction s generalizing T with
  | nil => rfl
  | cons a s ih => simp only [pushAlong, AddMonoidHom.comp_apply, ih, mapCoeff_reset]

theorem mapCoeff_sweepAlong (φ : G →+ F) (s : List g.Normal) (T : Chain d p G) :
    mapCoeff φ (g.sweepAlong s T) = g.sweepAlong s (mapCoeff φ T) := by
  induction s generalizing T with
  | nil => simp [sweepAlong]
  | cons a s ih =>
    simp only [sweepAlong, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add,
      mapCoeff_vertical, ih, mapCoeff_reset]

/-- Until its own reset, a transverse direction survives in every output
face. That reset kills all these faces. -/
theorem pushAlong_kills (s : List g.Normal) {c : g.Normal} (hc : c ∈ s)
    (Q : Cube d p) (hq : c.val ∈ activeAxes Q) (x : G) :
    g.pushAlong s (Finsupp.single Q x) = 0 := by
  induction s generalizing Q x with
  | nil => simp at hc
  | cons a s ih =>
    rw [pushAlong, AddMonoidHom.comp_apply]
    by_cases he : c = a
    · subst c
      rw [reset_parallel a.val (g.targetHeight a) (g.target_shift a a) hq x, map_zero]
    · have hn : c.val ≠ a.val := fun e => he (Subtype.ext e)
      apply map_zero_of_singles
      intro P hp
      exact ih ((List.mem_cons.mp hc).resolve_left he) P
        (reset_active a.val (g.targetHeight a) (g.target_shift a a) (Q := Q) (x := x)
          (P := P) hp (c := c.val) hn hq (g.target_shift a c)) _

/-- The full homotopy on the ambient lattice. -/
def graphHomotopy : Chain d p G →+ Chain d (p+1) G := g.sweepAlong g.order

theorem mapCoeff_graphHomotopy (φ : G →+ F) (T : Chain d p G) :
    mapCoeff φ (g.graphHomotopy T) = g.graphHomotopy (mapCoeff φ T) :=
  g.mapCoeff_sweepAlong φ _ T

end LatticeGraph
end FIFN.Young
