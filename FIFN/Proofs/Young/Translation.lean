module

public import FIFN.Proofs.Cubical.CoarseningBoundary

/-! # Translation of a cubical chain

Move the stopping corner to the origin once, so every subsequent
coarsening can use the ordinary unshifted grid.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p : ℕ} (v : Fin d → ℤ)

def moveCube (Q : Cube d p) : Cube d p :=
  ⟨fun a => v a + Q.base a, Q.dir⟩

@[simp] theorem moveCube_neg (Q : Cube d p) : moveCube (-v) (moveCube v Q) = Q := by
  refine Cube.ext ?_ rfl
  funext a
  simp [moveCube]

theorem moveCube_injective : Function.Injective (moveCube (p := p) v) :=
  Function.LeftInverse.injective (moveCube_neg v)

theorem moveCube_face (Q : Cube d (p+1)) (i : Fin (p+1)) (b : Bool) :
    moveCube v (Q.face i b) = (moveCube v Q).face i b := by
  refine Cube.ext ?_ rfl
  funext a
  exact (add_assoc _ _ _).symm

variable {G : Type*} [AddCommGroup G]

def moveChain : Chain d p G →+ Chain d p G :=
  Finsupp.mapDomain.addMonoidHom (moveCube v)

@[simp] theorem moveChain_single (Q : Cube d p) (a : G) :
    moveChain v (Finsupp.single Q a) = Finsupp.single (moveCube v Q) a :=
  Finsupp.mapDomain_single

@[simp] theorem moveChain_neg (A : Chain d p G) : moveChain (-v) (moveChain v A) = A := by
  induction A using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [ha,hb]
  | single => simp

theorem support_moveChain (A : Chain d p G) :
    (moveChain v A).support = A.support.image (moveCube v) :=
  Finsupp.mapDomain_support_of_injective (moveCube_injective v) A

theorem card_moveChain (A : Chain d p G) :
    (moveChain v A).support.card = A.support.card := by
  rw [support_moveChain, Finset.card_image_of_injective _ (moveCube_injective v)]

theorem boundary_moveChain (A : Chain d (p+1) G) :
    boundary (moveChain v A) = moveChain v (boundary A) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [boundary]
  | add _ _ ha hb => simp [ha,hb]
  | single => simp [cellBoundary, map_sum, moveCube_face]

end FIFN.Young
