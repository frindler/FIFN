module

public import FIFN.Proofs.Cubical.CoarseningBoundary

/-! # The cubical chain complex: cancellation of the two flags of each codimension-two face -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

theorem Cube.face_face {d p : ℕ} (Q : Cube d (p+2)) (i : Fin (p+2)) (j : Fin (p+1)) (b c : Bool) :
    (Q.face i b).face j c = (Q.face (i.succAbove j) c).face (j.predAbove i) b := by
  apply Cube.ext
  · funext a
    simp only [Cube.face,RelEmbedding.trans_apply,Fin.succAboveOrderEmb_apply,
      Fin.succAbove_succAbove_predAbove]
    abel
  · ext l
    simp [Cube.face,Fin.succAbove_succAbove_succAbove_predAbove]

theorem signed_swap {G : Type*} [AddCommGroup G] {p : ℕ} (i : Fin (p+2)) (j : Fin (p+1))
    (b c : Bool) (a : G) :
    signed (j.predAbove i) b (signed (i.succAbove j) c a) = -signed j c (signed i b a) := by
  rcases Fin.lt_or_le j.castSucc i with h | h
  · have hi : 0 < i.val := by have := Fin.lt_def.mp h; omega
    have hpar : (i.val-1)%2 = 0 ↔ ¬i.val%2=0 := by omega
    cases b <;> cases c <;> by_cases h₁ : i.val%2=0 <;> by_cases h₂ : j.val%2=0 <;>
      simp [Fin.predAbove_of_castSucc_lt _ _ h,Fin.succAbove_of_castSucc_lt _ _ h,signed,hpar,h₁,h₂]
  · have hpar : (j.val+1)%2 = 0 ↔ ¬j.val%2=0 := by omega
    cases b <;> cases c <;> by_cases h₁ : i.val%2=0 <;> by_cases h₂ : j.val%2=0 <;>
      simp [Fin.predAbove_of_le_castSucc _ _ h,Fin.succAbove_of_le_castSucc _ _ h,signed,hpar,h₁,h₂]

theorem boundary_cellBoundary {d p : ℕ} {G : Type*} [AddCommGroup G] (Q : Cube d (p+2)) (a : G) :
    boundary (cellBoundary Q a) = 0 := by
  let term := fun (u : (Fin (p+2) × Bool) × (Fin (p+1) × Bool)) =>
    Finsupp.single ((Q.face u.1.1 u.1.2).face u.2.1 u.2.2) (signed u.2.1 u.2.2 (signed u.1.1 u.1.2 a))
  let flip := fun (u : (Fin (p+2) × Bool) × (Fin (p+1) × Bool)) =>
    ((u.1.1.succAbove u.2.1,u.2.2),(u.2.1.predAbove u.1.1,u.1.2))
  have hz : ∑ u, term u = 0 := by
    apply Finset.sum_involution (fun u _ => flip u)
    · rintro ⟨⟨i,b⟩,j,c⟩ _
      dsimp only [term,flip]
      rw [signed_swap,Cube.face_face Q i j b c,Finsupp.single_neg,add_neg_cancel]
    · rintro ⟨⟨i,b⟩,j,c⟩ _ _ he
      exact Fin.succAbove_ne i j (congrArg (fun x => x.1.1) he)
    · simp
    · rintro ⟨⟨i,b⟩,j,c⟩ _
      simp [flip,Fin.succAbove_succAbove_predAbove,Fin.predAbove_predAbove_succAbove]
  rw [← boundaryHom_apply,cellBoundary,map_sum]
  simp only [boundaryHom_apply,boundary_single,cellBoundary]
  simpa only [Fintype.sum_prod_type,term] using hz

@[simp] theorem boundary_boundary {d p : ℕ} {G : Type*} [AddCommGroup G] (R : Chain d (p+2) G) :
    boundary (boundary R) = 0 := by
  induction R using Finsupp.induction_linear with
  | zero => simp [boundary]
  | add X Y hx hy => simp [hx,hy]
  | single Q a => rw [boundary_single,boundary_cellBoundary]

end FIFN
