module

public import FIFN.Proofs.Cubical.SubdivisionBoundary

/-! # Composition of cubical subdivisions -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

theorem tile_tile {d p m n : ℕ} (Q : Cube d p) (u : Fin p → Fin n) (v : Fin p → Fin m) :
    tile m (tile n Q u) v = tile (n*m) Q (fun i => finProdFinEquiv (u i,v i)) := by
  apply Cube.ext
  · funext a
    simp only [tile,Nat.cast_mul,finProdFinEquiv_apply_val,Nat.cast_add,mul_add,Finset.mul_sum]
    rw [add_assoc,← mul_assoc,mul_comm (m:ℤ) n]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : Q.dir i = a <;> simp [h,add_comm]
  · rfl

theorem subdivide_comp {d p : ℕ} {G : Type*} [AddCommGroup G] (m n : ℕ) (R : Chain d p G) :
    subdivide m (subdivide n R) = subdivide (n*m) R := by
  induction R using Finsupp.induction_linear with
  | zero => simp
  | add X Y hx hy => simp [hx,hy]
  | single Q x =>
    rw [subdivide_single,subdivide,map_sum,subdivide_single]
    let e : ((Fin p → Fin n) × (Fin p → Fin m)) ≃ (Fin p → Fin (n*m)) :=
      (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ => finProdFinEquiv)
    rw [← e.sum_comp,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    change subdivide m (Finsupp.single (tile n Q u) x) = _
    rw [subdivide_single]
    apply Finset.sum_congr rfl
    intro v _
    exact congrArg (fun P => Finsupp.single P x) (tile_tile Q u v)

end FIFN
