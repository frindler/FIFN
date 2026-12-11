module

public import FIFN.Proofs.Young.Reduction
public import FIFN.Proofs.Young.MeshClosing

/-! # Integral lifts of the closed graph groups

Give each occupied mesh face coefficient one before subdividing it.
Closing the resulting sum fixes its reduction modulo two, since the
whole group is already a binary cycle. Additivity lets us estimate
each whole mesh face separately, at its original weight.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p k R : ℕ}

theorem mapCoeff_moveChain {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (b : Fin d → ℤ) (T : Chain d p G) :
    mapCoeff f (moveChain b T) = moveChain b (mapCoeff f T) := by
  induction T using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [ha,hb]
  | single => simp

/-- Use the standard orientation on each whole mesh face. -/
def orientMesh (b : Fin d → ℤ) (m : ℕ) (T : Chain d p (ZMod 2)) : Chain d p ℤ :=
  ∑ Q ∈ T.support, moveChain b (subdivide m (Finsupp.single Q (1:ℤ)))

theorem reduce_orientMesh (b : Fin d → ℤ) (m : ℕ) (T : Chain d p (ZMod 2)) :
    mapCoeff (Int.castAddHom (ZMod 2)) (orientMesh b m T) = moveChain b (subdivide m T) := by
  have one : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  have eq : (∑ Q ∈ T.support, Finsupp.single Q (1 : ZMod 2)) = T :=
    (Finset.sum_congr rfl (fun Q hQ => congrArg (Finsupp.single Q)
      (one _ (Finsupp.mem_support_iff.mp hQ)).symm)).trans T.sum_single
  simp only [orientMesh, map_sum, mapCoeff_moveChain, ← subdivide_mapCoeff, mapCoeff_single,
    Int.coe_castAddHom, Int.cast_one]
  simp only [subdivide, ← map_sum, eq]

open LatticeGraph

theorem LatticeGraph.l1_close_orientMesh (g : LatticeGraph d k) (b : Fin d → ℤ)
    (m : ℕ) (hm : 1 ≤ m) (T : Chain d (k+1) (ZMod 2))
    (near : ∀ Q ∈ T.support, ∃ z, OnGraph g.dir g.height z ∧
      gridDist (fun j => b j + (m:ℤ) * Q.base j) z ≤ 6*m) :
    l1 (g.close (orientMesh b m T)) ≤ closeConstant d k * ((m:ℝ)^(k+1) * T.support.card) := by
  rw [orientMesh, map_sum]
  apply (l1_sum_le _ _).trans
  calc
    _ ≤ ∑ _Q ∈ T.support, closeConstant d k * (m:ℝ)^(k+1) := by
      refine Finset.sum_le_sum fun Q hq => ?_
      obtain ⟨z,hz,hr⟩ := near Q hq
      exact g.l1_close_mesh b m hm Q hz hr
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_assoc]

namespace GraphLabels

variable {A D : Chain d (k+1) (ZMod 2)} {b : Fin d → ℤ}
  (L : GraphLabels A D b R) (i : LevelFace d (k+1))

/-- Use the same integral closing operator at every mesh of this group. -/
def integralGroup : Chain d (k+1) ℤ :=
  (L.graph i).close (orientMesh b 1 (L.groupLevel i 0) +
    ∑ n ∈ Finset.range (Nat.log 2 R + 1), orientMesh b (2^n) (L.groupCorrection i n))

theorem boundary_integralGroup : boundary (L.integralGroup i) = 0 :=
  (L.graph i).boundary_close _

theorem reduce_integralGroup (hd : fits b R D) :
    mapCoeff (Int.castAddHom (ZMod 2)) (L.integralGroup i) = L.closedGroup i := by
  rw [integralGroup, mapCoeff_close]
  conv_rhs => rw [← (L.graph i).close_cycle (L.boundary_closedGroup hd i)]
  simp only [closedGroup, map_add, map_sum, reduce_orientMesh, subdivide_one]

theorem mass_integralGroup (hd : fits b R D) :
    mass 1 (L.integralGroup i) ≤ closeConstant d k * L.groupCost i (Nat.log 2 R + 1) := by
  rw [mass_eq, one_pow, one_mul, integralGroup, map_add, map_sum, groupCost, mul_add,
    Finset.mul_sum]
  apply (l1_add_le _ _).trans
  apply add_le_add
  · have h := (L.graph i).l1_close_orientMesh b 1 le_rfl (L.groupLevel i 0)
    simp only [Nat.cast_one, one_pow, one_mul] at h
    apply h
    intro Q hq
    obtain ⟨z,hz,hr⟩ := L.groupLevel_near_patch hd hq
    refine ⟨z,(L.mem_patch.mp hz).2.2,?_⟩
    simp only [pow_zero,Nat.cast_one,one_mul,mul_one] at hr ⊢
    exact hr.trans (by decide)
  · apply (l1_sum_le _ _).trans
    refine Finset.sum_le_sum fun n _ => ?_
    have h := (L.graph i).l1_close_orientMesh b (2^n) (one_le_pow₀ (by decide)) (L.groupCorrection i n)
    push_cast at h
    apply h
    intro Q hq
    obtain ⟨z,hz,hr⟩ := L.correction_near_patch hd hq
    exact ⟨z,(L.mem_patch.mp hz).2.2,by push_cast at hr; exact hr⟩

end GraphLabels

theorem groupLiftBound (d k : ℕ) : GroupLiftBound d k (closeConstant d k) := by
  intro _ _ _ _ hs _ L i _
  exact ⟨L.integralGroup i,L.boundary_integralGroup i,L.reduce_integralGroup i hs.contained,
    L.mass_integralGroup i hs.contained⟩

/-- Young's cellular lifting estimate at modulus two. -/
theorem youngCellularTwo : Challenge.youngCellularTwo :=
  youngCellularTwo_of_group_lifts fun d k _ =>
    ⟨closeConstant d k, closeConstant_pos d k, groupLiftBound d k⟩

end FIFN.Young
