module
public import FIFN.Proofs.Deformation.CubeFamilyDeformation
public import FIFN.Proofs.Deformation.FixedMeshWalls

/-! # The first deformation on the prescribed mesh -/
@[expose] public section
noncomputable section
open scoped NNReal ENNReal Topology Classical
open Set Metric
namespace FIFN.Euclidean

/-- Simultaneous projection onto the (d−1)-skeleton with an integral
boundary correction. All constants are uniform in the input and the mesh. -/
theorem deformation_to_mesh_walls {d k} (hk : k+1 < d) :
    ∃ γ : ℝ≥0, 0 < γ ∧ ∀ (ε : ℝ≥0), 0 < ε →
    ∀ (R : Functional d (k+1)), normal R → integral (bdry R) →
    ∃ (P Q : Functional d (k+1)) (X : Functional d (k+2)),
      R = P+Q+bdry X ∧ normal P ∧ integral (bdry P) ∧ integral Q ∧ normal X ∧
      mass P ≤ γ*mass R ∧ mass (bdry P) ≤ γ*mass (bdry R) ∧
      mass Q ≤ (γ:ℝ≥0∞)*ε*mass (bdry R) ∧ mass X ≤ (γ:ℝ≥0∞)*ε*mass R ∧
      support P ⊆ meshWalls ε ∧
      support P ∪ support Q ∪ support X ⊆ cthickening (2*d*(ε:ℝ)) (support R) := by
  obtain ⟨C,hC,h⟩ := exists_cube_family_deformation hk
  let γ : ℝ≥0 := (1+2*d)*C
  have hγ : C ≤ γ := by dsimp [γ]; rw [add_mul,one_mul]; exact le_self_add
  refine ⟨γ,hC.trans_le hγ,?_⟩
  intro ε hε R hR hI
  let r : ℝ≥0 := 2*d*ε
  have hr : (r:ℝ) = 2*d*(ε:ℝ) := by simp [r]
  obtain ⟨s,hs⟩ := finite_latticeBox_cover (h := (ε:ℝ)) hε ((support_compact hR).cthickening (r := (r:ℝ)))
  let B (i : s) := latticeBox (ε:ℝ) hε i.val
  have hd : Pairwise (fun i j : s => Disjoint (B i).carrier (interior (B j).carrier)) :=
    fun _ _ hij => latticeBox_disjoint hε (Subtype.val_injective.ne hij)
  have ht (i : s) : 4*d*(B i).radius ≤ r := by change 4*(d:ℝ)*(ε/2) ≤ _; rw [hr]; linarith
  obtain ⟨P,Q,X,e,hP,hiP,hQ,hX,mP,mb,mQ,mX,sP,sQ,sX⟩ := h B hd r ht R hR hI
  have hC' : (C:ℝ≥0∞) ≤ γ := ENNReal.coe_le_coe.mpr hγ
  have hc : (r:ℝ≥0∞)*C ≤ (γ:ℝ≥0∞)*ε := by
    change ((2*(d:ℝ≥0)*ε:ℝ≥0):ℝ≥0∞)*C ≤ (γ:ℝ≥0∞)*ε
    rw [←ENNReal.coe_mul,←ENNReal.coe_mul,ENNReal.coe_le_coe]
    calc
      _ = (2*d*C)*ε := by ring
      _ ≤ γ*ε := by unfold γ; gcongr; exact le_add_self
  refine ⟨P,Q,X,e,hP,hiP,hQ,hX,mP.trans (mul_le_mul_left hC' _),mb.trans (mul_le_mul_left hC' _),
    mQ.trans ?_,mX.trans ?_,?_,?_⟩
  · rw [←mul_assoc]; exact mul_le_mul_left hc _
  · rw [←mul_assoc]; exact mul_le_mul_left hc _
  · intro x hx
    by_contra hn
    obtain ⟨z,hz,hi⟩ := hs x (sP hx).1 hn
    exact (sP hx).2 (mem_iUnion.mpr ⟨⟨z,hz⟩,hi⟩)
  · rw [←hr]
    exact union_subset (union_subset (sP.trans inter_subset_left) (sQ.trans (cthickening_subset_of_subset _ (support_bdry_subset R)))) sX

end FIFN.Euclidean
