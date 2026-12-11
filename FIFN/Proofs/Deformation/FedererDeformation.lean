module

public import FIFN.Proofs.Deformation.BoundarySkeleton
public import FIFN.Statements.Deformation

/-! # Fixed-grid deformation with a skeletal endpoint and skeletal boundary -/
@[expose] public section
noncomputable section
open scoped NNReal ENNReal Classical
open Set Metric
namespace FIFN.Euclidean

/-- The geometric deformation and its quantitative conclusions, before identifying the
endpoint with a finite sum of oriented cubes. The mesh is fixed in all dimensions. -/
theorem deformation_with_skeletal_boundary (d k : ℕ) :
    ∃ γ : ℝ≥0, 0 < γ ∧ ∀ (R : Functional d (k+1)) (ε : ℝ≥0), 0 < ε →
    normal R → integral (bdry R) →
    ∃ (P Q : Functional d (k+1)) (X : Functional d (k+2)),
      normal P ∧ integral (bdry P) ∧ integral Q ∧ normal X ∧ R = P + Q + bdry X ∧
      support P ⊆ meshSkeleton ε (k+1) ∧ support (bdry P) ⊆ meshSkeleton ε k ∧
      mass P ≤ γ*(mass R + ε*mass (bdry R)) ∧ mass Q ≤ (γ:ℝ≥0∞)*ε*mass (bdry R) ∧
      mass (bdry P) ≤ γ*mass (bdry R) ∧ mass X ≤ (γ:ℝ≥0∞)*ε*mass R ∧
      support P ∪ support Q ∪ support X ⊆ cthickening (d*(ε:ℝ)) (support R) := by
  obtain ⟨A,hA,h⟩ := deformation_to_mesh_skeleton d k
  obtain ⟨B,hB,h'⟩ := boundary_deform_axis_list (meshDirections d (k+1))
  let γ := (1+B)*A
  have h₁ : A ≤ γ := by dsimp [γ]; rw [add_mul,one_mul]; exact le_self_add
  have h₂ : B*A ≤ γ := by dsimp [γ]; rw [add_mul,one_mul]; exact le_add_self
  refine ⟨γ,mul_pos (by positivity) hA,?_⟩
  intro R ε hε hR hi
  obtain ⟨c,hc,⟨u⟩⟩ := h ε hε R hR hi
  obtain ⟨v⟩ := h' ε hε c u.P u.normal_P u.integral_bdry u.support_P
  have hs : support (u.P-v.Q) ⊆ meshSkeleton ε (k+1) ∩ meshCarrier ε hε c := by
    rw [sub_eq_add_neg]
    exact (support_add_subset ..).trans (union_subset u.support_P (by rw [support_neg]; exact v.support_Q))
  have hq : support (u.Q+v.Q) ⊆ meshCarrier ε hε c :=
    (support_add_subset ..).trans (union_subset u.support_Q (v.support_Q.trans inter_subset_right))
  have hm : mass v.Q ≤ (B:ℝ≥0∞)*A*(ε*mass (bdry R)) := by
    apply (v.mass_Q.trans (mul_le_mul_right u.mass_bdry _)).trans_eq
    ring
  have hcorr : mass v.Q ≤ (γ:ℝ≥0∞)*(ε*mass (bdry R)) :=
    hm.trans (mul_le_mul_left (by exact_mod_cast h₂) _)
  refine ⟨u.P-v.Q,u.Q+v.Q,u.X,?_,?_,integral_add u.integral_Q v.integral_Q,u.normal_X,?_,
    hs.trans inter_subset_left,wallConditions_all (j := k) (ε:ℝ) ▸ v.support_bdry,?_,?_,?_,?_,
    (union_subset (union_subset (hs.trans inter_subset_right) hq) u.support_X).trans hc⟩
  · rw [sub_eq_add_neg]; exact normal_add u.normal_P (normal_neg (normal_of_integral v.integral_Q))
  · rw [bdry_sub]; exact integral_sub u.integral_bdry (integral_bdry v.integral_Q)
  · calc
      R = u.P+u.Q+bdry u.X := u.eqn
      _ = _ := by abel
  · rw [mul_add]
    exact (mass_sub ..).trans (add_le_add (u.mass_P.trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr h₁) _)) hcorr)
  · apply (mass_add ..).trans
    apply (add_le_add u.mass_Q hm).trans_eq
    simp only [γ,ENNReal.coe_mul,ENNReal.coe_add,ENNReal.coe_one]; ring
  · apply (v.mass_bdry.trans (mul_le_mul_right u.mass_bdry _)).trans
    rw [←mul_assoc,←ENNReal.coe_mul]
    exact mul_le_mul_left (ENNReal.coe_le_coe.mpr h₂) _
  · exact u.mass_X.trans (mul_le_mul_left (mul_le_mul_left (ENNReal.coe_le_coe.mpr h₁) _) _)

/-- The cellular representation statement for the class of endpoints
needed in Proposition 4.1. -/
def skeletalRepresentation : Prop :=
  ∀ (d k : ℕ), k ≤ d → ∀ (ε : ℝ≥0), 0 < ε → ∀ T : Functional d (k+1),
    normal T → integral (bdry T) → support T ⊆ meshSkeleton ε (k+1) →
    support (bdry T) ⊆ meshSkeleton ε k → ∃ P : Chain d (k+1) ℝ, represents ε P T

/-- Cellular constancy suffices for the exact finite-chain statement in the paper. -/
theorem proposition4_1_of_skeletalRepresentation (hcell : skeletalRepresentation) :
    Challenge.deformationWithSupport := by
  intro d k hk
  obtain ⟨γ,hγ,h⟩ := deformation_with_skeletal_boundary d k
  refine ⟨γ,hγ,?_⟩
  intro R ε hε hR hi
  obtain ⟨T,Q,X,hn,hb,hQ,hX,e,sT,sB,mT,mQ,mB,mX,hs⟩ := h R ε hε hR hi
  obtain ⟨P,hr⟩ := hcell d k hk ε hε T hn hb sT sB
  exact ⟨P,T,Q,X,hr,hQ,hX,e,mT,mQ,mB,mX,hs.trans (cthickening_mono (by nlinarith [mul_nonneg (Nat.cast_nonneg d : 0 ≤ (d:ℝ)) ε.2]) _)⟩

theorem skeletal_deformation : Challenge.skeletalDeformation :=
  deformation_with_skeletal_boundary

end FIFN.Euclidean
