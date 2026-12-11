module

public import FIFN.Definitions.CurrentAlgebra
public import FIFN.Proofs.Cubical.Selection

/-! # Passing from cubical fillings to Euclidean filling norms (Section 4.1) -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal NNReal
namespace FIFN
open Euclidean

theorem Euclidean.represents_unique {d p : ℕ} {h : ℝ} {P : Chain d p ℝ} {X Y : Functional d p}
    (hx : represents h P X) (hy : represents h P Y) : X = Y := by
  ext ω; exact (hx ω).trans (hy ω).symm

/-- The mass, Stokes, and coefficient-identification statements for an oriented
Euclidean cubical current on a fixed positive mesh. -/
def Intermediate.cubicalCurrentCalculus : Prop :=
  ∀ (d : ℕ) (h : ℝ), 0 < h →
    ∃ I : ∀ p, Chain d p ℝ → Functional d p,
      (∀ p P, represents h P (I p P)) ∧
      (∀ p P, Euclidean.mass (I p P) = ENNReal.ofReal (FIFN.mass h P)) ∧
      (∀ p P, bdry (I (p+1) P) = I p (boundary P)) ∧
      (∀ p P, integral (I p P) ↔ ∃ A : Chain d p ℤ, castInt A = P)

/-- Theorem 1.4 scales to every positive mesh with the same constant. -/
theorem filling_scaled {d k : ℕ} {C : ℝ}
    (hc : ∀ (T : Chain d k ℤ) (R : Chain d (k+1) ℝ), boundary R = castInt T →
      ∃ S : Chain d (k+1) ℤ, boundary S = T ∧ mass 1 S ≤ C * mass 1 R)
    {h : ℝ} (hh : 0 ≤ h) (T : Chain d k ℤ) (R : Chain d (k+1) ℝ) (hr : boundary R = castInt T) :
    ∃ S : Chain d (k+1) ℤ, boundary S = T ∧ mass h S ≤ C * mass h R := by
  obtain ⟨S,hs,hm⟩ := hc T R hr
  refine ⟨S,hs,?_⟩
  simp only [mass_eq,one_pow,one_mul] at hm ⊢
  calc
    _ ≤ h^(k+1)*(C*l1 R) := mul_le_mul_of_nonneg_left hm (pow_nonneg hh _)
    _ = _ := by ring

theorem Euclidean.filling_le_of_competitor {d k : ℕ} {A : Functional d (k+1) → Prop}
    {T : Functional d k} (S : Functional d (k+1)) (hs : A S) (hb : bdry S = T) :
    fillingNorm A T ≤ Euclidean.mass S :=
  iInf_le_of_le S (iInf_le_of_le hs (iInf_le_of_le hb le_rfl))

theorem Euclidean.le_scaled_filling {d k : ℕ} {A : Functional d (k+1) → Prop} {T : Functional d k}
    {x : ℝ≥0∞} {c : ℝ≥0} (hc : 0 < c)
    (h : ∀ R, A R → bdry R = T → x ≤ c * Euclidean.mass R) : x ≤ c*fillingNorm A T := by
  have hc₀ : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  simp only [fillingNorm,ENNReal.mul_iInf_of_ne hc₀ ENNReal.coe_ne_top,le_iInf_iff]
  exact h

private theorem drop_mesh_error {x a : ℝ≥0∞} {B : ℝ≥0} (h : ∀ ε : ℝ≥0, 0 < ε → x ≤ a + ↑(ε*B)) : x ≤ a := by
  apply ENNReal.le_of_forall_pos_le_add
  intro η hη _
  let ε := η/(B+1)
  have hε : 0 < ε := div_pos hη (by positivity)
  apply (h ε hε).trans
  apply add_le_add le_rfl
  apply ENNReal.coe_le_coe.mpr
  calc
    ε*B ≤ ε*(B+1) := mul_le_mul_of_nonneg_left (by simp) hε.le
    _ = η := div_mul_cancel₀ _ (by positivity)

theorem euclidean_filling_of_deformation (hcub : Challenge.theorem1_4) (hdef : Challenge.proposition4_1)
    (hcalc : Intermediate.cubicalCurrentCalculus) : Challenge.theorem1_1 := by
  intro d k hd
  obtain ⟨C,hC,hcub⟩ := hcub d k hd
  obtain ⟨γ,hγ,hdef⟩ := hdef d k hd
  let c : ℝ≥0 := ⟨C,hC.le⟩
  have hc : 0 < c := hC
  refine ⟨c*γ,mul_pos hc hγ,?_⟩
  intro T ht
  obtain ⟨T₀,hT₀,rfl⟩ := ht
  have hT := integral_bdry hT₀
  apply Euclidean.le_scaled_filling (mul_pos hc hγ)
  intro R hn hb
  have hTb : integral (bdry R) := hb ▸ hT
  have hf : Euclidean.mass (bdry R) ≠ ⊤ := hn.2.2
  let b := (Euclidean.mass (bdry R)).toNNReal
  have he : (b : ℝ≥0∞) = Euclidean.mass (bdry R) := ENNReal.coe_toNNReal hf
  apply drop_mesh_error (B := (c+1)*γ*b)
  intro ε hε
  obtain ⟨P,P',Q,X,hP,hQ,_,hr,hmP,hmQ,_⟩ := hdef R ε hε hn hTb
  have hε' : 0 < (ε:ℝ) := hε
  obtain ⟨I,hI,hm,hs,hi⟩ := hcalc d ε hε'
  have hP' := Euclidean.represents_unique hP (hI _ _)
  subst P'
  have hb' : bdry R = bdry (I _ P) + bdry Q := by rw [hr,bdry_add,bdry_add,bdry_bdry,add_zero]
  have hint : integral (I k (boundary P)) := by
    rw [← hs,show bdry (I _ P) = bdry R-bdry Q by rw [hb',add_sub_cancel_right]]
    exact integral_sub hTb (integral_bdry hQ)
  obtain ⟨A,hA⟩ := (hi _ _).mp hint
  obtain ⟨S,hS,hSm⟩ := filling_scaled hcub hε'.le A P hA.symm
  let S' := I (k+1) (castInt S)
  have hSI : integral S' := (hi _ _).mpr ⟨S,rfl⟩
  have hSb : bdry S' = bdry (I _ P) := by
    change bdry (I _ (castInt S)) = _
    rw [hs,hs,castInt,boundary_mapCoeff,hS]; exact congrArg (I k) hA
  have hmass : Euclidean.mass S' ≤ (c:ℝ≥0∞)*Euclidean.mass (I _ P) := by
    change Euclidean.mass (I _ (castInt S)) ≤ _
    rw [hm,hm,mass_castInt]
    simpa only [ENNReal.ofReal_mul hC.le,show ENNReal.ofReal C = c from @ENNReal.ofReal_coe_nnreal c] using ENNReal.ofReal_le_ofReal hSm
  have hcomp := Euclidean.filling_le_of_competitor (S'+Q) (integral_add hSI hQ)
    (by rw [bdry_add,hSb,← hb',hb])
  apply (hcomp.trans (Euclidean.mass_add S' Q)).trans
  apply (add_le_add (hmass.trans (mul_le_mul_of_nonneg_left hmP zero_le)) hmQ).trans_eq
  simp only [ENNReal.coe_mul,ENNReal.coe_add,ENNReal.coe_one,he]
  ring

end FIFN
