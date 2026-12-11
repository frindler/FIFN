module

public import FIFN.Proofs.Currents.Locality
public import FIFN.Proofs.Currents.ParametricMass
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact

/-! # A countable set of forms determining all currents of finite mass -/
@[expose] public section
noncomputable section
open scoped Classical ENNReal Topology
open Set Filter MeasureTheory
namespace FIFN.Euclidean

set_option backward.isDefEq.respectTransparency false in
theorem exists_countable_uniform_tests (d k : ℕ) :
    ∃ D : Set (Test d k), D.Countable ∧ ∀ (ω : Test d k) (ε : ℝ), 0<ε →
      ∃ η∈D, ∀ x, ‖ω.val x-η.val x‖≤ε := by
  let K (n : ℕ) := Metric.closedBall (0 : E d) (n:ℝ)
  let W (n : ℕ) := {ω : Test d k // tsupport ω.val ⊆ K n}
  have (n : ℕ) : CompactSpace (K n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let L : Covector d k →ₗ[ℝ] (⋀[ℝ]^k (E d) →ₗ[ℝ] ℝ) :=
    exteriorPower.alternatingMapLinearEquiv.toLinearMap.comp ContinuousAlternatingMap.toAlternatingMapLinear
  have : FiniteDimensional ℝ (Covector d k) := FiniteDimensional.of_injective L
    (exteriorPower.alternatingMapLinearEquiv.injective.comp ContinuousAlternatingMap.toAlternatingMap_injective)
  let r (n : ℕ) (w : W n) : C(K n,Covector d k) := ⟨fun x => w.val.val x,w.val.property.1.continuous.comp continuous_subtype_val⟩
  choose A hAc hsub hd using fun n => TopologicalSpace.exists_countable_dense_subset (range (r n))
  let lift (n : ℕ) (y : A n) := (hsub n y.property).choose
  let D := ⋃ n, range (fun y : A n => (lift n y).val)
  have hcount (n) : (range (fun y : A n => (lift n y).val)).Countable := by
    have : Countable (A n) := (hAc n).to_subtype
    exact countable_range _
  refine ⟨D,countable_iUnion hcount,?_⟩
  intro ω ε hε
  obtain ⟨b,hb⟩ := ω.property.2.isBounded.subset_closedBall (0 : E d)
  obtain ⟨n,hn⟩ := exists_nat_gt b
  let w : W n := ⟨ω,hb.trans (Metric.closedBall_subset_closedBall hn.le)⟩
  obtain ⟨y,hy,he⟩ := (Metric.mem_closure_iff (α := C(K n,Covector d k))).mp (hd n (mem_range_self w)) ε hε
  let η := lift n ⟨y,hy⟩
  refine ⟨η.val,mem_iUnion.mpr ⟨n,⟨⟨y,hy⟩,rfl⟩⟩,?_⟩
  have hη : r n η=y := (hsub n hy).choose_spec
  intro x
  by_cases hx : x∈K n
  · have H := ContinuousMap.dist_apply_le_dist (f := r n w) (g := r n η) (⟨x,hx⟩ : K n)
    have HH : dist (r n w) (r n η) ≤ ε := by rw [hη]; exact he.le
    exact (show ‖ω.val x-η.val.val x‖ = dist ((r n w) ⟨x,hx⟩) ((r n η) ⟨x,hx⟩) from (dist_eq_norm _ _).symm).le.trans (H.trans HH)
  · have hω : ω.val x=0 := by_contra (fun h => hx (w.property (subset_tsupport _ h)))
    have hη : η.val.val x=0 := by_contra (fun h => hx (η.property (subset_tsupport _ h)))
    simp [hω,hη,hε.le]

theorem exists_countable_determining_tests (d k : ℕ) :
    ∃ D : Set (Test d k), D.Countable ∧ ∀ T R : Functional d k, mass T≠⊤ → mass R≠⊤ →
      (∀ ω∈D, T ω=R ω) → T=R := by
  obtain ⟨D,hD,ha⟩ := exists_countable_uniform_tests d k
  refine ⟨D,hD,?_⟩
  intro T R hT hR h
  ext ω
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  by_contra! hp
  let C := (mass T).toReal + (mass R).toReal
  have hC : 0≤C := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  let ε := |T ω - R ω|/(C+1)
  have hε : 0<ε := div_pos hp (by linarith)
  obtain ⟨η,hη,hb⟩ := ha ω ε hε
  have h1 := abs_eval_le hT (ω-η) hε.le hb
  have h2 := abs_eval_le hR (ω-η) hε.le hb
  rw [eval_test_sub,h η hη] at h1
  rw [eval_test_sub] at h2
  have H := abs_sub_le (T ω) (R η) (R ω)
  rw [abs_sub_comm (R η) (R ω)] at H
  have he : ε*(C+1) = |T ω-R ω| := div_mul_cancel₀ _ (by linarith : C+1≠0)
  dsimp [C] at he
  nlinarith

end FIFN.Euclidean
