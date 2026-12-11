module

public import FIFN.Proofs.Slicing.TimeGraph
public import FIFN.Proofs.Slicing.ChartSubstitution

/-! # Time coordinates on the transverse part of an arbitrary Lipschitz chart -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open MeasureTheory Set Filter Function
namespace FIFN.Euclidean

def deleteCoord {k} (j : Fin (k+1)) : E (k+1) →L[ℝ] E k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun i => z (j.succAbove i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem deleteCoord_kernel {k} (j : Fin (k+1)) {z : E (k+1)} (hz : deleteCoord j z = 0) :
    z = (z j) • EuclideanSpace.single j 1 := by
  ext i
  by_cases hi : i=j
  · subst i; simp
  · obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hi
    have he := congrArg (fun u : E k => u a) hz
    change z (j.succAbove a) = 0 at he
    simp [he]

def regularTimeMap {d k} (j : Fin (k+1)) (f : E (k+1) → E (d+1)) (x : E (k+1)) :=
  spaceTime (f x 0) (deleteCoord j x)

theorem regularTimeMap_lipschitz {d k} {f : E (k+1) → E (d+1)} {L} (hf : LipschitzWith L f) (j : Fin (k+1)) :
    ∃ K, LipschitzWith K (regularTimeMap j f) := by
  let A := (timeCoord d).smulRight (timeVec k)
  refine ⟨‖A‖₊*L + 1*‖deleteCoord j‖₊,?_⟩
  convert! (A.lipschitzWith.comp hf).add ((spaceIncl k).isometry.lipschitzWith.comp (deleteCoord j).lipschitzWith) using 1
  funext z; exact spaceTime_eq _ _

theorem regularTimeMap_derivative {d k} {f : E (k+1) → E (d+1)} (j : Fin (k+1)) {x} (hx : DifferentiableAt ℝ f x) :
    HasFDerivAt (regularTimeMap j f) (((timeCoord d).smulRight (timeVec k)) ∘L fderiv ℝ f x +
      (spaceIncl k).toContinuousLinearMap ∘L deleteCoord j) x := by
  convert! ((((timeCoord d).smulRight (timeVec k)).hasFDerivAt.comp x hx.hasFDerivAt).add
    (((spaceIncl k).toContinuousLinearMap ∘L deleteCoord j).hasFDerivAt)) using 1
  funext z; exact spaceTime_eq _ _

theorem regularTimeMap_nonsingular {d k} {f : E (k+1) → E (d+1)} (j : Fin (k+1)) {x} (hx : DifferentiableAt ℝ f x)
    (hj : (frame f x j) 0 ≠ 0) : jacDet (regularTimeMap j f) x ≠ 0 := by
  let A := fderiv ℝ (regularTimeMap j f) x
  have he (v : E (k+1)) : A v = spaceTime ((fderiv ℝ f x v) 0) (deleteCoord j v) := by
    dsimp [A]; rw [(regularTimeMap_derivative j hx).fderiv]; exact (spaceTime_eq ..).symm
  have hker : A.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change A v=0 at hv
    rw [he] at hv
    have ht := congrArg (fun z : E (k+1) => z 0) hv
    have hs := congrArg (spaceProj k) hv
    simp only [spaceProj_time,map_zero] at hs
    have hrep := deleteCoord_kernel j hs
    change (fderiv ℝ f x v) 0 = 0 at ht
    rw [hrep,map_smul] at ht
    change v j * (frame f x j) 0 = 0 at ht
    rw [hrep,(mul_eq_zero.mp ht).resolve_right hj,zero_smul]
  exact fun h => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) hker

/-- A disjoint measurable partition of the part where the time derivative is
nonzero. Each piece has a globally Lipschitz inverse to the new parameters. -/
theorem transverse_partition {d k} (f : E (k+1) → E (d+1)) :
    ∃ B : Fin (k+1) → ℕ → Set (E (k+1)), (∀ j i, MeasurableSet (B j i)) ∧
      Pairwise (fun a b : Fin (k+1) × ℕ => Disjoint (B a.1 a.2) (B b.1 b.2)) ∧
      (∀ x, (∃ j i, x∈B j i) ↔ DifferentiableAt ℝ f x ∧ ∃ j, (frame f x j) 0 ≠ 0) ∧
      ∀ j i, (∀ x∈B j i, DifferentiableAt ℝ (regularTimeMap j f) x ∧ jacDet (regularTimeMap j f) x ≠ 0) ∧
        ∃ v : E (k+1) → E (k+1), (∃ L, LipschitzWith L v) ∧ LeftInvOn v (regularTimeMap j f) (B j i) := by
  let D (j : Fin (k+1)) := {x | DifferentiableAt ℝ f x ∧ (frame f x j) 0 ≠ 0 ∧ ∀ a<j, (frame f x a) 0 = 0}
  have hm (j : Fin (k+1)) : Measurable (fun x => (frame f x j) 0) :=
    (timeCoord d).continuous.measurable.comp ((measurable_pi_apply j).comp (measurable_frame f))
  have hD (j) : MeasurableSet (D j) := (measurableSet_of_differentiableAt ℝ f).inter
    ((measurableSet_eq_fun (hm j) measurable_const).compl.inter (by
      change MeasurableSet {x | ∀ a : Fin (k+1), ∀ _ : a<j, (frame f x a) 0 = 0}
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ : a<j => measurableSet_eq_fun (hm a) measurable_const))
  choose B hBm hdis hcov hInv using fun j => regular_inverse_partition (regularTimeMap j f) (hD j)
    (fun x hx => (regularTimeMap_derivative j hx.1).differentiableAt) (fun x hx => regularTimeMap_nonsingular j hx.1 hx.2.1)
  have hsub (j i) : B j i ⊆ D j := (subset_iUnion (B j) i).trans_eq (hcov j)
  refine ⟨B,hBm,?_,?_,?_⟩
  · rintro ⟨a,i⟩ ⟨b,j⟩ hab
    by_cases he : a=b
    · subst b; exact hdis a (fun h => hab (Prod.ext rfl h))
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne he with h | h
    · exact (hsub a i hx).2.1 ((hsub b j hy).2.2 a h)
    · exact (hsub b j hy).2.1 ((hsub a i hx).2.2 b h)
  · intro x
    constructor
    · rintro ⟨j,i,hx⟩; exact ⟨(hsub j i hx).1,j,(hsub j i hx).2.1⟩
    · rintro ⟨hx,j,hj⟩
      let u := Finset.univ.filter fun a => (frame f x a) 0 ≠ 0
      have hu : u.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
      let a := u.min' hu
      have ha := (Finset.mem_filter.mp (u.min'_mem hu)).2
      have hxD : x∈D a := ⟨hx,ha,fun b hb => by_contra (fun h => hb.not_ge (u.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))⟩
      exact ⟨a,mem_iUnion.mp (hcov a ▸ hxD)⟩
  · intro j i
    obtain ⟨v,L,hv,hi⟩ := hInv j i
    exact ⟨fun x hx => ⟨(regularTimeMap_derivative j (hsub j i hx).1).differentiableAt,
      regularTimeMap_nonsingular j (hsub j i hx).1 (hsub j i hx).2.1⟩,v,⟨L,hv⟩,hi⟩

end FIFN.Euclidean
