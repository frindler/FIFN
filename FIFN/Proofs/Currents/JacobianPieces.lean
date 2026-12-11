module

public import FIFN.Proofs.Currents.ProjectedJacobian

/-! # Measurable injectivity pieces for a nonsingular Lipschitz map -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical NNReal
open MeasureTheory Set Function
namespace FIFN.Euclidean

private theorem injectivity_radius {k} (g : E k → E k) (A : E k →L[ℝ] E k) :
    ∃ r : ℝ≥0, r≠0 ∧ ∀ s, A.det ≠ 0 → ApproximatesLinearOn g A s r → InjOn g s := by
  rcases subsingleton_or_nontrivial (E k) with he | he
  · exact ⟨1,one_ne_zero,fun _ _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  by_cases hA : A.det=0
  · exact ⟨1,one_ne_zero,fun _ hn => (hn hA).elim⟩
  let e := A.toContinuousLinearEquivOfDetNeZero hA
  let N := ‖(e.symm : E k →L[ℝ] E k)‖₊
  have hN : N ≠ 0 := by
    intro h
    have hz : (e.symm : E k →L[ℝ] E k) = 0 := nnnorm_eq_zero.mp h
    obtain ⟨x,hx⟩ := exists_ne (0 : E k)
    have heq : e.symm x = 0 := DFunLike.congr_fun hz x
    exact hx (e.symm.injective (heq.trans e.symm.map_zero.symm))
  refine ⟨N⁻¹/2,div_ne_zero (inv_ne_zero hN) (by norm_num),?_⟩
  intro s _ hs
  have hse : ApproximatesLinearOn g (e : E k →L[ℝ] E k) s (N⁻¹/2) := by
    simpa only [e,ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using hs
  exact hse.injOn (Or.inr (by
    change N⁻¹/2 < N⁻¹
    exact div_lt_self (inv_pos.mpr (pos_iff_ne_zero.mpr hN)) (by norm_num)))

/-- A measurable nonsingular differentiability set can be partitioned into
countably many Borel sets on each of which the map is injective. -/
theorem regular_partition {k} (g : E k → E k) {s : Set (E k)} (hs : MeasurableSet s)
    (hd : ∀ x∈s, DifferentiableAt ℝ g x) (hn : ∀ x∈s, (fderiv ℝ g x).det ≠ 0) :
    ∃ B : ℕ → Set (E k), (∀ n, MeasurableSet (B n)) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (⋃ n, B n) = s ∧ ∀ n, InjOn g (B n) := by
  choose r hr hi using injectivity_radius g
  obtain ⟨t,A,hdis,hme,hcov,haps,hran⟩ := exists_partition_approximatesLinearOn_of_hasFDerivWithinAt
    g s (fderiv ℝ g) (fun x hx => (hd x hx).hasFDerivAt.hasFDerivWithinAt) r hr
  refine ⟨fun n => s ∩ t n,fun n => hs.inter (hme n),fun i j hij => (hdis hij).mono inter_subset_right inter_subset_right,?_,?_⟩
  · ext x
    simp only [mem_iUnion,mem_inter_iff]
    exact ⟨fun ⟨_,h,_⟩ => h,fun hx => (mem_iUnion.mp (hcov hx)).imp (fun _ h => ⟨hx,h⟩)⟩
  · intro n
    rcases eq_empty_or_nonempty s with he | he
    · simp [he]
    obtain ⟨y,hy,heq⟩ := hran he n
    exact hi (A n) _ (heq ▸ hn y hy) (haps n)

end FIFN.Euclidean
