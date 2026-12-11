module

public import FIFN.Proofs.Currents.JacobianPieces
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Globally Lipschitz inverse charts on the regular pieces of a parametrization -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical NNReal
open MeasureTheory Set Function
namespace FIFN.Euclidean

private theorem inverse_chart_radius {k} (g : E k → E k) (A : E k →L[ℝ] E k) :
    ∃ r : ℝ≥0, r≠0 ∧ ∀ s, A.det ≠ 0 → ApproximatesLinearOn g A s r → ∃ K, AntilipschitzWith K (s.domRestrict g) := by
  rcases subsingleton_or_nontrivial (E k) with he | he
  · exact ⟨1,one_ne_zero,fun _ _ _ => ⟨1,AntilipschitzWith.of_subsingleton⟩⟩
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
  exact ⟨_,hse.antilipschitz (Or.inr (by
    change N⁻¹/2 < N⁻¹
    exact div_lt_self (inv_pos.mpr (pos_iff_ne_zero.mpr hN)) (by norm_num)))⟩

/-- A measurable nonsingular differentiability set can be partitioned into
countably many Borel sets on each of which the map is injective. -/
theorem regular_inverse_partition {k} (g : E k → E k) {s : Set (E k)} (hs : MeasurableSet s)
    (hd : ∀ x∈s, DifferentiableAt ℝ g x) (hn : ∀ x∈s, (fderiv ℝ g x).det ≠ 0) :
    ∃ B : ℕ → Set (E k), (∀ n, MeasurableSet (B n)) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (⋃ n, B n) = s ∧ ∀ n, ∃ (v : E k → E k) (K : ℝ≥0), LipschitzWith K v ∧ LeftInvOn v g (B n) := by
  choose r hr hi using inverse_chart_radius g
  obtain ⟨t,A,hdis,hme,hcov,haps,hran⟩ := exists_partition_approximatesLinearOn_of_hasFDerivWithinAt
    g s (fderiv ℝ g) (fun x hx => (hd x hx).hasFDerivAt.hasFDerivWithinAt) r hr
  refine ⟨fun n => s ∩ t n,fun n => hs.inter (hme n),fun i j hij => (hdis hij).mono inter_subset_right inter_subset_right,?_,?_⟩
  · ext x
    simp only [mem_iUnion,mem_inter_iff]
    exact ⟨fun ⟨_,h,_⟩ => h,fun hx => (mem_iUnion.mp (hcov hx)).imp (fun _ h => ⟨hx,h⟩)⟩
  · intro n
    rcases eq_empty_or_nonempty s with he | he
    · exact ⟨0,0,LipschitzWith.const 0,fun _ h => (he ▸ h.1 : _ ∈ (∅ : Set (E k))).elim⟩
    obtain ⟨y,hy,heq⟩ := hran he n
    let u := s ∩ t n
    obtain ⟨K,hK⟩ := hi (A n) u (heq ▸ hn y hy) (haps n)
    have hj : InjOn g u := fun a ha b hb he => congrArg Subtype.val (hK.injective (a₁ := ⟨a,ha⟩) (a₂ := ⟨b,hb⟩) he)
    let v := invFunOn g u
    have hv : LipschitzOnWith K v (g '' u) := by
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      rw [show v (g a) = a from hj.leftInvOn_invFunOn ha,show v (g b) = b from hj.leftInvOn_invFunOn hb]
      exact hK ⟨a,ha⟩ ⟨b,hb⟩
    obtain ⟨v',hv',he'⟩ := hv.extend_finite_dimension
    exact ⟨v',_,hv',fun x hx => (he' (mem_image_of_mem g hx)).symm.trans (hj.leftInvOn_invFunOn hx)⟩

end FIFN.Euclidean
