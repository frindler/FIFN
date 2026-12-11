module
public import FIFN.Proofs.Deformation.RelativeDeformationLimit

/-! # Selecting parametrizations on regions of local stabilization

On each regular piece a late smooth deformation already gives a Lipschitz
parametrization of the limit. A measurable partition selects the first such
piece. The area majorant is split on the same partition, preserving its sum.
-/
@[expose] public section
noncomputable section
open scoped BigOperators Classical NNReal Topology
open Set Filter MeasureTheory
namespace FIFN.Euclidean

/-- At every point of this Borel set, each stage from `j` onward equals stage
`j` on a neighbourhood. The neighbourhood may depend on the stage. -/
def stableDeformationSet {d} (f : ℕ → E d → E d) (j : ℕ) :
    Set (E d) := ⋂ n : ℕ, ⋂ (_ : j ≤ n), interior {x | f n x = f j x}

theorem stableDeformationSet_at {d} {f : ℕ → E d → E d} {j : ℕ} {x : E d}
    (hx : x ∈ stableDeformationSet f j) {n : ℕ} (hn : j ≤ n) : f n =ᶠ[𝓝 x] f j := by
  exact mem_interior_iff_mem_nhds.mp (mem_iInter.mp (mem_iInter.mp hx n) hn)

namespace ChartFamily

theorem exists_rectifiable_of_stable_stages {d k} (p : ChartFamily d k) (hm : mass p.current ≠ ⊤)
    (b : ContDiffBump (0:E d)) (hone : ∀ i x, p.weight i x ≠ 0 → b (p.chart i x) = 1)
    (f : ℕ → E d → E d) (hf : ∀ n, ContDiff ℝ (⊤:ℕ∞) (f n))
    (hL : ∀ n, ∃ L, LipschitzWith L (f n))
    (hreg : ∀ i, ∀ᵐ x ∂volume, p.weight i x ≠ 0 → ∃ j, p.chart i x ∈ stableDeformationSet f j)
    (r : ℝ≥0) (hr : ∀ n x, ‖f n x-x‖ ≤ r)
    (D : ℕ → E k → ℝ) (hD : ∀ i, Integrable (D i)) (hDs : Summable fun i => ∫ x, D i x)
    (hB : ∀ n i, ∀ᵐ x ∂volume,
      (max 1 ‖fderiv ℝ (f n) (p.chart i x)‖)^k * paramArea (p.chart i) (p.weight i) x ≤ D i x) :
    ∃ (U : Functional d k) (H : Functional d (k+1)), integerRectifiable U ∧ integerRectifiable H ∧
      (∀ ω, Tendsto (fun n => pushWithCut _ (hf n) b b.contDiff b.hasCompactSupport p.current ω) atTop (𝓝 (U ω))) ∧
      (∀ ω, Tendsto (fun n => straightHomotopy (hf n) b p.current hm ω) atTop (𝓝 (H ω))) := by
  let V j := stableDeformationSet f j
  let t (j : ℕ) := (V j) ∪ (⋃ n, V n)ᶜ
  have hV j : MeasurableSet (V j) := MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => isOpen_interior.measurableSet
  have ht j : MeasurableSet (t j) := (hV j).union (MeasurableSet.iUnion hV).compl
  have cover (y : E d) : ∃ j, y ∈ t j := by
    by_cases h : ∃ n, y ∈ V n
    · obtain ⟨n,hn⟩ := h; exact ⟨n,Or.inl hn⟩
    · exact ⟨0,Or.inr (by simpa using h)⟩
  let idx y := Nat.find (cover y)
  have midx : Measurable idx := measurable_find cover ht
  let code i := idx ∘ p.chart i
  obtain ⟨q,hq,hpair⟩ := p.exists_partition_charts code (fun i => midx.comp (p.lipschitz i).choose_spec.continuous.measurable)
  let s i j := {x | code i x = j}
  have hs i j : MeasurableSet (s i j) := (midx.comp (p.lipschitz i).choose_spec.continuous.measurable) (measurableSet_singleton j)
  let e := Nat.pairEquiv.symm
  let G (n : ℕ) := f (e n).2 ∘ p.chart (e n).1
  let A (ij : ℕ × ℕ) := ∫ x in s ij.1 ij.2, D ij.1 x
  have hsum (i) : HasSum (fun j => A (i,j)) (∫ x, D i x) := by
    have hd : Pairwise (Function.onFun Disjoint (s i)) := fun j l hjl => disjoint_left.mpr fun _ hx hy => hjl (hx.symm.trans hy)
    have hu : ⋃ j, s i j = univ := by ext x; simp [s]
    simpa only [hu,setIntegral_univ,A] using hasSum_integral_iUnion (hs i) hd (hD i).integrableOn
  have hpos i : ∀ᵐ x ∂volume, 0 ≤ D i x := (hB 0 i).mono fun x hx => le_trans
    (mul_nonneg (pow_nonneg (le_max_of_le_left zero_le_one) _) (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))) hx
  have hsA : Summable A := (summable_prod_of_nonneg (fun ij => integral_nonneg_of_ae
    (ae_restrict_of_ae (hpos ij.1)))).mpr ⟨fun i => (hsum i).summable,hDs.congr fun i => (hsum i).tsum_eq.symm⟩
  let D' (n : ℕ) := (s (e n).1 (e n).2).indicator (D (e n).1)
  have hDs' : Summable fun n => ∫ x, D' n x := (e.summable_iff.mpr hsA).congr
    fun n => (integral_indicator (hs (e n).1 (e n).2)).symm
  have hq1 i j : q.chart (Nat.pair i j) = p.chart i := (hpair i j).1
  have hq2 i j : q.weight (Nat.pair i j) = (s i j).indicator (p.weight i) := (hpair i j).2
  have hactive {i j x} (h : q.weight (Nat.pair i j) x ≠ 0) : x ∈ s i j ∧ p.weight i x ≠ 0 := by
    rw [hq2] at h
    by_cases hx : x ∈ s i j <;> simp_all [indicator]
  have hE i j : e (Nat.pair i j) = (i,j) := Nat.unpair_pair i j
  have hon n x (hw : q.weight n x ≠ 0) : b (q.chart n x) = 1 := by
    obtain ⟨⟨i,j⟩,rfl⟩ := Nat.pairEquiv.surjective n
    simp only [Nat.pairEquiv_apply,Function.uncurry_apply_pair] at *
    rw [hq1]; exact hone _ _ (hactive hw).2
  have hlim n : ∀ᵐ x ∂volume, q.weight n x ≠ 0 →
      Tendsto (fun m => f m (q.chart n x)) atTop (𝓝 (G n x)) ∧
      Tendsto (fun m => frame (f m ∘ q.chart n) x) atTop (𝓝 (frame (G n) x)) := by
    obtain ⟨⟨i,j⟩,rfl⟩ := Nat.pairEquiv.surjective n
    simp only [Nat.pairEquiv_apply,Function.uncurry_apply_pair] at *
    filter_upwards [hreg i] with x hx
    intro hw
    obtain ⟨hcode,hw'⟩ := hactive hw
    obtain ⟨j',hj'⟩ := hx hw'
    have hspec := Nat.find_spec (cover (p.chart i x))
    change idx (p.chart i x) = j at hcode
    change p.chart i x ∈ t (idx (p.chart i x)) at hspec
    rw [hcode] at hspec
    have hV : p.chart i x ∈ V j := hspec.resolve_right (fun h => h (mem_iUnion_of_mem j' hj'))
    change Tendsto (fun m => f m (q.chart (Nat.pair i j) x)) _ _ ∧ _
    simp only [G,hE,hq1]
    constructor
    · apply tendsto_const_nhds.congr'
      exact (eventually_ge_atTop j).mono fun m hm => (stableDeformationSet_at hV hm).eq_of_nhds.symm
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop j] with m hm
      have he := (stableDeformationSet_at hV hm).comp_tendsto ((p.lipschitz i).choose_spec.continuous.tendsto x)
      funext v
      exact congrArg (fun L : E k →L[ℝ] E d => L (EuclideanSpace.single v 1)) he.fderiv_eq.symm
  have hbound m n : ∀ᵐ x ∂volume,
      (max 1 ‖fderiv ℝ (f m) (q.chart n x)‖)^k * paramArea (q.chart n) (q.weight n) x ≤ D' n x := by
    obtain ⟨⟨i,j⟩,rfl⟩ := Nat.pairEquiv.surjective n
    simp only [Nat.pairEquiv_apply,Function.uncurry_apply_pair] at *
    filter_upwards [hB m i] with x hx
    simp only [hq1,hq2,D',hE]
    by_cases hu : x ∈ s i j <;> simp_all [paramArea,indicator]
  have H := q.exists_rectifiable_endpoint_and_sweep (hq ▸ hm) b hon f hf G
    (fun n => ⟨_,(hL _).choose_spec.comp (p.lipschitz _).choose_spec⟩) hlim r
    (fun n i x _ => hr n _) D' (fun n => (hD _).indicator (hs _ _)) hDs' hbound
  simpa only [hq] using H

end ChartFamily
end FIFN.Euclidean
