module

public import FIFN.Proofs.Slicing.GraphPatch
public import FIFN.Proofs.Slicing.SliceKernel

/-! # Decomposition of the time-transverse part into countably many graphs -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open MeasureTheory Set Filter Function
namespace FIFN.Euclidean

theorem timeWedge_horizontal {d k} (w : Covector d k) (v : Fin (k+1) → E (d+1))
    (h : ∀ i, v i 0=0) : timeWedge d k w v=0 := by
  change ContinuousAlternatingMap.alternatizeUncurryFin ((timeCoord d).smulRight (liftSpatialForm d k w)) v = _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_eq_zero; intro i _
  change _ • ((v i 0) * _) = 0
  rw [h i,zero_mul,smul_zero]

structure GraphPresentation {d k} (S : Functional (d+1) (k+1)) where
  charts : ChartFamily (d+1) (k+1)
  space : ℕ → E (k+1) → E d
  lipschitz : ∀ i, ∃ L, LipschitzWith L (space i)
  isGraph : ∀ i, charts.chart i = timeGraph (space i)
  eval_strip : ∀ t n (ω : Test d k), charts.current (stripTest t n ω) = S (stripTest t n ω)

theorem exists_graphPresentation {d k} {S : Functional (d+1) (k+1)} (h : integerRectifiable S) :
    Nonempty (GraphPresentation S) := by
  obtain ⟨p,rfl⟩ := exists_chartFamily h
  let I := Fin (k+1) × ℕ
  choose B hBm hD hcover hR using fun i => transverse_partition (p.chart i)
  let patch (i : ℕ) (a : I) := graph_patch (p.chart i) (p.lipschitz i).choose_spec (p.weight i) (p.weight_integrable i)
    (p.area_integrable i) a.1 (B i a.1 a.2) (hBm i a.1 a.2) (hR i a.1 a.2).1
    (hR i a.1 a.2).2.choose (hR i a.1 a.2).2.choose_spec.1.choose_spec (hR i a.1 a.2).2.choose_spec.2
  choose G m hG hw hA harea hev using patch
  let J := ℕ × I
  let e : ℕ ≃ J := Classical.choice inferInstance
  let ar (j : J) := ∫ x, paramArea (timeGraph (G j.1 j.2)) (m j.1 j.2) x
  have hpos (j : J) : 0≤ ar j := integral_nonneg fun x => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hasArea (i) : HasSum (fun a : I => ar (i,a))
      (∫ x in ⋃ a : I, B i a.1 a.2, paramArea (p.chart i) (p.weight i) x) :=
    (hasSum_integral_iUnion (fun a : I => hBm i a.1 a.2) (hD i) (p.area_integrable i).integrableOn).congr_fun
      (fun a => harea i a)
  have hs : Summable ar := (summable_prod_of_nonneg hpos).mpr ⟨fun i => (hasArea i).summable,
    p.area_summable.of_nonneg_of_le (fun i => tsum_nonneg (fun a => hpos (i,a))) (fun i => by
      rw [(hasArea i).tsum_eq]; exact setIntegral_le_integral (p.area_integrable i)
        (Eventually.of_forall fun x => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))⟩
  let q : ChartFamily (d+1) (k+1) :=
    ⟨fun j => timeGraph (G (e j).1 (e j).2),fun j => m (e j).1 (e j).2,fun j => timeGraph_lipschitz (hG _ _).choose_spec,
      fun j => hw _ _,fun j => hA _ _,e.summable_iff.mpr hs⟩
  refine ⟨⟨q,fun j => G (e j).1 (e j).2,fun j => hG _ _,fun _ => rfl,?_⟩⟩
  intro t n ω
  let η := stripTest t n ω
  let F (j : J) := ∫ y, (m j.1 j.2 y : ℝ)*η.val (timeGraph (G j.1 j.2) y) (frame (timeGraph (G j.1 j.2)) y)
  have hF : Summable F := e.summable_iff.mp (q.integrand_summable η)
  have hi (i : ℕ) : HasSum (fun a : I => F (i,a)) (∫ x, p.integrand η i x) := by
    let U := ⋃ a : I, B i a.1 a.2
    have he : (∫ x in U, p.integrand η i x) = ∫ x, p.integrand η i x := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [(p.lipschitz i).choose_spec.ae_differentiableAt] with x hx ho
      have hn (j) : frame (p.chart i) x j 0 = 0 := by
        by_contra h
        obtain ⟨b,r,hb⟩ := (hcover i x).mpr ⟨hx,j,h⟩
        exact ho (mem_iUnion.mpr ⟨(b,r),hb⟩)
      change (p.weight i x : ℝ)*(_ * timeWedge d k _ (frame (p.chart i) x))=0
      rw [timeWedge_horizontal _ _ hn,mul_zero,mul_zero]
    rw [←he]
    apply (hasSum_integral_iUnion (fun a : I => hBm i a.1 a.2) (hD i) (p.integrand_integrable η i).integrableOn).congr_fun
    exact fun a => hev i a η
  change ∑' j, F (e j) = ∑' i, ∫ x, p.integrand η i x
  rw [e.tsum_eq,hF.tsum_prod]
  exact tsum_congr fun i => (hi i).tsum_eq

end FIFN.Euclidean
