module

public import FIFN.Proofs.Slicing.CylinderBoundary
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Local vanishing of currents extends to compactly supported test forms -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace FIFN.Euclidean

def multiplyTest {d k} (g : E d → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (ω : Test d k) : Test d k :=
  ⟨fun x => g x • ω.val x,hg.smul ω.property.1,(ω.property.2 : HasCompactSupport ω.val).smul_left (f := g)⟩

theorem eval_zero_off_support {d k} (T : Functional d k) (ω : Test d k)
    (hd : Disjoint (tsupport ω.val) (support T)) : T ω = 0 := by
  let K := tsupport ω.val
  have pick (x : K) : ∃ (V : Set (E d)) (g : E d → ℝ), IsOpen V ∧ (x:E d)∈V ∧
      ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ y∈V, g y=1) ∧
      ∀ η : Test d k, tsupport η.val ⊆ tsupport g → T η=0 := by
    obtain ⟨U,hU,hxU,hvan⟩ := (notMem_support_iff T x).mp (Set.disjoint_left.mp hd x.property)
    obtain ⟨b,hb,_,hbsm,_,hbx⟩ := exists_contDiff_tsupport_subset (n := (⊤:ℕ∞)) (hU.mem_nhds hxU)
    let g (y : E d) := Real.smoothTransition (2*b y)
    refine ⟨{y | (1:ℝ)/2<b y},g,isOpen_lt continuous_const hbsm.continuous,by change _ < b x; rw [hbx]; norm_num,
      Real.smoothTransition.contDiff.comp (contDiff_const.mul hbsm),?_,?_⟩
    · intro y hy; exact Real.smoothTransition.one_of_one_le (by change 1/2<b y at hy; linarith)
    · intro η hη
      apply hvan η (hη.trans ((closure_mono ?_).trans hb))
      intro y hy hzero
      apply hy
      simp [g,show b y=0 from hzero]
  choose V g hVo hxV hsm hone hvan using pick
  obtain ⟨s,hs⟩ := ω.property.2.elim_finite_subcover V hVo (fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,hxV _⟩)
  let m (a : Finset K) (x : E d) := ∏ i ∈ a, (1-g i x)
  have hm (a : Finset K) : ContDiff ℝ (⊤:ℕ∞) (m a) := by
    induction a using Finset.induction_on with
    | empty => simpa [m] using (contDiff_const (c := (1:ℝ)) (E := E d) (𝕜 := ℝ))
    | @insert i a hi ih =>
      simpa only [m,Finset.prod_insert hi] using (contDiff_const.sub (hsm i)).mul ih
  have step (a : Finset K) : T (multiplyTest (m a) (hm a) ω) = T ω := by
    induction a using Finset.induction_on with
    | empty => congr 1; apply Subtype.ext; funext x; simp [multiplyTest,m]
    | @insert i a hia ih =>
      let η := multiplyTest (m a) (hm a) ω
      let ξ := multiplyTest (g i) (hsm i) η
      have hξ : T ξ=0 := hvan i ξ (tsupport_smul_subset_left _ _)
      have e : multiplyTest (m (insert i a)) (hm _) ω = η-ξ := by
        apply Subtype.ext; funext x; ext v
        change m (insert i a) x * ω.val x v = m a x * ω.val x v - g i x * (m a x * ω.val x v)
        simp only [m,Finset.prod_insert hia]; ring
      rw [e,eval_test_sub,hξ,sub_zero]; exact ih
  have H : multiplyTest (m s) (hm s) ω = 0 := by
    apply Subtype.ext; funext x
    change m s x • ω.val x = 0
    by_cases hx : x ∈ K
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
      obtain ⟨hi',hxi⟩ := mem_iUnion.mp hi
      have hz : m s x=0 := Finset.prod_eq_zero hi' (sub_eq_zero.mpr (hone i x hxi).symm)
      simp [hz]
    · have hz : ω.val x=0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
      simp [hz]
  simpa only [H,map_zero] using (step s).symm

end FIFN.Euclidean
