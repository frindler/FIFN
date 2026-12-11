module

public import FIFN.Proofs.Currents.SmoothPush
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # A finite measure controlling the action of a normal current on forms

On a compact ball, extend the scalar action of the current to a positive functional
on pairs of forms and continuous functions, ordered by pointwise domination of the
form norm. The representing measure has total mass exactly equal to the dual mass.
-/
@[expose] public section
noncomputable section
open scoped Classical ENNReal Topology CompactlySupported
open Set MeasureTheory Filter
namespace FIFN.Euclidean

private theorem eval_bound_on_ball {d k} (T : Functional d k) (hn : normal T) :
    ∃ r : ℝ, 0 < r ∧ ∀ (ω : Test d k) (c : ℝ), 0 ≤ c →
      (∀ x ∈ Metric.closedBall (0 : E d) r, ‖ω.val x‖ ≤ c) →
      |T ω| ≤ (mass T).toReal * c := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_ball (0 : E d)).mp (support_compact hn).isBounded
  let b : ContDiffBump (0 : E d) := ⟨|r|+1,|r|+2,by positivity,by linarith⟩
  refine ⟨b.rOut,b.rOut_pos,?_⟩
  intro ω c h₀ hω
  let η := multiplyTest (b : E d → ℝ) b.contDiff ω
  have he : T η = T ω := by
    apply eval_eq_of_local
    intro x hx
    have H := b.eventuallyEq_one_of_mem_ball (x := x)
      ((show dist x 0 < r from hr hx).trans (show r < |r|+1 by linarith [le_abs_self r]))
    filter_upwards [H] with y hy
    change b y • ω.val y = ω.val y
    rw [show b y = 1 from hy,one_smul]
  rw [←he]
  apply abs_eval_le (mass_finite hn) η h₀
  intro x
  change ‖b x • ω.val x‖ ≤ c
  by_cases hx : x ∈ Metric.closedBall (0 : E d) b.rOut
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans (hω x hx)
  · rw [b.zero_of_le_dist (le_of_not_ge hx),zero_smul,norm_zero]; exact h₀

set_option backward.isDefEq.respectTransparency false in
private theorem dominated_on_compact {d k} (T : Functional d k) {K : Set (E d)}
    (hK : IsCompact K) (x₀ : K) (M : ℝ)
    (hb : ∀ (ω : Test d k) (c : ℝ), 0 ≤ c → (∀ x : K, ‖ω.val x‖ ≤ c) → |T ω| ≤ M*c) :
    ∃ μ : Measure K, IsFiniteMeasure μ ∧ (μ univ).toReal = M ∧
      ∀ ω : Test d k, |T ω| ≤ ∫ x : K, ‖ω.val x‖ ∂μ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let W := Test d k × C(K, ℝ)
  let cone : PointedCone ℝ W := {
    carrier := {p | ∀ x : K, ‖p.1.val x‖ ≤ p.2 x}
    zero_mem' := by intro x; simp
    add_mem' := by
      intro p q hp hq x
      exact (norm_add_le _ _).trans (add_le_add (hp x) (hq x))
    smul_mem' := by
      rintro ⟨c,hc⟩ p hp x
      change ‖c • p.1.val x‖ ≤ c * p.2 x
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (hp x) hc }
  let S : Submodule ℝ W := {
    carrier := {p | ∀ x : K, p.2 x = p.2 x₀}
    zero_mem' := fun _ => rfl
    add_mem' := fun hp hq x => congrArg₂ (·+·) (hp x) (hq x)
    smul_mem' := fun c p hp x => congrArg (c*·) (hp x) }
  let F : W →ₗ[ℝ] ℝ := {
    toFun := fun p => T p.1 + M*p.2 x₀
    map_add' := fun p q => by change T (p.1+q.1) + M*(p.2 x₀+q.2 x₀) = _; rw [map_add]; ring
    map_smul' := fun c p => by change T (c • p.1) + M*(c*p.2 x₀) = c*(T p.1 + M*p.2 x₀); rw [map_smul]; ring }
  obtain ⟨A,hA,hpos⟩ := riesz_extension (E := W) cone (F.toPMap S) (by
    rintro ⟨p,hp⟩ hpc
    have H := hb p.1 (p.2 x₀) ((norm_nonneg _).trans (hpc x₀)) (fun x => (hpc x).trans_eq (hp x))
    change 0 ≤ T p.1 + M*p.2 x₀
    linarith [neg_abs_le (T p.1)]) (by
    intro w
    let v : W := (-w.1,ContinuousMap.const K ‖w.2‖)
    refine ⟨⟨v,fun _ => rfl⟩,fun x => ?_⟩
    change ‖-w.1.val x + w.1.val x‖ ≤ ‖w.2‖ + w.2 x
    have H := w.2.norm_coe_le_norm x
    rw [neg_add_cancel,norm_zero]
    linarith [neg_abs_le (w.2 x),Real.norm_eq_abs (w.2 x)])
  have hconst (ω : Test d k) (c : ℝ) :
      A (ω,ContinuousMap.const K c) = T ω + M*c := hA ⟨_,fun _ => rfl⟩
  let L : C_c(K,ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun g => A (0,g.toContinuousMap)
    map_add' := fun f g => by
      rw [←map_add]; apply congrArg A; exact Prod.ext (zero_add _).symm rfl
    map_smul' := fun c f => by
      rw [←map_smul]; apply congrArg A; exact Prod.ext (smul_zero _).symm rfl }
  let Λ := PositiveLinearMap.mk₀ L (fun g hg => hpos _ (fun x => by change ‖(0 : Covector d k)‖ ≤ g x; simpa using hg x))
  let μ := RealRMK.rieszMeasure Λ
  have : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (RealRMK.rieszMeasure Λ))
  refine ⟨μ,inferInstance,?_,?_⟩
  · let c : C_c(K,ℝ) := CompactlySupportedContinuousMap.continuousMapEquiv (ContinuousMap.const K (1:ℝ))
    have H := RealRMK.integral_rieszMeasure Λ c
    change (∫ _ : K, (1:ℝ) ∂μ) = A (0,ContinuousMap.const K 1) at H
    rw [hconst] at H
    simpa [Measure.real] using H
  · intro ω
    let g : C(K,ℝ) := ⟨fun x => ‖ω.val x‖,(ω.property.1.continuous.comp continuous_subtype_val).norm⟩
    let c := CompactlySupportedContinuousMap.continuousMapEquiv g
    have H := RealRMK.integral_rieszMeasure Λ c
    change (∫ x : K, ‖ω.val x‖ ∂μ) = A (0,g) at H
    have hω : A (ω,0) = T ω := by simpa using hconst ω 0
    have hplus : 0 ≤ A (ω,0) + A (0,g) := by
      rw [←map_add]; exact hpos _ (fun x => by change ‖ω.val x + 0‖ ≤ 0 + ‖ω.val x‖; simp)
    have hminus : 0 ≤ -A (ω,0) + A (0,g) := by
      rw [←map_neg,←map_add]; exact hpos _ (fun x => by change ‖-ω.val x + 0‖ ≤ -0 + ‖ω.val x‖; simp)
    rw [H,abs_le]
    constructor <;> linarith

/-- Every compact normal Euclidean current admits a finite controlling Borel measure
of total mass equal to its mass. This applies also to diffuse normal currents. -/
theorem exists_massMeasure {d k} (T : Functional d k) (hn : normal T) :
    ∃ μ : Measure (E d), IsFiniteMeasure μ ∧ μ univ = mass T ∧
      ∀ ω : Test d k, |T ω| ≤ ∫ x, ‖ω.val x‖ ∂μ := by
  obtain ⟨r,hr,hb⟩ := eval_bound_on_ball T hn
  let K := Metric.closedBall (0 : E d) r
  obtain ⟨μ,hfin,hμ,hT⟩ := dominated_on_compact T (isCompact_closedBall (0:E d) r)
    ⟨0,Metric.mem_closedBall_self hr.le⟩ _ (fun ω c hc h => hb ω c hc (fun x hx => h ⟨x,hx⟩))
  let : IsFiniteMeasure μ := hfin
  refine ⟨μ.map (Subtype.val : K → E d),inferInstance,?_,fun ω => ?_⟩
  · rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,
      ←ENNReal.ofReal_toReal (measure_ne_top μ univ),hμ,ENNReal.ofReal_toReal (mass_finite hn)]
  · rw [integral_map measurable_subtype_coe.aemeasurable ω.property.1.continuous.norm.aestronglyMeasurable]
    exact hT ω

end FIFN.Euclidean
