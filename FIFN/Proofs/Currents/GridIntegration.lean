module

public import FIFN.Proofs.Currents.Calibration
public import FIFN.Proofs.Cubical.GridDeformation
public import Mathlib.MeasureTheory.Function.Jacobian

/-! # Invariance of cubical currents under dyadic subdivision -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
open Set MeasureTheory BoxIntegral
namespace FIFN.Euclidean

private def wholeBox (k : ℕ) : Box (Fin k) := ⟨0,1,fun _ => zero_lt_one⟩

private def childBox {k} (t : Fin k → Fin 2) : Box (Fin k) :=
  ⟨fun i => (t i : ℝ)/2,fun i => ((t i : ℝ)+1)/2,fun i => by linarith⟩

def childParam {k} (t : Fin k → Fin 2) (x : Coordinates k) : Coordinates k :=
  fun i => (x i + (t i : ℝ))/2

private theorem children_cover (k) : (⋃ t : Fin k → Fin 2, (childBox t : Set (Coordinates k))) =
    (wholeBox k : Set (Coordinates k)) := by
  ext x
  constructor
  · intro h
    obtain ⟨t,ht⟩ := mem_iUnion.mp h
    intro i
    have hi := ht i
    change (t i : ℝ)/2 < x i ∧ x i ≤ ((t i : ℝ)+1)/2 at hi
    change 0 < x i ∧ x i ≤ 1
    generalize ht' : t i = a at hi
    fin_cases a <;> norm_num at hi <;> constructor <;> linarith
  · intro h
    let t (i : Fin k) : Fin 2 := if x i ≤ 1/2 then 0 else 1
    apply mem_iUnion.mpr ⟨t,?_⟩
    intro i
    have hi : 0 < x i ∧ x i ≤ 1 := h i
    change ((t i : Fin 2) : ℝ)/2 < x i ∧ x i ≤ ((t i : ℝ)+1)/2
    dsimp [t]; split <;> norm_num <;> constructor <;> linarith

private theorem children_disjoint (k) : Pairwise (fun t u : Fin k → Fin 2 =>
    Disjoint (childBox t : Set (Coordinates k)) (childBox u)) := by
  intro t u hn
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hn
  funext i
  have ha := hx i
  have hb := hy i
  change (t i : ℝ)/2 < x i ∧ x i ≤ ((t i : ℝ)+1)/2 at ha
  change (u i : ℝ)/2 < x i ∧ x i ≤ ((u i : ℝ)+1)/2 at hb
  generalize t i = a at *
  generalize u i = b at *
  fin_cases a <;> fin_cases b <;> norm_num at * <;> linarith

private theorem child_image {k} (t : Fin k → Fin 2) :
    childParam t '' coordBox k = (childBox t).Icc := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    constructor <;> intro i
    · have := hy.1 i; change (0:ℝ) ≤ y i at this
      change (t i : ℝ)/2 ≤ (y i + (t i : ℝ))/2; linarith
    · have := hy.2 i; change y i ≤ 1 at this
      change (y i + (t i : ℝ))/2 ≤ ((t i : ℝ)+1)/2; linarith
  · intro hx
    refine ⟨fun i => 2*x i - (t i : ℝ),⟨?_,?_⟩,?_⟩
    · intro i; have h := hx.1 i; change (t i : ℝ)/2 ≤ x i at h
      change 0 ≤ 2*x i-_; linarith
    · intro i; have h := hx.2 i; change x i ≤ ((t i : ℝ)+1)/2 at h
      change 2*x i-_ ≤ 1; linarith
    · funext i; dsimp [childParam]; ring

theorem integral_dyadic_children {k} (f : Coordinates k → ℝ) (hf : Continuous f) :
    (∫ x in coordBox k, f x) =
      ∑ t : Fin k → Fin 2, ((1/2 : ℝ)^k * ∫ x in coordBox k, f (childParam t x)) := by
  change (∫ x in (wholeBox k).Icc, f x) = _
  rw [← setIntegral_congr_set (wholeBox k).coe_ae_eq_Icc,← children_cover]
  rw [integral_iUnion_fintype (fun t => (childBox t).measurableSet_coe) (children_disjoint k)
    (fun t => (hf.continuousOn.integrableOn_compact (childBox t).isCompact_Icc).mono_set (childBox t).coe_subset_Icc)]
  apply Finset.sum_congr rfl
  intro t _
  rw [setIntegral_congr_set (childBox t).coe_ae_eq_Icc,←child_image]
  let L : Coordinates k →L[ℝ] Coordinates k := (1/2:ℝ) • ContinuousLinearMap.id ℝ _
  have hd (x : Coordinates k) : HasFDerivAt (childParam t) L x := by
    convert (L.hasFDerivAt.add_const (fun i => (t i : ℝ)/2)) using 1
    funext y i
    change (y i+_)/2 = (1/2:ℝ)*y i + (t i : ℝ)/2
    ring
  have hj : Function.Injective (childParam t) := by
    intro x y h; funext i
    have he := congrFun h i; dsimp [childParam] at he; linarith
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume (show MeasurableSet (coordBox k) from measurableSet_Icc)
    (fun x _ => (hd x).hasFDerivWithinAt) hj.injOn f]
  have hdet : L.det = (1/2:ℝ)^k := by simp [L,ContinuousLinearMap.det,LinearMap.det_smul]
  simp [hdet,integral_const_mul]

theorem chart_tile_two {d k} (h : ℝ) (Q : Cube d k) (t : Fin k → Fin 2) (x : Coordinates k) :
    chart h (tile 2 Q t) x = chart (2*h) Q (childParam t x) := by
  ext a
  by_cases ha : a ∈ activeAxes Q
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    rw [show Q.dir i = (tile 2 Q t).dir i from rfl,chart_on_axis]
    change _ = chart (2*h) Q (childParam t x) (Q.dir i)
    rw [chart_on_axis]
    change h * (((tile 2 Q t).base (Q.dir i) : ℝ)+x i) = _
    rw [tile_on_axis]
    push_cast
    dsimp [childParam]; ring
  · rw [chart_off_axis h _ _ a (by simpa using ha),chart_off_axis _ _ _ a ha,tile_off_axis _ _ _ ha]
    push_cast; ring

theorem cubeEval_subdivide_two {d k} (h : ℝ) (Q : Cube d k) (ω : Test d k) :
    (∑ t : Fin k → Fin 2, cubeEval h (tile 2 Q t) ω) = cubeEval (2*h) Q ω := by
  let f (x : Coordinates k) := ω.val (chart (2*h) Q x) (cubeFrame Q)
  have hf : Continuous f := (evalFrame (cubeFrame Q)).continuous.comp
    (ω.property.1.continuous.comp (continuous_iff_continuousAt.mpr fun x => (chart_hasFDerivAt (2*h) Q x).continuousAt))
  simp only [cubeEval_coords,chart_tile_two]
  change (∑ t : Fin k → Fin 2, h^k * ∫ x in coordBox k, f (childParam t x)) =
    (2*h)^k * ∫ x in coordBox k, f x
  rw [integral_dyadic_children f hf,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_pow,one_div,inv_pow]
  field_simp

theorem chainCurrent_subdivide_two {d k} (h : ℝ) (P : Chain d k ℝ) :
    chainCurrent h (subdivide 2 P) = chainCurrent (2*h) P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add X Y hx hy => simp [hx,hy]
  | single Q a =>
    rw [subdivide_single,chainCurrent_eq_linearCombination,map_sum,chainCurrent_single]
    ext ω
    simp only [Finsupp.linearCombination_single,LinearMap.sum_apply,LinearMap.smul_apply,
      smul_eq_mul,cubeCurrent,LinearMap.coe_mk,AddHom.coe_mk,←Finset.mul_sum,cubeEval_subdivide_two]

theorem chainCurrent_subdivide_dyadic {d k} (h : ℝ) (n : ℕ) (P : Chain d k ℝ) :
    chainCurrent h (subdivide (2^n) P) = chainCurrent ((2:ℝ)^n*h) P := by
  induction n generalizing h P with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',←subdivide_comp,ih,chainCurrent_subdivide_two,pow_succ']
    congr 1; ring

end FIFN.Euclidean
