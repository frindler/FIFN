module
public import FIFN.Statements
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Uniqueness of the exit face for a generic radial centre

For a fixed interior point of a box, equality of the two exit ratios for
distinct coordinate directions is an affine hyperplane in the space of centres.
Fubini gives a common choice for countably many measures, including the area
measures of all the parametrizations of a rectifiable current.
-/
@[expose] public section
noncomputable section
open scoped Classical ENNReal Topology
open Set Filter MeasureTheory
namespace FIFN.Euclidean

/-- Cross multiplication of the exit ratios for the faces at coordinates
`s` and `t`. This expression is affine in the centre `a`. -/
def exitDifference {d} (i j : Fin d) (s t : ℝ) (x a : E d) : ℝ :=
  (x i-a i)*(t-a j) - (x j-a j)*(s-a i)

private theorem exceptional_centres_null {d} {i j : Fin d} (hij : i ≠ j)
    {s t : ℝ} (x : E d) (hx : x i ≠ s) :
    volume {a : E d | exitDifference i j s t x a = 0} = 0 := by
  let A : AffineSubspace ℝ (E d) := {
    carrier := {a | exitDifference i j s t x a = 0}
    smul_vsub_vadd_mem' := by
      intro c p q r hp hq hr
      change exitDifference i j s t x (c • (p-q)+r) = 0
      change exitDifference i j s t x p = 0 at hp
      change exitDifference i j s t x q = 0 at hq
      change exitDifference i j s t x r = 0 at hr
      change (x i-(c*(p i-q i)+r i))*(t-(c*(p j-q j)+r j)) -
        (x j-(c*(p j-q j)+r j))*(s-(c*(p i-q i)+r i)) = 0
      unfold exitDifference at hp hq hr
      linear_combination c*hp - c*hq + hr }
  apply Measure.addHaar_affineSubspace volume A
  intro h
  have hmem (a : E d) : exitDifference i j s t x a = 0 := show a ∈ A from h ▸ mem_univ a
  have h₀ := hmem 0
  have h₁ := hmem (EuclideanSpace.single j 1)
  simp [exitDifference,hij] at h₀ h₁
  exact hx (by linarith)

/-- For almost every centre, two distinct faces have unequal exit ratios at
almost every point away from the first face plane. -/
theorem ae_exitDifference_ne_zero {d} (μ : Measure (E d)) [SFinite μ] {i j : Fin d}
    (hij : i ≠ j) (s t : ℝ) : ∀ᵐ a ∂volume, ∀ᵐ x ∂μ,
      x i ≠ s → exitDifference i j s t x a ≠ 0 := by
  apply (Measure.ae_ae_comm (μ := volume) (ν := μ) ?_).mpr
  · apply Eventually.of_forall
    intro x
    by_cases hx : x i = s
    · simp [hx]
    · apply ae_iff.mpr
      simpa [hx] using exceptional_centres_null hij (s := s) (t := t) x hx
  · have hc : Continuous (fun p : E d × E d => exitDifference i j s t p.2 p.1) := by
      unfold exitDifference; fun_prop
    have hm : MeasurableSet {p : E d × E d | p.2 i = s} :=
      (isClosed_eq (show Continuous (fun p : E d × E d => p.2 i) by fun_prop) continuous_const).measurableSet
    convert! hm.union ((isClosed_eq hc (continuous_const (y := (0:ℝ)))).measurableSet.compl) using 1
    ext p
    simp [imp_iff_not_or]

/-- All the face choices and all the chart measures may use the same centre. -/
theorem ae_unique_radial_faces {d} (μ : ℕ → Measure (E d)) [∀ n, SFinite (μ n)]
    (side : Fin d → Bool → ℝ) :
    ∀ᵐ a ∂volume, ∀ n, ∀ᵐ x ∂μ n, ∀ (i j : Fin d) (e e' : Bool),
      i ≠ j → x i ≠ side i e → exitDifference i j (side i e) (side j e') x a ≠ 0 := by
  have h (n) (i j : Fin d) (e e' : Bool) :
      ∀ᵐ a ∂volume, ∀ᵐ x ∂μ n, i ≠ j → x i ≠ side i e →
        exitDifference i j (side i e) (side j e') x a ≠ 0 := by
    by_cases hij : i = j
    · simp [hij]
    · filter_upwards [ae_exitDifference_ne_zero (μ n) hij (side i e) (side j e')] with a ha
      filter_upwards [ha] with x hx
      exact fun _ => hx
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun i => ae_all_iff.mpr
    (fun j => ae_all_iff.mpr (fun e => ae_all_iff.mpr (h n i j e)))))] with a ha
  intro n
  exact ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ae_all_iff.mpr
    (fun e => ae_all_iff.mpr (ha n i j e))))

end FIFN.Euclidean
