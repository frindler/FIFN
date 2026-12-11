module

public import FIFN.Proofs.Currents.ProjectedJacobian
public import FIFN.Proofs.Currents.Integration

/-! # Parametric integrability of a test form with respect to a chart -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical TensorProduct
open MeasureTheory
namespace FIFN.Euclidean

/-- A dimension-dependent bound on the value of a covector on a simple vector.
Expanding in an orthonormal exterior basis suffices for absolute summability. -/
theorem exists_frame_area_bound (d k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (w : Covector d k) (f : E k → E d) (x : E k),
      |w (frame f x)| ≤ C * ‖w‖ * jacobian f x := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let B := b.exteriorPower k
  let c (s : Set.powersetCard (Fin d) k) := LinearMap.toContinuousLinearMap (B.coord s)
  refine ⟨∑ s, ‖c s‖,Finset.sum_nonneg (fun s _ => (c s).opNorm_nonneg),?_⟩
  intro w f x
  let v := exteriorPower.ιMulti ℝ k (frame f x)
  let l := exteriorPower.alternatingMapLinearEquiv w.toAlternatingMap
  have he : l v = w (frame f x) := exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _
  have hB (s : Set.powersetCard (Fin d) k) : |l (B s)| ≤ ‖w‖ := by
    let a : Fin k → Fin d := Set.powersetCard.ofFinEmbEquiv.symm s
    have hb : B s = exteriorPower.ιMulti ℝ k (b ∘ a) := exteriorPower.basis_apply ..
    rw [hb]
    have heval : l (exteriorPower.ιMulti ℝ k (b ∘ a)) = w (b ∘ a) :=
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti w.toAlternatingMap _
    rw [heval]
    simpa [b,Real.norm_eq_abs] using w.le_opNorm (b ∘ a)
  rw [←he,←wedgeNorm_eq_jacobian,←B.sum_repr v,map_sum]
  calc
    _ ≤ ∑ s, |l (B.repr v s • B s)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ s, ‖c s‖ * ‖w‖ * ‖v‖ := by
      apply Finset.sum_le_sum
      intro s _
      rw [map_smul,smul_eq_mul,abs_mul]
      have hcoord : |B.repr v s| ≤ ‖c s‖ * ‖v‖ := (c s).le_opNorm v
      simpa only [mul_right_comm _ ‖v‖] using mul_le_mul hcoord (hB s) (abs_nonneg _) (by positivity)
    _ = _ := by simp only [Finset.sum_mul]; rfl

theorem measurable_frame {d k} (f : E k → E d) :
    Measurable (frame f) := by
  apply Measurable.of_eval
  exact fun i => (ContinuousLinearMap.apply ℝ (E d) (EuclideanSpace.single i (1:ℝ))).continuous.measurable.comp (measurable_fderiv ℝ f)

theorem covector_eval_continuous {d k} :
    Continuous (fun p : Covector d k × (Fin k → E d) => p.1 p.2) := by
  exact continuous_eval

end FIFN.Euclidean
