module

public import FIFN.Proofs.Slicing.TimeCoordinates
public import FIFN.Proofs.Currents.ProjectedJacobian
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Product coordinates, product charts and the Jacobian of a cylinder -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical RealInnerProductSpace
open Set MeasureTheory
namespace FIFN.Euclidean

def timeSplit (k : ℕ) : E (k+1) ≃ᵐ ℝ × E k :=
  ((MeasurableEquiv.toLp 2 (Fin (k+1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin k → ℝ)))

theorem timeSplit_apply {k} (z : E (k+1)) : timeSplit k z = (z 0,spaceProj k z) := by
  apply Prod.ext
  · rfl
  · ext i
    change z ((0 : Fin (k+1)).succAbove i) = z i.succ
    simp

theorem timeSplit_volume (k : ℕ) : MeasurePreserving (timeSplit k) := by
  exact ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin k))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin (k+1))))

@[simp] theorem timeSplit_spaceTime {k} (t : ℝ) (x : E k) : timeSplit k (spaceTime t x) = (t,x) := by
  rw [timeSplit_apply]; rfl

theorem timeSplit_symm_apply {k} (p : ℝ × E k) : (timeSplit k).symm p = spaceTime p.1 p.2 :=
  (timeSplit k).injective (by simp)

def productChart {d k} (f : E k → E d) (z : E (k+1)) : E (d+1) :=
  spaceTime (z 0) (f (spaceProj k z))

theorem productChart_lipschitz {d k} {f : E k → E d} {L} (hL : LipschitzWith L f) :
    ∃ L', LipschitzWith L' (productChart f) := by
  let τ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (k+1)) 0
  let a := τ.smulRight (timeVec d)
  have H := a.lipschitzWith.add ((spaceIncl d).isometry.lipschitzWith.comp (hL.comp (spaceProj k).lipschitzWith))
  refine ⟨‖a‖₊ + 1 * (L * ‖spaceProj k‖₊),?_⟩
  convert! H using 1
  funext z; exact spaceTime_eq _ _

theorem productChart_hasFDerivAt {d k} {f : E k → E d} {z : E (k+1)}
    (hf : DifferentiableAt ℝ f (spaceProj k z)) :
    HasFDerivAt (productChart f)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (k+1)) 0).smulRight (timeVec d) +
        (spaceIncl d).toContinuousLinearMap ∘L (fderiv ℝ f (spaceProj k z)) ∘L spaceProj k) z := by
  have H := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (k+1)) 0).smulRight (timeVec d)).hasFDerivAt.add
    ((spaceIncl d).toContinuousLinearMap.hasFDerivAt.comp z
      (hf.hasFDerivAt.comp z (spaceProj k).hasFDerivAt))
  convert! H using 1
  funext y; exact spaceTime_eq _ _

theorem productChart_frame {d k} {f : E k → E d} {z : E (k+1)}
    (hf : DifferentiableAt ℝ f (spaceProj k z)) :
    frame (productChart f) z = Fin.cons (timeVec d)
      (fun i => spaceIncl d (frame f (spaceProj k z) i)) := by
  funext i
  rw [frame,(productChart_hasFDerivAt hf).fderiv]
  cases i using Fin.cases with
  | zero =>
    have he : spaceProj k (EuclideanSpace.single 0 1) = 0 := by
      ext j; change EuclideanSpace.single (𝕜 := ℝ) 0 1 j.succ = 0; simp
    simp [he]
  | succ i =>
    have he : spaceProj k (EuclideanSpace.single i.succ 1) = EuclideanSpace.single i 1 := by
      ext j; change EuclideanSpace.single (𝕜 := ℝ) i.succ 1 j.succ = _
      simp
    simp [he,frame]

theorem time_inner_space {d} (x : E d) : inner ℝ (timeVec d) (spaceIncl d x) = 0 := by
  have H : timeVec d = EuclideanSpace.single 0 1 := by
    ext j; cases j using Fin.cases <;> simp [timeVec,spaceTime]
  rw [H]; simp [EuclideanSpace.inner_single_left,spaceIncl,spaceTime]

theorem productChart_jacobian {d k} {f : E k → E d} {z : E (k+1)}
    (hf : DifferentiableAt ℝ f (spaceProj k z)) :
    jacobian (productChart f) z = jacobian f (spaceProj k z) := by
  unfold jacobian
  congr 1
  rw [productChart_frame hf]
  let w : Fin (k+1) → E (d+1) := Fin.cons (timeVec d) (fun i => spaceIncl d (frame f (spaceProj k z) i))
  let M : Matrix (Fin (k+1)) (Fin (k+1)) ℝ := fun i j => inner ℝ (w i) (w j)
  change M.det = _
  calc
    _ = _ := Matrix.det_succ_row_zero M
    _ = _ := ?_
  rw [Fin.sum_univ_succ]
  dsimp only [M,w]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.cons_zero,real_inner_self_eq_norm_sq,
    norm_timeVec,one_pow,Fin.cons_succ,time_inner_space,mul_zero,zero_mul,
    Finset.sum_const_zero,add_zero]
  congr 1
  ext i j
  exact (spaceIncl d).inner_map_map _ _

end FIFN.Euclidean
