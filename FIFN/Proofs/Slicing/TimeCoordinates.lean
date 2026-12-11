module

public import FIFN.Proofs.Filling.FlatNorm
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-! # Spatial inclusions and contraction of forms along the time axis -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
open Set MeasureTheory
namespace FIFN.Euclidean

@[simp] theorem spaceTime_zero_coord {d} (t : ℝ) (x : E d) : spaceTime t x 0 = t := rfl
@[simp] theorem spaceTime_succ_coord {d} (t : ℝ) (x : E d) (i : Fin d) : spaceTime t x i.succ = x i := rfl

def spaceIncl (d : ℕ) : E d →ₗᵢ[ℝ] E (d+1) where
  toFun := spaceTime 0
  map_add' x y := by ext j; cases j using Fin.cases <;> simp [spaceTime]
  map_smul' c x := by ext j; cases j using Fin.cases <;> simp [spaceTime]
  norm_map' x := by
    change ‖spaceTime 0 x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
    change (0:ℝ)^2 + ∑ i : Fin d, (x i)^2 = _
    simp

def spaceProj (d : ℕ) : E (d+1) →L[ℝ] E d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun i => z i.succ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] theorem spaceProj_time {d} (t : ℝ) (x : E d) : spaceProj d (spaceTime t x) = x := rfl

def timeVec (d : ℕ) : E (d+1) := spaceTime 1 0

@[simp] theorem norm_timeVec (d : ℕ) : ‖timeVec d‖ = 1 := by
  have e : timeVec d = EuclideanSpace.single 0 1 := by
    ext j; cases j using Fin.cases <;> simp [timeVec,spaceTime]
  simp [e]

theorem spaceTime_eq {d} (t : ℝ) (x : E d) :
    spaceTime t x = t • timeVec d + spaceIncl d x := by
  ext j; cases j using Fin.cases <;> simp [timeVec,spaceIncl,spaceTime]

theorem spaceTime_dist_time {d} (s t : ℝ) (x : E d) :
    dist (spaceTime s x) (spaceTime t x) = dist s t := by
  simp only [spaceTime_eq,dist_eq_norm,add_sub_add_right_eq_sub,←sub_smul,norm_smul,norm_timeVec,mul_one]

theorem spaceTime_smooth {d} : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (spaceTime (d := d))) := by
  change ContDiff ℝ _ (fun p : ℝ × E d => spaceTime p.1 p.2)
  simp only [spaceTime_eq]
  exact (contDiff_fst.smul contDiff_const).add ((spaceIncl d).toContinuousLinearMap.contDiff.comp contDiff_snd)

/-- Pull back the spatial covectors at a fixed time. -/
def spatialForm (d k : ℕ) : Covector (d+1) k →L[ℝ] Covector d k :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM (spaceIncl d).toContinuousLinearMap

/-- Insert the unit time vector in the first slot and pull the remaining slots back. -/
def contractedForm (d k : ℕ) : Covector (d+1) (k+1) →L[ℝ] Covector d k :=
  spatialForm d k ∘L (ContinuousLinearMap.apply ℝ _ (timeVec d)) ∘L
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap

theorem spatialForm_bound {d k} (w : Covector (d+1) k) : ‖spatialForm d k w‖ ≤ ‖w‖ := by
  exact (w.norm_compContinuousLinearMap_le _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (spaceIncl d).norm_toContinuousLinearMap_le))

theorem contractedForm_bound {d k} (w : Covector (d+1) (k+1)) : ‖contractedForm d k w‖ ≤ ‖w‖ := by
  exact (spatialForm_bound (w.curryLeft (timeVec d))).trans (by simpa using w.curryLeft.le_opNorm (timeVec d))

theorem contractedForm_apply {d k} (w : Covector (d+1) (k+1)) (v : Fin k → E d) :
    contractedForm d k w v = w (Fin.cons (timeVec d) (fun i => spaceTime 0 (v i))) := by
  rfl

end FIFN.Euclidean
