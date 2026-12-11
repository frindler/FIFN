module
public import FIFN.Proofs.Deformation.RadialPatchMass
public import FIFN.Proofs.Currents.Calibration

/-! # Radial deformation along selected coordinate axes

A projection in the selected coordinates lifts to ambient space by keeping
the complementary coordinates fixed. The singular estimates involve only
the active variables.
-/
@[expose] public section
noncomputable section
open scoped BigOperators NNReal ENNReal Topology Classical
open Set Filter Metric MeasureTheory
namespace FIFN.Euclidean

structure CoordinateSection (d m : ℕ) where
  proj : E d →L[ℝ] E m
  incl : E m →L[ℝ] E d
  proj_norm : ‖proj‖ ≤ 1
  incl_norm : ‖incl‖ ≤ 1
  proj_incl : ∀ x, proj (incl x) = x

namespace CoordinateSection
variable {d m : ℕ} (S : CoordinateSection d m)

def identity (n : ℕ) : CoordinateSection n n :=
  ⟨.id ℝ _,.id ℝ _,ContinuousLinearMap.norm_id_le,ContinuousLinearMap.norm_id_le,fun _ => rfl⟩

def replace (x : E d) (y : E m) := x+S.incl (y-S.proj x)

theorem proj_replace (x : E d) (y : E m) : S.proj (S.replace x y) = y := by
  simp [replace,S.proj_incl]

@[simp] theorem replace_self (x : E d) : S.replace x (S.proj x) = x := by simp [replace]

theorem replace_dist (x : E d) (y : E m) : dist (S.replace x y) x ≤ dist y (S.proj x) := by
  simp only [replace,dist_eq_norm,add_sub_cancel_left]
  exact (S.incl.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) S.incl_norm)

def liftMap (f : E m → E m) (x : E d) := S.replace x (f (S.proj x))

theorem liftMap_smooth {f : E m → E m} (hf : ContDiff ℝ (⊤:ℕ∞) f) : ContDiff ℝ (⊤:ℕ∞) (S.liftMap f) :=
  contDiff_id.add (S.incl.contDiff.comp ((hf.comp S.proj.contDiff).sub S.proj.contDiff))

theorem liftMap_lipschitz {f : E m → E m} {L : ℝ≥0} (h : LipschitzWith L f) :
    ∃ L', LipschitzWith L' (S.liftMap f) :=
  ⟨_,LipschitzWith.id.add (S.incl.lipschitzWith.comp ((h.comp S.proj.lipschitzWith).sub S.proj.lipschitzWith))⟩

theorem liftMap_fderiv_le {f : E m → E m} (hf : ContDiff ℝ (⊤:ℕ∞) f) (x : E d) :
    ‖fderiv ℝ (S.liftMap f) x‖ ≤ 3 * max 1 ‖fderiv ℝ f (S.proj x)‖ := by
  let A := fderiv ℝ f (S.proj x)
  have hcomp := (hf.differentiable (by simp) (S.proj x)).hasFDerivAt.comp x S.proj.hasFDerivAt
  have H := (hasFDerivAt_id x).add (S.incl.hasFDerivAt.comp x (hcomp.sub S.proj.hasFDerivAt))
  change ‖fderiv ℝ (fun y => y+S.incl (f (S.proj y)-S.proj y)) x‖ ≤ _
  rw [show fderiv ℝ (fun y => y+S.incl (f (S.proj y)-S.proj y)) x = _ from H.fderiv]
  apply (norm_add_le ..).trans
  have h₁ := S.incl.opNorm_comp_le (A.comp S.proj-S.proj)
  have h₂ := norm_sub_le (A.comp S.proj) S.proj
  have h₃ := A.opNorm_comp_le S.proj
  have h₄ : ‖A‖ * ‖S.proj‖ ≤ ‖A‖ := mul_le_of_le_one_right (norm_nonneg _) S.proj_norm
  have h₅ : ‖S.incl‖ * ‖A.comp S.proj-S.proj‖ ≤ ‖A.comp S.proj-S.proj‖ :=
    mul_le_of_le_one_left (norm_nonneg _) S.incl_norm
  change ‖ContinuousLinearMap.id ℝ (E d)‖ + ‖S.incl.comp (A.comp S.proj-S.proj)‖ ≤ 3*max 1 ‖A‖
  linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E d),S.proj_norm,le_max_left (1:ℝ) ‖A‖,le_max_right (1:ℝ) ‖A‖]

theorem liftMap_derivative_pow {f : E m → E m} (hf : ContDiff ℝ (⊤:ℕ∞) f) (x : E d) (j : ℕ) :
    (max 1 ‖fderiv ℝ (S.liftMap f) x‖ₑ)^j ≤ 3^j * (max 1 ‖fderiv ℝ f (S.proj x)‖ₑ)^j := by
  have ht : 1 ≤ (3:ℝ)* max 1 ‖fderiv ℝ f (S.proj x)‖ := by linarith [le_max_left (1:ℝ) ‖fderiv ℝ f (S.proj x)‖]
  have he := ENNReal.ofReal_le_ofReal (max_le ht (S.liftMap_fderiv_le hf x))
  simp only [ENNReal.ofReal_max,ENNReal.ofReal_one,ofReal_norm,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),ENNReal.ofReal_ofNat] at he
  simpa only [mul_pow] using pow_le_pow_left' he j

theorem liftMap_stable {f : ℕ → E m → E m} {x : E d} {j : ℕ}
    (hx : S.proj x ∈ stableDeformationSet f j) :
    x ∈ stableDeformationSet (fun n => S.liftMap (f n)) j := by
  refine mem_iInter.mpr fun n => mem_iInter.mpr fun hn => mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [S.proj.continuous.continuousAt.eventually (stableDeformationSet_at hx hn)] with y hy
  exact congrArg (S.replace y) hy

end CoordinateSection

end FIFN.Euclidean
