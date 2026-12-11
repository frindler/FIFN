module

public import FIFN.Proofs.Deformation.FaceCurrent

/-! # Smooth face projections on adjacent cubes of a prescribed size

Each displacement vanishes on a neighbourhood of its cube's frontier. Finite
families with disjoint interiors can therefore be combined into one smooth map.
-/
@[expose] public section
noncomputable section
open scoped Classical NNReal ENNReal Topology BigOperators
open Set Filter Metric MeasureTheory
namespace FIFN.Euclidean

structure MeshBox (d : ℕ) where
  center : E d
  radius : ℝ
  positive : 0 < radius

namespace MeshBox
variable {d} (B : MeshBox d)

def coord (x : E d) := B.radius⁻¹ • (x-B.center)
def point (v : E d) := B.center+B.radius • v

@[simp] theorem point_coord (x : E d) : B.point (B.coord x) = x := by
  simp only [point,coord,smul_smul,mul_inv_cancel₀ B.positive.ne',one_smul]; abel
@[simp] theorem coord_point (v : E d) : B.coord (B.point v) = v := by
  simp [coord,point,smul_smul,B.positive.ne']

def frame : E d ≃ₜ E d where
  toFun := B.coord
  invFun := B.point
  left_inv := B.point_coord
  right_inv := B.coord_point
  continuous_toFun := by unfold coord; fun_prop
  continuous_invFun := by unfold point; fun_prop

def carrier := B.coord ⁻¹' centeredFace (0:E d)
theorem closed_carrier : IsClosed B.carrier := (isClosed_centeredFace _).preimage (MeshBox.frame B).continuous

theorem coord_mem_frontier {x} (hx : x ∈ frontier B.carrier) :
    B.coord x ∈ frontier (centeredFace (0:E d)) := by
  change x ∈ (MeshBox.frame B) ⁻¹' frontier _
  rwa [(MeshBox.frame B).preimage_frontier]

theorem point_mem_frontier {v} (hv : v ∈ frontier (centeredFace (0:E d))) :
    B.point v ∈ frontier B.carrier := by
  change B.point v ∈ frontier ((MeshBox.frame B) ⁻¹' centeredFace 0)
  rw [←(MeshBox.frame B).preimage_frontier]
  simpa only [mem_preimage,show ((MeshBox.frame B) : E d → E d) = B.coord from rfl,B.coord_point] using hv

def affineProjection (a : E d) (n : ℕ) (x : E d) := B.point (relativeFaceMap a n (B.coord x))

theorem affineProjection_smooth {a : E d} (ha : ‖a‖ ≤ 1/2) (n : ℕ) :
    ContDiff ℝ (⊤:ℕ∞) (B.affineProjection a n) := by
  apply contDiff_const.add
  apply (contDiff_const (c := B.radius)).smul
  exact (relativeFaceMap_smooth ha n).comp ((contDiff_const (c := B.radius⁻¹)).smul (contDiff_id.sub contDiff_const))

/-- The two scalar factors in the derivative of an affine conjugate cancel. -/
theorem affineProjection_fderiv {a : E d} (ha : ‖a‖ ≤ 1/2) (n : ℕ) (x : E d) :
    fderiv ℝ (B.affineProjection a n) x = fderiv ℝ (relativeFaceMap a n) (B.coord x) := by
  let L := fderiv ℝ (relativeFaceMap a n) (B.coord x)
  have hc : HasFDerivAt B.coord (B.radius⁻¹ • ContinuousLinearMap.id ℝ (E d)) x :=
    ((hasFDerivAt_id x).sub_const B.center).const_smul B.radius⁻¹
  have hf := (relativeFaceMap_smooth ha n).differentiable (by simp) (B.coord x)
  have H := ((hf.hasFDerivAt.comp (f := B.coord) x hc).const_smul B.radius).const_add B.center
  rw [show fderiv ℝ (B.affineProjection a n) x = _ from H.fderiv]
  ext v
  simp [smul_smul,B.positive.ne']

def motion (a : E d) (n : ℕ) (x : E d) :=
  if x ∈ interior B.carrier then B.affineProjection a n x - x else 0

theorem motion_inside {a x : E d} (n : ℕ) (hx : x ∈ interior B.carrier) :
    B.motion a n =ᶠ[𝓝 x] fun y => B.affineProjection a n y-y := by
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
  simp [motion,hy]

theorem motion_outside {a x : E d} (ha : ‖a‖ ≤ 1/2) (n : ℕ) (hx : x ∉ interior B.carrier) :
    B.motion a n =ᶠ[𝓝 x] 0 := by
  by_cases h : x ∈ B.carrier
  · have hwall := (mem_frontier_iff_notMem_interior h).mpr hx
    have hfix := relativeFaceMap_fixes_frontier ha (B.coord_mem_frontier hwall) n
    have he := (MeshBox.frame B).continuous.continuousAt.eventually hfix
    filter_upwards [he] with y hy
    change relativeFaceMap a n (B.coord y) = B.coord y at hy
    by_cases hy' : y ∈ interior B.carrier <;> simp [motion,hy',affineProjection,hy]
  · filter_upwards [B.closed_carrier.isOpen_compl.mem_nhds h] with y hy
    have hnot : y ∉ interior B.carrier := fun hy' => hy (interior_subset hy')
    simp [motion,hnot]

theorem motion_smooth {a : E d} (ha : ‖a‖ ≤ 1/2) (n : ℕ) : ContDiff ℝ (⊤:ℕ∞) (B.motion a n) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x ∈ interior B.carrier
  · exact ((B.affineProjection_smooth ha n).sub contDiff_id).contDiffAt.congr_of_eventuallyEq (B.motion_inside n h)
  · exact (contDiffAt_const (c := (0:E d))).congr_of_eventuallyEq (B.motion_outside ha n h)

end MeshBox

variable {d : ℕ} {ι : Type*} [Fintype ι] (B : ι → MeshBox d) (a : ι → E d)
def patchMap (n : ℕ) (x : E d) := x + ∑ i, (B i).motion (a i) n x

theorem patchMap_smooth (ha : ∀ i, ‖a i‖ ≤ 1/2) (n : ℕ) : ContDiff ℝ (⊤:ℕ∞) (patchMap B a n) :=
  contDiff_id.add (ContDiff.sum fun i _ => (B i).motion_smooth (ha i) n)

theorem patchMap_inside (hd : Pairwise (fun i j => Disjoint (interior (B i).carrier) (interior (B j).carrier)))
    (ha : ∀ i, ‖a i‖ ≤ 1/2) {i x} (hx : x ∈ interior (B i).carrier) (n : ℕ) :
    patchMap B a n =ᶠ[𝓝 x] (B i).affineProjection (a i) n := by
  classical
  have ht (j : ι) : ∀ᶠ y in 𝓝 x, j ≠ i → (B j).motion (a j) n y = 0 := by
    by_cases he : j = i
    · simp [he]
    · exact ((B j).motion_outside (ha j) n (fun h => (hd he).le_bot ⟨h,hx⟩)).mono fun _ hy _ => hy
  filter_upwards [Filter.eventually_all.mpr ht,(B i).motion_inside (a := a i) n hx] with y hy hi
  rw [patchMap,Finset.sum_eq_single i (fun j _ hj => hy j hj) (by simp),hi]; abel

theorem patchMap_outside (ha : ∀ i, ‖a i‖ ≤ 1/2) {x} (hx : ∀ i, x ∉ interior (B i).carrier) (n : ℕ) :
    patchMap B a n =ᶠ[𝓝 x] id := by
  have ht (i : ι) : ∀ᶠ y in 𝓝 x, (B i).motion (a i) n y = 0 := (B i).motion_outside (ha i) n (hx i)
  filter_upwards [Filter.eventually_all.mpr ht] with y hy
  simp [patchMap,hy]

end FIFN.Euclidean
