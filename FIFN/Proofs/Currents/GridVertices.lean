module

public import FIFN.Proofs.Currents.AtomicCurrents
public import FIFN.Proofs.Currents.CubicalCurrent

/-! # Lattice vertices and augmentation of the boundary of a normal one-current -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open Set MeasureTheory Filter
namespace FIFN.Euclidean

def gridVertex {d} (z : Fin d → ℤ) : Cube d 0 := ⟨z,OrderEmbedding.ofStrictMono Fin.elim0 (fun i => i.elim0)⟩

def gridPoint {d} (h : ℝ) (z : Fin d → ℤ) : E d :=
  h • WithLp.toLp 2 (fun i => (z i : ℝ))

theorem vertex_current {d} (h : ℝ) (z : Fin d → ℤ) (c : ℝ) :
    chainCurrent h (Finsupp.single (gridVertex z) c) = c • pointCurrent (gridPoint h z) := by
  ext ω
  rw [chainCurrent_single]
  change c * cubeEval h (gridVertex z) ω = c * ω.val (gridPoint h z) 0
  rw [cubeEval_eq]
  simp only [pow_zero,one_mul,cubeChart,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rw [show cubeFrame (gridVertex z) = 0 from Subsingleton.elim ..]
  simp [gridVertex,gridPoint,Measure.real]

def lowerVertex {d} (h : ℝ) (x : E d) (i : Fin d) : ℤ := ⌊x i / h⌋

theorem dist_lowerVertex {d} {h : ℝ} (hh : 0 < h) (x : E d) :
    dist x (gridPoint h (lowerVertex h x)) ≤ d*h := by
  let w := x - gridPoint h (lowerVertex h x)
  have hw (i : Fin d) : |w i| ≤ h := by
    have h₁ := (le_div_iff₀ hh).mp (Int.floor_le (x i/h))
    have h₂ := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x i/h))
    change |x i - h*(⌊x i/h⌋ : ℤ)| ≤ h
    apply abs_le.mpr; constructor <;> nlinarith
  rw [dist_eq_norm]
  change ‖w‖ ≤ _
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  calc
    ‖w‖ = ‖∑ i, b.repr w i • b i‖ := congrArg _ (b.sum_repr w).symm
    _ ≤ ∑ i, ‖b.repr w i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, h := Finset.sum_le_sum fun i _ => by simpa [norm_smul,b,Real.norm_eq_abs] using hw i
    _ = _ := by simp

theorem atom_boundary_augmentation {d} (R : Functional d 1) (hR : normal R)
    (a : E d →₀ ℤ) (he : bdry R = atomCurrent a) : (∑ x ∈ a.support, (a x : ℝ)) = 0 := by
  let K := support R ∪ (a.support : Set (E d))
  have hK : IsCompact K := (support_compact hR).union a.support.finite_toSet.isCompact
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_ball (0 : E d)).mp hK.isBounded
  let b : ContDiffBump (0 : E d) := ⟨|r|+1,|r|+2,by positivity,by linarith⟩
  have hb (x : E d) (hx : x∈K) : (b : E d → ℝ) =ᶠ[𝓝 x] 1 := by
    apply b.eventuallyEq_one_of_mem_ball
    exact (show dist x 0 < r from hr hx).trans (show r < |r| + 1 by linarith [le_abs_self r])
  let ω := scalarTest (b : E d → ℝ) b.contDiff b.hasCompactSupport
  have hz : R (exterior ω) = 0 := by
    apply eval_zero_off_support
    apply Set.disjoint_left.mpr
    intro x hx hs
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    have hh := (hb x (Or.inl hs)).eventually_nhds
    filter_upwards [hh] with y hy
    change extDeriv (fun u => ContinuousAlternatingMap.constOfIsEmpty ℝ (E d) (Fin 0) (b u)) y = 0
    have H : (b : E d → ℝ) =ᶠ[𝓝 y] (fun _ => (1:ℝ)) := hy
    rw [extDeriv_constOfIsEmpty,H.fderiv_eq]
    simp
    ext v; rfl
  change (bdry R) ω = 0 at hz
  rw [he,atomCurrent_apply] at hz
  calc
    _ = ∑ x ∈ a.support, (a x : ℝ) * ω.val x 0 := Finset.sum_congr rfl fun x hx => by
      rw [show ω.val x 0 = 1 from (hb x (Or.inr hx)).eq_of_nhds,mul_one]
    _ = 0 := hz

end FIFN.Euclidean
