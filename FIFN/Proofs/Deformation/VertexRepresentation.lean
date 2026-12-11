module
public import FIFN.Proofs.Deformation.CellularAssembly

/-! # Real normal zero-currents on the vertex set of the mesh -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical NNReal ENNReal Topology
open Set Filter Metric MeasureTheory
namespace FIFN.Euclidean

theorem eval_eq_of_eq_on_support {d p} {T : Functional d p} (hn : normal T) {ω η : Test d p}
    (he : ∀ x ∈ support T, ω.val x = η.val x) : T ω = T η := by
  obtain ⟨m⟩ := exists_massRepresentation T hn
  rw [←m.agrees ω,←m.agrees η]
  congr 1
  apply Lp.ext
  filter_upwards [m.ae_mem_support,(test_integrable m.μ ω).coeFn_toL1,(test_integrable m.μ η).coeFn_toL1] with x hx hω hη
  exact hω.trans ((he x hx).trans hη.symm)

theorem represents_of_vertex_support {d} {h : ℝ} (hh : 0<h) (T : Functional d 0)
    (hn : normal T) (hs : support T ⊆ meshSkeleton h 0) :
    ∃ P : Chain d 0 ℝ, T = chainCurrent h P := by
  obtain ⟨r,hr⟩ := (support_compact hn).isBounded.subset_ball (0:E d)
  let b := Fintype.piFinset fun _ : Fin d => Finset.Icc ⌊-r/h⌋ ⌊r/h⌋
  let s := b.image (gridPoint h)
  have erec {x : E d} (hx : x ∈ meshSkeleton h 0) : gridPoint h (lowerVertex h x) = x := by
    ext i
    have he : (Finset.univ.filter fun j : Fin d => ¬ onMesh h (x j)) = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hx)
    have hg : onMesh h (x i) := by
      by_contra ha
      have : i ∈ Finset.univ.filter (fun j : Fin d => ¬ onMesh h (x j)) := Finset.mem_filter.mpr ⟨Finset.mem_univ i,ha⟩
      rw [he] at this; exact Finset.notMem_empty _ this
    obtain ⟨z,hz⟩ := hg
    change h*(⌊x i/h⌋:ℤ) = x i
    simp [hz,hh.ne']
  have hs' {x} (hx : x ∈ support T) : x ∈ s := by
    refine Finset.mem_image.mpr ⟨lowerVertex h x,Fintype.mem_piFinset.mpr ?_,erec (hs hx)⟩
    intro i
    have hb := (PiLp.norm_apply_le (p := 2) x i).trans (mem_ball_zero_iff.mp (hr hx)).le
    exact Finset.mem_Icc.mpr ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hb).1 hh.le),
      Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hb).2 hh.le)⟩
  choose g hg hc _ hv using fun x : E d =>
    smooth_finite_interpolation s (fun y => if y=x then (1:ℝ) else 0) (by intro y _; split <;> norm_num)
  let θ x := scalarTest (g x) (hg x) (hc x)
  let P : Chain d 0 ℝ := ∑ x ∈ s, Finsupp.single (gridVertex (lowerVertex h x)) (T (θ x))
  refine ⟨P,?_⟩
  ext ω
  let η := ∑ x ∈ s, (ω.val x 0) • θ x
  have he : T ω = T η := by
    apply eval_eq_of_eq_on_support hn
    intro y hy
    ext v
    have hsum : (fun τ : Test d 0 => τ.val y v) = (fun τ => (pointCurrent y) τ) := by
      funext τ; change τ.val y v = τ.val y 0; rw [Subsingleton.elim v 0]
    change ω.val y v = (fun τ : Test d 0 => τ.val y v) η
    rw [hsum]
    simp only [η,map_sum,map_smul,smul_eq_mul]
    change ω.val y v = ∑ x ∈ s, ω.val x 0 * g x y
    simp_rw [hv _ y (hs' hy)]
    simp [hs' hy,Subsingleton.elim v (0 : Fin 0 → E d)]
  rw [he]
  have ep : chainCurrent h P = ∑ x ∈ s, T (θ x) • pointCurrent x := by
    unfold P
    rw [chainCurrent_eq_linearCombination,map_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [←chainCurrent_eq_linearCombination,vertex_current]
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    congr 2
    ext i; change h * (⌊h*(z i:ℝ)/h⌋:ℤ) = _; simp [hh.ne',gridPoint]
  rw [ep]
  simp [η,LinearMap.sum_apply,pointCurrent,mul_comm]

end FIFN.Euclidean
