module
public import FIFN.Proofs.Deformation.FaceCoordinates

/-! # Selecting a single affine coordinate plane in a lattice -/
@[expose] public section
noncomputable section
open scoped Classical Topology BigOperators
open Set Filter Metric
namespace FIFN.Euclidean

def vertexWindow (z : ℤ) : ContDiffBump (z:ℝ) :=
  ⟨1/4,1/2,by norm_num,by norm_num⟩

def sheetWeight {d p} (h : ℝ) (Q : Cube d p) (x : E d) :=
  ∏ i ∈ (activeAxes Q)ᶜ, vertexWindow (Q.base i) (x i/h)

theorem sheetWeight_smooth {d p} (h : ℝ) (Q : Cube d p) :
    ContDiff ℝ (⊤:ℕ∞) (sheetWeight h Q) := by
  unfold sheetWeight
  generalize (activeAxes Q)ᶜ = s
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ (⊤:ℕ∞) (fun _ : E d => (1:ℝ)))
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact ((vertexWindow (Q.base i)).contDiff.comp ((EuclideanSpace.proj i).contDiff.div_const h)).mul ih

theorem sheetWeight_Icc {d p} (h : ℝ) (Q : Cube d p) (x : E d) :
    sheetWeight h Q x ∈ Icc 0 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => ContDiffBump.nonneg _),
    Finset.prod_le_one₀ (fun _ _ => ContDiffBump.nonneg _) (fun _ _ => ContDiffBump.le_one _)⟩

def onSheet {d p} (h : ℝ) (Q : Cube d p) (x : E d) : Prop :=
  ∀ i ∉ activeAxes Q, x i = h*Q.base i

theorem sheetWeight_one {d p} {h : ℝ} (hh : 0<h) (Q : Cube d p) {x : E d}
    (hx : onSheet h Q x) : sheetWeight h Q =ᶠ[𝓝 x] 1 := by
  have H (i : Fin d) (hi : i ∈ (activeAxes Q)ᶜ) :
      ∀ᶠ y : E d in 𝓝 x, vertexWindow (Q.base i) (y i/h) = 1 := by
    have hm : x i/h ∈ ball (Q.base i:ℝ) (vertexWindow (Q.base i)).rIn := by
      rw [hx i (Finset.mem_compl.mp hi),mul_div_cancel_left₀ _ hh.ne']
      exact mem_ball_self (vertexWindow _).rIn_pos
    exact ((vertexWindow (Q.base i)).eventuallyEq_one_of_mem_ball hm).comp_tendsto
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.div_const h).continuousAt (x := x))
  filter_upwards [(eventually_all_finset _).mpr H] with y hy
  exact Finset.prod_eq_one hy

theorem sheetWeight_zero {d p} {h : ℝ} (hh : 0<h) (Q : Cube d p) {x : E d}
    (hg : ∀ i ∉ activeAxes Q, onMesh h (x i)) (hx : ¬onSheet h Q x) :
    sheetWeight h Q =ᶠ[𝓝 x] 0 := by
  unfold onSheet at hx
  push Not at hx
  obtain ⟨i,hi,hn⟩ := hx
  obtain ⟨z,hz⟩ := hg i hi
  have ho : x i/h ∉ tsupport (vertexWindow (Q.base i)) := by
    rw [(vertexWindow _).tsupport_eq,hz,mul_div_cancel_left₀ _ hh.ne',mem_closedBall,Real.dist_eq]
    have hne : z ≠ Q.base i := fun e => hn (e ▸ hz)
    change ¬ |(z:ℝ)-Q.base i| ≤ 1/2
    intro H
    obtain ⟨a,b⟩ := abs_le.mp H
    have h₁ : Q.base i-1 < z := by exact_mod_cast (show (Q.base i:ℝ)-1 < z by linarith)
    have h₂ : z < Q.base i+1 := by exact_mod_cast (show (z:ℝ) < Q.base i+1 by linarith)
    omega
  have H := notMem_tsupport_iff_eventuallyEq.mp ho
  filter_upwards [((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.div_const h).continuousAt (x := x) H] with y hy
  exact Finset.prod_eq_zero (Finset.mem_compl.mpr hi) hy

theorem notMem_intrinsic_lower {k} {h : ℝ} {y : E (k+1)} (hy : y ∉ meshSkeleton h k) :
    ∀ j, ¬onMesh h (y j) := by
  let s := Finset.univ.filter fun i => ¬onMesh h (y i)
  have hs : k < s.card := lt_of_not_ge hy
  have e : s = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hs)
  intro i
  exact (Finset.mem_filter.mp (show i ∈ s by rw [e]; exact Finset.mem_univ _)).2

theorem projection_preserves_lower {d k} {h : ℝ} (Q : Cube d (k+1)) {x : E d}
    (hx : x ∈ meshSkeleton h k) : (axisSection Q).proj x ∈ meshSkeleton h k := by
  by_contra ho
  have H := notMem_intrinsic_lower ho
  have hs : activeAxes Q ⊆ Finset.univ.filter (fun i => ¬onMesh h (x i)) := by
    intro i hi
    obtain ⟨j,rfl⟩ := axis_index Q hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,H j⟩
  have hle := (Finset.card_le_card hs).trans hx
  rw [card_activeAxes] at hle
  omega

theorem passive_onMesh_of_projection {d k} {h : ℝ} (Q : Cube d (k+1)) {x : E d}
    (hx : x ∈ meshSkeleton h (k+1)) (hy : (axisSection Q).proj x ∉ meshSkeleton h k) :
    ∀ i ∉ activeAxes Q, onMesh h (x i) := by
  let s := Finset.univ.filter fun i => ¬onMesh h (x i)
  have hg : ∀ i ∉ s, onMesh h (x i) := by simp [s]
  have H := active_eq_of_offGrid Q (s := s) hx hg (fun i hi => by
    obtain ⟨j,rfl⟩ := axis_index Q hi
    exact notMem_intrinsic_lower hy j)
  rwa [H]

end FIFN.Euclidean
