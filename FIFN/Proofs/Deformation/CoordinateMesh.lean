module
public import FIFN.Statements.SkeletalDeformation
public import FIFN.Proofs.Deformation.CoordinateDeformation
public import FIFN.Proofs.Deformation.FixedMeshWalls
public import FIFN.Proofs.Deformation.SectionPatchTargets

/-! # Preserving lattice coordinates while deforming along a face -/
@[expose] public section
noncomputable section
open scoped BigOperators NNReal ENNReal Topology Classical
open Set Filter Metric
namespace FIFN.Euclidean

def insertAxes {d m} (Q : Cube d m) (x : E m) : E d :=
  WithLp.toLp 2 fun i => if h : ∃ j, Q.dir j = i then x h.choose else 0

theorem insertAxes_active {d m} (Q : Cube d m) (x : E m) (j : Fin m) :
    insertAxes Q x (Q.dir j) = x j := by
  have h : ∃ i, Q.dir i = Q.dir j := ⟨j,rfl⟩
  simp only [insertAxes,WithLp.ofLp_toLp,dite_eq_left h,Q.dir.injective h.choose_spec]

theorem insertAxes_inactive {d m} (Q : Cube d m) (x : E m) {i} (h : ∀ j, Q.dir j ≠ i) :
    insertAxes Q x i = 0 := by simp [insertAxes,not_exists.mpr h]

theorem insertAxes_norm {d m} (Q : Cube d m) (x : E m) : ‖insertAxes Q x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  calc
    _ = ∑ j ∈ Finset.univ.image Q.dir, (insertAxes Q x j)^2 := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have h : ∀ j, Q.dir j ≠ i := fun j e => hi (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e⟩)
      simp [insertAxes_inactive Q x h]
    _ = _ := by rw [Finset.sum_image (Set.injOn_of_injective Q.dir.injective)]; simp_rw [insertAxes_active]

def axisSection {d m} (Q : Cube d m) : CoordinateSection d m := by
  let I : E m →ₗ[ℝ] E d :=
    { toFun := insertAxes Q
      map_add' := fun x y => by
        ext i
        by_cases h : ∃ j, Q.dir j = i
        · obtain ⟨j,rfl⟩ := h; simp [insertAxes_active]
        · simp [insertAxes_inactive Q _ (not_exists.mp h)]
      map_smul' := fun c x => by
        ext i
        by_cases h : ∃ j, Q.dir j = i
        · obtain ⟨j,rfl⟩ := h; simp [insertAxes_active]
        · simp [insertAxes_inactive Q _ (not_exists.mp h)] }
  let A := (axisProjection Q).mkContinuous 1 fun x => by simpa using axisProjection_norm_le Q x
  let B := I.mkContinuous 1 fun x => by change ‖insertAxes Q x‖ ≤ 1*‖x‖; simp [insertAxes_norm]
  refine ⟨A,B,A.opNorm_le_bound zero_le_one (fun x => by change ‖axisProjection Q x‖ ≤ 1*‖x‖; simpa using axisProjection_norm_le Q x),
    B.opNorm_le_bound zero_le_one (fun x => by change ‖insertAxes Q x‖ ≤ 1*‖x‖; simp [insertAxes_norm]),?_⟩
  intro x; ext j; exact insertAxes_active Q x j

@[simp] theorem axisSection_proj {d m} (Q : Cube d m) (x : E d) (j : Fin m) :
    (axisSection Q).proj x j = x (Q.dir j) := rfl

theorem axisSection_replace_active {d m} (Q : Cube d m) (x : E d) (v : E m) (j : Fin m) :
    (axisSection Q).replace x v (Q.dir j) = v j :=
  congrArg (fun y : E m => y j) ((axisSection Q).proj_replace x v)

theorem axisSection_replace_inactive {d m} (Q : Cube d m) (x : E d) (v : E m) {i} (hi : ∀ j, Q.dir j ≠ i) :
    (axisSection Q).replace x v i = x i := by
  change x i+insertAxes Q _ i = x i
  rw [insertAxes_inactive Q _ hi,add_zero]

theorem isClosed_onMesh {h : ℝ} (hh : 0 < h) : IsClosed {t | onMesh h t} := by
  have he : {t | onMesh h t} = (fun t : ℝ => t/h) ⁻¹' range ((↑) : ℤ → ℝ) := by
    ext t
    change (∃ z : ℤ, t = h*z) ↔ ∃ z : ℤ, (z:ℝ) = t/h
    exact exists_congr fun z => by rw [eq_div_iff hh.ne']; constructor <;> intro e <;> linarith [mul_comm (z:ℝ) h]
  rw [he]; exact Real.isClosed_range_intCast.preimage (continuous_id.div_const h)

def meshWallsOn {d} (h : ℝ) (A : Finset (Fin d)) : Set (E d) := {x | ∃ i ∈ A, onMesh h (x i)}

theorem isClosed_meshWallsOn {d} {h : ℝ} (hh : 0 < h) (A : Finset (Fin d)) : IsClosed (meshWallsOn h A) := by
  have e : meshWallsOn h A = ⋃ i ∈ (A : Set (Fin d)), {x : E d | onMesh h (x i)} := by ext; simp [meshWallsOn]
  rw [e]
  exact A.finite_toSet.isClosed_biUnion fun i _ => (isClosed_onMesh hh).preimage (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i)

theorem latticeBox_interior_off {d} {h : ℝ} (hh : 0<h) (z : Fin d → ℤ) {x : E d}
    (hx : x ∈ interior (latticeBox h hh z).carrier) (i : Fin d) : ¬ onMesh h (x i) := by
  rintro ⟨n,hn⟩
  obtain ⟨h₁,h₂⟩ := (latticeBox_interior hh z x).mp hx i
  rw [hn] at h₁ h₂
  have a : z i < n := by exact_mod_cast (lt_of_mul_lt_mul_left h₁ hh.le)
  have b₀ : (n:ℝ) < ((z i + 1 : ℤ):ℝ) := by push_cast; exact lt_of_mul_lt_mul_left h₂ hh.le
  have b : n < z i+1 := Int.cast_lt.mp b₀
  omega

theorem latticeBox_frontier_on {d} {h : ℝ} (hh : 0<h) (z : Fin d → ℤ) {x : E d}
    (hx : x ∈ frontier (latticeBox h hh z).carrier) : ∃ i, onMesh h (x i) := by
  have hb := (latticeBox_mem hh z x).mp ((latticeBox h hh z).closed_carrier.frontier_subset hx)
  have hn := hx.2
  rw [latticeBox_interior] at hn
  obtain ⟨i,hi⟩ := not_forall.mp hn
  by_cases he : x i = h*(z i : ℝ)
  · exact ⟨i,z i,he⟩
  · have hu : x i = _ := (hb i).2.eq_of_not_lt (fun H => hi ⟨lt_of_le_of_ne (hb i).1 (Ne.symm he),H⟩)
    exact ⟨i,z i+1,by push_cast; exact hu⟩

end FIFN.Euclidean
