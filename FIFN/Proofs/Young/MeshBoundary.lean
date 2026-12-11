module

public import FIFN.Proofs.Young.GraphAxes

/-! # Integral estimates on a whole mesh face

Take the boundary before subdividing to charge only the outer facets.
Every resulting unit facet stays within one mesh of the physical corner.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p k : ℕ} (b : Fin d → ℤ) (m : ℕ)

private theorem l1_mesh (T : Chain d p ℤ) :
    l1 (moveChain b (subdivide m T)) ≤ (m:ℝ)^p * l1 T := by
  have h := l1_map_le_of_support (moveChain b) (subdivide m T) 1 (by simp)
  rw [one_mul] at h
  exact h.trans (by simpa only [mass_eq, one_pow, one_mul] using mass_subdivide_le m T)

theorem l1_mesh_single (Q : Cube d p) (x : ℤ) :
    l1 (moveChain b (subdivide m (Finsupp.single Q x))) ≤ (m:ℝ)^p * ‖x‖ := by
  simpa only [l1_single] using l1_mesh b m (Finsupp.single Q x)

theorem l1_boundary_mesh_single (Q : Cube d (k+1)) (x : ℤ) :
    l1 (boundary (moveChain b (subdivide m (Finsupp.single Q x)))) ≤
      (m:ℝ)^k * (2 * ((k:ℝ)+1) * ‖x‖) := by
  rw [boundary_moveChain, boundary_subdivide, boundary_single]
  exact (l1_mesh b m _).trans (mul_le_mul_of_nonneg_left (l1_cellBoundary_le Q x) (by positivity))

theorem boundary_mesh_near (Q : Cube d (k+1)) (x : ℤ) {P : Cube d k}
    (hp : P ∈ (boundary (moveChain b (subdivide m (Finsupp.single Q x)))).support) :
    gridDist P.base (fun j => b j + (m:ℤ) * Q.base j) ≤ m := by
  obtain ⟨F,hf,hp⟩ := exists_incident_of_boundary _ (Finsupp.mem_support_iff.mp hp)
  rw [support_moveChain] at hf
  obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hf
  rw [Finsupp.mem_support_iff, subdivide_single, Finsupp.finsetSum_apply] at ht
  obtain ⟨t,_,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  have eq : tile m Q t = T := by
    by_contra hn
    exact ht (Finsupp.single_eq_of_ne' hn)
  subst T
  obtain ⟨⟨i,u⟩,_,rfl⟩ := Finset.mem_image.mp hp
  apply gridDist_le_iff.mpr
  apply mem_latticeBox.mpr
  intro j
  simp only [Cube.face, moveCube]
  by_cases h : j ∈ activeAxes Q
  · obtain ⟨l,rfl⟩ := axis_index Q h
    rw [tile_on_axis]
    have := (t l).isLt
    split_ifs <;> omega
  · have ne : j ≠ (tile m Q t).dir i := fun e =>
      h (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e.symm⟩)
    rw [tile_off_axis Q t j h]
    simp [ne]

end FIFN.Young
