module
public import FIFN.Proofs.Deformation.StableCubePatches

/-! # Full-dimensional cubes of the prescribed mesh -/
@[expose] public section
noncomputable section
open scoped Classical NNReal ENNReal Topology
open Set Filter Metric
namespace FIFN.Euclidean

/-- The union of the codimension-one faces of the mesh with vertices in hℤᵈ. -/
def meshWalls {d} (h : ℝ) : Set (E d) := {x | ∃ i : Fin d, ∃ z : ℤ, x i = h*z}

def latticeBox {d} (h : ℝ) (hh : 0 < h) (z : Fin d → ℤ) : MeshBox d where
  center := WithLp.toLp 2 (fun i => h*((z i : ℝ)+1/2))
  radius := h/2
  positive := half_pos hh

theorem latticeBox_mem {d} {h : ℝ} (hh : 0 < h) (z : Fin d → ℤ) (x : E d) :
    x ∈ (latticeBox h hh z).carrier ↔ ∀ i, h*(z i : ℝ) ≤ x i ∧ x i ≤ h*((z i : ℝ)+1) := by
  change (∀ i, |(h/2)⁻¹*(x i-h*((z i : ℝ)+1/2))+0| ≤ 1) ↔ _
  simp only [add_zero,←div_eq_inv_mul,abs_le,le_div_iff₀ (half_pos hh),div_le_iff₀ (half_pos hh)]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem latticeBox_interior {d} {h : ℝ} (hh : 0 < h) (z : Fin d → ℤ) (x : E d) :
    x ∈ interior (latticeBox h hh z).carrier ↔ ∀ i, h*(z i : ℝ) < x i ∧ x i < h*((z i : ℝ)+1) := by
  rw [←MeshBox.coord_mem_interior,mem_interior_centeredFace_iff]
  change (∀ i, |(h/2)⁻¹*(x i-h*((z i : ℝ)+1/2))| < 1) ↔ _
  simp only [←div_eq_inv_mul,abs_lt,lt_div_iff₀ (half_pos hh),div_lt_iff₀ (half_pos hh)]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem latticeBox_disjoint {d} {h : ℝ} (hh : 0 < h) :
    Pairwise (fun z w : Fin d → ℤ => Disjoint (latticeBox h hh z).carrier (interior (latticeBox h hh w).carrier)) := by
  intro z w hne
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ w i := by by_contra! hw; exact hne (funext hw)
  apply disjoint_left.mpr
  intro x hx hy
  have hz := (latticeBox_mem hh z x).mp hx i
  have hw := (latticeBox_interior hh w x).mp hy i
  rcases lt_or_gt_of_ne hi with hl | hl
  · have H : (z i:ℝ)+1 ≤ w i := by exact_mod_cast (show z i+1 ≤ w i by omega)
    exact (not_lt_of_ge (hz.2.trans (mul_le_mul_of_nonneg_left H hh.le))) hw.1
  · have H : (w i:ℝ)+1 ≤ z i := by exact_mod_cast (show w i+1 ≤ z i by omega)
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left H hh.le).trans hz.1)) hw.2

/-- A compact region sees only finitely many open top-dimensional mesh cells. -/
theorem finite_latticeBox_cover {d} {h : ℝ} (hh : 0 < h) {K : Set (E d)} (hc : IsCompact K) :
    ∃ s : Finset (Fin d → ℤ), ∀ x ∈ K, x ∉ meshWalls h → ∃ z ∈ s, x ∈ interior (latticeBox h hh z).carrier := by
  obtain ⟨r,hr⟩ := hc.isBounded.subset_ball (0:E d)
  let lo : Fin d → ℤ := fun _ => ⌊-r/h⌋
  let hi : Fin d → ℤ := fun _ => ⌊r/h⌋
  refine ⟨Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)),?_⟩
  intro x hx hw
  let z (i : Fin d) := ⌊x i/h⌋
  have hb i : |x i| ≤ r := (PiLp.norm_apply_le (p := 2) x i).trans (mem_ball_zero_iff.mp (hr hx)).le
  refine ⟨z,Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hb i)).1 hh.le),
    Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hb i)).2 hh.le)⟩),(latticeBox_interior hh z x).mpr fun i => ?_⟩
  have low := (le_div_iff₀ hh).mp (Int.floor_le (x i/h))
  have up := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x i/h))
  have hl : h*(z i:ℝ) ≤ x i := by simpa [z,mul_comm] using low
  exact ⟨lt_of_le_of_ne hl (fun e => hw ⟨i,z i,e.symm⟩),by simpa [z,mul_comm] using up⟩

end FIFN.Euclidean
