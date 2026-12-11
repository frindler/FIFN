module
public import FIFN.Proofs.Deformation.CoordinateMesh

/-! # Closed mesh cells containing the support -/
@[expose] public section
noncomputable section
open scoped NNReal ENNReal Topology Classical
open Set Filter Metric
namespace FIFN.Euclidean

theorem finite_mesh_carrier {d} {h : ℝ} (hh : 0<h) {K : Set (E d)} (hc : IsCompact K) :
    ∃ s : Finset (Fin d → ℤ), K ⊆ ⋃ z ∈ s, (latticeBox h hh z).carrier ∧
      (⋃ z ∈ s, (latticeBox h hh z).carrier) ⊆ cthickening (d*h) K := by
  obtain ⟨r,hr⟩ := hc.isBounded.subset_ball (0:E d)
  let t := Fintype.piFinset (fun _ : Fin d => Finset.Icc ⌊-r/h⌋ ⌊r/h⌋)
  let s := t.filter fun z => ∃ x ∈ K, x ∈ (latticeBox h hh z).carrier
  refine ⟨s,?_,?_⟩
  · intro x hx
    let z (i : Fin d) := ⌊x i/h⌋
    have hb i : |x i| ≤ r := (PiLp.norm_apply_le (p := 2) x i).trans (mem_ball_zero_iff.mp (hr hx)).le
    have hz : z ∈ t := Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr
      ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hb i)).1 hh.le),
       Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hb i)).2 hh.le)⟩
    have hm : x ∈ (latticeBox h hh z).carrier := (latticeBox_mem hh z x).mpr fun i =>
      ⟨by simpa [z,mul_comm] using (le_div_iff₀ hh).mp (Int.floor_le (x i/h)),
       by simpa [z,mul_comm] using ((div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x i/h))).le⟩
    exact mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hz,x,hx,hm⟩,hm⟩⟩
  · intro x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp hx
    obtain ⟨hs,hx⟩ := mem_iUnion.mp hz
    obtain ⟨y,hy,hy'⟩ := (Finset.mem_filter.mp hs).2
    apply mem_cthickening_of_dist_le _ y _ _ hy
    have hd := (latticeBox h hh z).dist_le_diameter hx hy'
    change dist x y ≤ 2*d*(h/2) at hd
    linarith

def meshCarrier {d} (h : ℝ) (hh : 0<h) (s : Finset (Fin d → ℤ)) := ⋃ z ∈ s, (latticeBox h hh z).carrier

theorem isClosed_meshCarrier {d} {h : ℝ} (hh : 0<h) (s : Finset (Fin d → ℤ)) : IsClosed (meshCarrier h hh s) :=
  s.finite_toSet.isClosed_biUnion fun z _ => (latticeBox h hh z).closed_carrier

theorem convex_latticeBox {d} {h : ℝ} (hh : 0<h) (z : Fin d → ℤ) : Convex ℝ (latticeBox h hh z).carrier := by
  intro x hx y hy a b ha hb hab
  apply (latticeBox_mem hh z _).mpr
  intro i
  obtain ⟨hx₁,hx₂⟩ := (latticeBox_mem hh z x).mp hx i
  obtain ⟨hy₁,hy₂⟩ := (latticeBox_mem hh z y).mp hy i
  change _ ≤ a*x i+b*y i ∧ a*x i+b*y i ≤ _
  constructor
  · simpa only [←add_mul,hab,one_mul] using add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hy₁ hb)
  · simpa only [←add_mul,hab,one_mul] using add_le_add (mul_le_mul_of_nonneg_left hx₂ ha) (mul_le_mul_of_nonneg_left hy₂ hb)

section
variable {d m : ℕ} (Q : Cube d m) {h : ℝ} (hh : 0<h) (s : Finset (Fin m → ℤ))
def latticeBoxFamily (i : s) : MeshBox m := latticeBox h hh i.val

theorem patch_preserves_lattice_coordinate {x : E d} {v : E m}
    (he : IsPatchEndpoint (latticeBoxFamily hh s) ((axisSection Q).proj x) v) {i : Fin d} (hx : onMesh h (x i)) :
    (axisSection Q).replace x v i = x i := by
  rcases he with ⟨_,rfl⟩ | ⟨j,hj,_⟩
  · rw [CoordinateSection.replace_self]
  · apply axisSection_replace_inactive
    intro l hl
    apply latticeBox_interior_off hh _ hj l
    simpa only [axisSection_proj,hl] using hx

theorem patch_preserves_cell {x : E d} {v : E m}
    (he : IsPatchEndpoint (latticeBoxFamily hh s) ((axisSection Q).proj x) v) {z : Fin d → ℤ}
    (hx : x ∈ (latticeBox h hh z).carrier) :
    (axisSection Q).replace x v ∈ (latticeBox h hh z).carrier := by
  rcases he with ⟨_,rfl⟩ | ⟨j,hj,hv⟩
  · simpa using hx
  let w (l : Fin m) := z (Q.dir l)
  have hw : (axisSection Q).proj x ∈ (latticeBox h hh w).carrier :=
    (latticeBox_mem hh w _).mpr fun l => (latticeBox_mem hh z x).mp hx (Q.dir l)
  have ew : w = j.val := by by_contra hn; exact (latticeBox_disjoint hh hn).le_bot ⟨hw,hj⟩
  have hv' := (latticeBox_mem hh j.val v).mp ((latticeBoxFamily hh s j).closed_carrier.frontier_subset hv)
  apply (latticeBox_mem hh z _).mpr
  intro i
  by_cases ha : ∃ l, Q.dir l = i
  · obtain ⟨l,rfl⟩ := ha
    rw [axisSection_replace_active]
    simpa only [←ew,w] using hv' l
  · rw [axisSection_replace_inactive Q _ _ (not_exists.mp ha)]
    exact (latticeBox_mem hh z x).mp hx i

theorem patch_segment_in_carrier {x : E d} {v : E m} (he : IsPatchEndpoint (latticeBoxFamily hh s) ((axisSection Q).proj x) v)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {c : Finset (Fin d → ℤ)} (hx : x ∈ meshCarrier h hh c) :
    x+t • ((axisSection Q).replace x v-x) ∈ meshCarrier h hh c := by
  obtain ⟨z,hz⟩ := mem_iUnion.mp hx
  obtain ⟨hc,hx⟩ := mem_iUnion.mp hz
  have hy := patch_preserves_cell Q hh s he hx
  have H := convex_latticeBox hh z hx hy (sub_nonneg.mpr ht.2) ht.1 (show 1-t+t=1 by ring)
  rw [show x+t • ((axisSection Q).replace x v-x) = (1-t) • x+t • (axisSection Q).replace x v by module]
  exact mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨hc,H⟩⟩

end
end FIFN.Euclidean
