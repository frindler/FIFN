module
public import FIFN.Proofs.Deformation.MeshSkeletonDescent

/-! # The cubical skeleton and its finite list of coordinate directions -/
@[expose] public section
noncomputable section
open scoped NNReal ENNReal Topology Classical
open Set Filter Metric
namespace FIFN.Euclidean

def meshDirections (d m : ℕ) : List (Cube d m) :=
  (Finset.univ : Finset {s : Finset (Fin d) // s.card=m}).toList.map
    (fun s => ⟨fun _ => 0,s.val.orderEmbOfFin s.property⟩)

theorem mem_meshDirections {d m} {s : Finset (Fin d)} (hs : s.card=m) :
    ∃ Q ∈ meshDirections d m, activeAxes Q = s := by
  let v : {s : Finset (Fin d) // s.card=m} := ⟨s,hs⟩
  let Q : Cube d m := ⟨fun _ => 0,s.orderEmbOfFin hs⟩
  exact ⟨Q,List.mem_map.mpr ⟨v,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩,Finset.image_orderEmbOfFin_univ _ _⟩

theorem wallConditions_all {d j} (h : ℝ) :
    wallConditions h (meshDirections d (j+1)) = meshSkeleton h j := by
  ext x
  let v := Finset.univ.filter fun i : Fin d => ¬ onMesh h (x i)
  change (x ∈ ⋂ Q ∈ meshDirections d (j+1), meshWallsOn h (activeAxes Q)) ↔ v.card ≤ j
  constructor
  · intro H
    by_contra! hn
    obtain ⟨s,hsv,hs⟩ := Finset.exists_subset_card_eq (s := v) (show j+1 ≤ v.card by omega)
    obtain ⟨Q,hQ,e⟩ := mem_meshDirections hs
    obtain ⟨i,hi,hg⟩ := mem_iInter.mp (mem_iInter.mp H Q) hQ
    exact (Finset.mem_filter.mp (hsv (e ▸ hi))).2 hg
  · intro hc; apply mem_iInter.mpr; intro Q; apply mem_iInter.mpr; intro _
    by_contra hn
    have hv : activeAxes Q ⊆ v := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => hn ⟨i,hi,h⟩⟩
    have h := Finset.card_le_card hv
    rw [card_activeAxes] at h
    omega

theorem isClosed_meshSkeleton {d} {h : ℝ} (hh : 0<h) (j : ℕ) : IsClosed (meshSkeleton (d := d) h j) := by
  rw [←wallConditions_all]; exact isClosed_wallConditions hh _

/-- Full descent from ambient space to the dimension of the input current. -/
theorem deformation_to_mesh_skeleton (d k : ℕ) :
    ∃ C : ℝ≥0, 0<C ∧ ∀ (ε : ℝ≥0) (hε : 0<ε) (R : Functional d (k+1)),
    normal R → integral (bdry R) → ∃ c : Finset (Fin d → ℤ),
      meshCarrier ε hε c ⊆ cthickening (d*(ε:ℝ)) (support R) ∧
      Nonempty (MeshDecomposition R ε C (meshCarrier ε hε c) (meshSkeleton ε (k+1))) := by
  obtain ⟨C,hC,h⟩ := mesh_deform_axis_list (by omega : k+1 < (k+1)+1) (meshDirections d ((k+1)+1))
  refine ⟨C,hC,?_⟩
  intro ε hε R hR hi
  obtain ⟨c,hc,hs⟩ := finite_mesh_carrier (h := (ε:ℝ)) hε (support_compact hR)
  exact ⟨c,hs,wallConditions_all (j := k+1) (ε:ℝ) ▸ h ε hε c R hR hi hc⟩

end FIFN.Euclidean
