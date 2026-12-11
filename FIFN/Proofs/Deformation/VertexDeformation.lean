module

public import FIFN.Proofs.Currents.GridVertices
public import FIFN.Proofs.Currents.SegmentCurrents
public import Mathlib.Topology.MetricSpace.Thickening

/-! # Deformation of integral zero-currents onto the vertices of a fixed grid -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal
open Set
namespace FIFN.Euclidean

theorem mass_current_sum {d k} {ι : Type*} (s : Finset ι) (T : ι → Functional d k) :
    mass (∑ i ∈ s, T i) ≤ ∑ i ∈ s, mass (T i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using
      (mass_add (T i) _).trans (add_le_add le_rfl ih)

theorem integral_current_sum {d k} {ι : Type*} (s : Finset ι) (T : ι → Functional d k)
    (h : ∀ i ∈ s, integral (T i)) : integral (∑ i ∈ s, T i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (integral_zero : integral (0 : Functional d k))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact integral_add (h _ (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem support_current_sum_subset {d k} {ι : Type*} (s : Finset ι) (T : ι → Functional d k)
    {K : Set (E d)} (h : ∀ i ∈ s, support (T i) ⊆ K) : support (∑ i ∈ s, T i) ⊆ K := by
  induction s using Finset.induction_on with
  | empty => simp [support_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (support_add_subset ..).trans (union_subset (h _ (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem atomCurrent_single {d} (x : E d) (c : ℤ) :
    atomCurrent (Finsupp.single x c) = (c : ℝ) • pointCurrent x := by
  by_cases hc : c = 0
  · simp [hc,atomCurrent]
  · simp [atomCurrent,Finsupp.support_single _ hc]

theorem mass_pointCurrent {d} (x : E d) : mass (pointCurrent x) = 1 := by
  have e : atomCurrent (Finsupp.single x 1) = pointCurrent x := by simp [atomCurrent_single]
  rw [←e,mass_atomCurrent]; simp

theorem dist_segmentPath_right {d} (a b : E d) {t : ℝ} (ht : t ∈ Icc 0 1) :
    dist (segmentPath a b t) b ≤ dist b a := by
  rw [dist_eq_norm,dist_eq_norm,show segmentPath a b t - b = (t-1) • (b-a) by
    rw [sub_smul,one_smul]; unfold segmentPath; abel,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)

/-- Each atom moves to the lower vertex of its mesh cube. The directed segments
give an integral homotopy. Coincident vertices can only decrease the mass. -/
theorem deform_zeroCurrent {d} {T : Functional d 0} (hT : integerRectifiable T)
    {h : ℝ} (hh : 0 < h) :
    ∃ (B : Chain d 0 ℤ) (Q : Functional d 1), integral Q ∧
      T = chainCurrent h (castInt B) + bdry Q ∧
      mass (chainCurrent h (castInt B)) ≤ mass T ∧
      mass Q ≤ ENNReal.ofReal (d*h) * mass T ∧
      support Q ⊆ Metric.cthickening (d*h) (support T) := by
  obtain ⟨a,rfl⟩ := exists_atoms hT
  let v (x : E d) := lowerVertex h x
  let y x := gridPoint h (v x)
  let B : Chain d 0 ℤ := ∑ x ∈ a.support, Finsupp.single (gridVertex (v x)) (a x)
  let q x := (a x : ℝ) • segmentCurrent (y x) x
  let Q := ∑ x ∈ a.support, q x
  have hB : chainCurrent h (castInt B) = ∑ x ∈ a.support, (a x : ℝ) • pointCurrent (y x) := by
    simp only [B,map_sum,castInt,mapCoeff_single,Int.coe_castAddHom,chainCurrent_eq_linearCombination]
    exact Finset.sum_congr rfl fun x _ => vertex_current h (v x) _
  have hq x : bdry (q x) = (a x : ℝ) • pointCurrent x - (a x : ℝ) • pointCurrent (y x) := by
    simp [q,bdry_segmentCurrent,smul_sub]
  have hd x : dist x (y x) ≤ d*h := dist_lowerVertex hh x
  have ha : mass (atomCurrent a) = ∑ x ∈ a.support, ENNReal.ofReal |(a x : ℝ)| := by
    rw [mass_atomCurrent,ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  refine ⟨B,Q,integral_current_sum _ q (fun x _ => ?_),?_,?_,?_,?_⟩
  · dsimp only [q]
    rw [Int.cast_smul_eq_zsmul ℝ (a x) (segmentCurrent (y x) x)]
    exact integral_zsmul (segment_integral ..) _
  · have H (s : Finset (E d)) : bdry (∑ x ∈ s, q x) = ∑ x ∈ s, bdry (q x) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih => simp [hx,ih]
    rw [hB,show Q = _ from rfl,H]
    simp only [hq,Finset.sum_sub_distrib,atomCurrent]
    abel
  · rw [hB,ha]
    exact (mass_current_sum ..).trans (Finset.sum_le_sum fun x _ => by simp [mass_smul,mass_pointCurrent])
  · rw [ha,Finset.mul_sum]
    apply (mass_current_sum ..).trans (Finset.sum_le_sum fun x _ => ?_)
    change mass ((a x : ℝ) • segmentCurrent (y x) x) ≤ ENNReal.ofReal (d*h) * ENNReal.ofReal |(a x:ℝ)|
    rw [mass_smul,mul_comm (ENNReal.ofReal (d*h))]
    exact mul_le_mul_of_nonneg_left ((mass_segmentCurrent ..).trans (ENNReal.ofReal_le_ofReal (by simpa only [dist_eq_norm] using hd x))) zero_le
  · apply support_current_sum_subset
    intro x hx z hz
    obtain ⟨t,ht,rfl⟩ := support_segmentCurrent _ _ (support_smul_subset _ _ hz)
    exact Metric.mem_cthickening_of_dist_le _ x _ _ (by rwa [support_atomCurrent])
      ((dist_segmentPath_right _ _ ht).trans (hd x))

end FIFN.Euclidean
