module

public import FIFN.Proofs.Cubical.UnitPrism
public import FIFN.Proofs.Cubical.HalfIntegral

/-! # The one-coordinate dyadic deformation and its bounded prism -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

theorem offset_coarseIndex (δ : Bool) (z : ℤ) : z+offset δ z = 2*coarseIndex z δ := by
  cases δ <;> simp [offset,coarseIndex] <;> split_ifs <;> omega

theorem boundary_sweepOp {d p : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d) (δ : Bool) (z : ℤ) (R : Chain d (p+1) G) :
    boundary (sweepOp a δ z R) = sweepOp a δ z (boundary R) := by
  by_cases h : z%2=0 <;> cases δ <;> simp [sweepOp,h]
  · simp [boundary]
  · simp [boundary]
  · exact (map_neg boundaryHom _).trans (congrArg Neg.neg (boundary_slideHom _ _ _))

@[simp] theorem sweep_single {d p : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d) (δ : Bool) (Q : Cube d p) (x : G) :
    sweep a δ (Finsupp.single Q x) = sweepOp a δ (Q.base a) (prismCell a Q x) := by
  rw [sweep,Finsupp.liftAddHom_apply_single]; simp

/-- The axis map subdivided back onto the fine unit grid. An edge becomes zero or two edges. -/
def axisPushCell {d p : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d) (δ : Bool) (Q : Cube d p) :
    G →+ Chain d p G :=
  let z := Q.base a
  let n := offset δ z
  if a ∈ activeAxes Q then
    if coarseIndex (z+1) δ = coarseIndex z δ then 0 else
      Finsupp.singleAddHom (slide Q a n) + Finsupp.singleAddHom (slide Q a (n+1))
  else Finsupp.singleAddHom (slide Q a n)

def axisPush {d p : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d) (δ : Bool) : Chain d p G →+ Chain d p G :=
  Finsupp.liftAddHom (axisPushCell a δ)

@[simp] theorem axisPush_single {d p : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d) (δ : Bool) (Q : Cube d p) (x : G) :
    axisPush a δ (Finsupp.single Q x) = axisPushCell a δ Q x := Finsupp.liftAddHom_apply_single _ _ _

private theorem transverse_sweep_faces {d p : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d) (δ : Bool) (Q : Cube d (p+1))
    (h : a ∉ activeAxes Q) (x : G) : sweep a δ (cellBoundary Q x) =
      sweepOp a δ (Q.base a) (unitPrismHom a (cellBoundary Q x)) := by
  rw [cellBoundary_axes,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have he : b ≠ a := fun e => h (e ▸ hb)
  rw [axisFaceTerm,dite_eq_left hb]
  simp only [map_sub,sweep_single,unitPrism_single,faceAt_base,shiftVertex,ite_eq_right he,add_zero]

private theorem longitudinal_sweep_faces {d p : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d) (δ : Bool) (Q : Cube d (p+1))
    (h : a ∈ activeAxes Q) (x : G) : sweep a δ (cellBoundary Q x) =
      sweepOp a δ (Q.base a+1) (Finsupp.single (slide Q a 1) x) -
      sweepOp a δ (Q.base a) (Finsupp.single Q x) := by
  rw [cellBoundary_axes,map_sum,Finset.sum_eq_single a]
  · rw [axisFaceTerm,dite_eq_left h,map_sub,sweep_single,sweep_single,prism_parallel_face,prism_parallel_face]
    simp [faceAt_base,shiftVertex]
  · intro b hb hba
    rw [axisFaceTerm,dite_eq_left hb,map_sub]
    simp only [sweep_single,prismCell,faceAt_axes]
    simp [h,hba.symm]
  · exact fun he => False.elim (he h)

private theorem coarse_collapses (δ : Bool) (z : ℤ) :
    coarseIndex (z+1) δ = coarseIndex z δ ↔ (z%2=0 ↔ δ=false) := by
  cases δ <;> simp [coarseIndex] <;> omega

theorem dyadic_prism_cell {d p : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d) (δ : Bool) (Q : Cube d (p+1)) (x : G) :
    boundary (sweep a δ (Finsupp.single Q x)) + sweep a δ (cellBoundary Q x) =
      axisPush a δ (Finsupp.single Q x) - Finsupp.single Q x := by
  simp only [sweep_single,axisPush_single,boundary_sweepOp]
  by_cases h : a ∈ activeAxes Q
  · rw [longitudinal_sweep_faces a δ Q h x,prismCell,dite_eq_left h,show boundary (0 : Chain d (p+2) G) = 0 by simp [boundary],map_zero,zero_add]
    have hz : (Q.base a+1)%2=0 ↔ ¬Q.base a%2=0 := by omega
    by_cases h₀ : Q.base a%2=0 <;> cases δ <;> simp only [axisPushCell,ite_eq_left h,coarse_collapses,hz,h₀,sweepOp,offset] <;> simp_all
  · rw [transverse_sweep_faces a δ Q h x,← map_add,unitPrism_identity]
    by_cases h₀ : Q.base a%2=0 <;> cases δ <;> simp [axisPushCell,h,h₀,sweepOp,offset]

theorem dyadic_prism_homotopy {d p : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d) (δ : Bool) (R : Chain d (p+1) G) :
    boundary (sweep a δ R) + sweep a δ (boundary R) = axisPush a δ R - R := by
  induction R using Finsupp.induction_linear with
  | zero => simp [boundary]
  | single Q x => simpa only [boundary_single] using dyadic_prism_cell a δ Q x
  | add R S hR hS =>
    simp only [map_add,boundary_add]
    linear_combination (norm := abel) hR + hS

theorem dyadic_prism_vertices {d : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d) (δ : Bool) (R : Chain d 0 G) :
    boundary (sweep a δ R) = axisPush a δ R - R := by
  induction R using Finsupp.induction_linear with
  | zero => simp [boundary]
  | add R S hR hS => simp only [map_add,boundary_add,hR,hS]; abel
  | single Q x =>
    have he : activeAxes Q = ∅ := Finset.card_eq_zero.mp (card_activeAxes Q)
    have h : a ∉ activeAxes Q := by simp [he]
    rw [sweep_single,boundary_sweepOp,prismCell,dite_eq_right h,boundary_single,cellBoundary_axes,
      extrude_axes,Finset.sum_insert h,he,Finset.sum_empty,add_zero]
    rw [axisFaceTerm,dite_eq_left (show a ∈ activeAxes (extrude Q a h) by simp)]
    have hr : coordRank (insert a (∅ : Finset (Fin d))) a = coordRank ∅ a := by rw [coordRank_insert (by simp)]; simp
    simp only [faceAt_extrude_same,ite_true,Bool.false_eq_true,ite_false,slide_zero,extrude_axes,he,hr,paritySign_self,axisPush_single]
    by_cases h₀ : Q.base a%2=0 <;> cases δ <;> simp [axisPushCell,h,h₀,sweepOp,offset]

end FIFN
