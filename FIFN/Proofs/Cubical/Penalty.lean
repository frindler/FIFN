module

public import FIFN.Proofs.Cubical.FacePair
public import FIFN.Proofs.Cubical.Prism

/-! # Summation of the local face comparisons on the unit grid -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

def unitPenalty {d k : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (k+1) G) :=
  ∑ F ∈ allFaces R, V (load R F)

theorem load_off_faces {d k : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (k+1) G) {F : Cube d k} (h : F ∉ allFaces R) :
    load R F = 0 := by
  have he : incident R F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun Q hQ =>
    h (Finset.mem_biUnion.mpr ⟨Q,(Finset.mem_filter.mp hQ).1,(Finset.mem_filter.mp hQ).2⟩))
  simp [load,faceSum_eq _ norm_zero,he]

theorem penalty_hasSum {d k : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (k+1) G) :
    HasSum (fun F => V (load R F)) (unitPenalty R) := by
  apply hasSum_sum_of_ne_finset_zero
  intro F hF; simp [load_off_faces R hF]

theorem unitPenalty_balance {d k : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (k+1) G) :
    branching 1 R + unitPenalty R = (k+1 : ℝ)*weightedMass (fun x => V ‖x‖) 1 R := by
  simp only [branching,one_pow,one_mul,unitPenalty,← Finset.sum_add_distrib,beta,load,faceSum_eq _ norm_zero,sub_add_cancel,
    ← Finset.sum_div,sum_incident,weightedMass,Finsupp.sum]
  ring

def slideEquiv {d p : ℕ} (a : Fin d) (n : ℤ) : Cube d p ≃ Cube d p where
  toFun Q := slide Q a n
  invFun Q := slide Q a (-n)
  left_inv Q := by simp
  right_inv Q := by simp

theorem axis_penalty {d k : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (k+1) G) (hb : boundary R = 0) (a : Fin d) :
    unitPenalty (axisPush a false R) + unitPenalty (axisPush a true R) ≤ 2 * unitPenalty R := by
  let e : Cube d k ≃ Cube d k := slideEquiv a 1
  let X := axisPush a false R
  let Y := axisPush a true R
  have hX := penalty_hasSum X
  have hY := e.hasSum_iff.mpr (penalty_hasSum Y)
  have hR := penalty_hasSum R
  have hR' := e.hasSum_iff.mpr hR
  have H := (hX.add hY).summable.tsum_le_tsum (fun F => face_pair_penalty R hb F a) (hR.add hR').summable
  rw [two_mul]
  exact ((hX.add hY).tsum_eq.symm.le.trans H).trans (hR.add hR').tsum_eq.le

theorem axisPush_boundary_cycle {d k : ℕ} {G : Type*} [AddCommGroup G] {B : Chain d (k+1) G}
    (hb : boundary B = 0) (a : Fin d) (δ : Bool) : boundary (axisPush a δ B) = 0 := by
  have h := dyadic_prism_homotopy a δ B
  rw [hb,map_zero,add_zero] at h
  have h' := congrArg boundary h
  simpa [hb] using h'.symm

theorem partialPush_cycle {d k : ℕ} {G : Type*} [AddCommGroup G] {B : Chain d (k+1) G} (hb : boundary B = 0)
    (A : Finset (Fin d)) (δ : Shift d) : boundary (partialPush δ A B) = 0 := by
  induction A using Finset.induction_on with
  | empty => simpa [partialPush_empty] using hb
  | insert a A ha ih => rw [← partialPush_insert δ ha]; exact axisPush_boundary_cycle ih _ _

theorem partialPush_congr {d p : ℕ} {G : Type*} [AddCommGroup G] {δ τ : Shift d} (A : Finset (Fin d))
    (h : ∀ a ∈ A, δ a = τ a) (R : Chain d p G) : partialPush δ A R = partialPush τ A R := by
  induction A using Finset.induction_on with
  | empty => simp [partialPush_empty]
  | insert a A ha ih =>
    rw [← partialPush_insert δ ha,← partialPush_insert τ ha,h a (by simp),ih (fun c hc => h c (by simp [hc]))]

def flipShift {d : ℕ} (a : Fin d) : Shift d ≃ Shift d where
  toFun δ := Function.update δ a (!(δ a))
  invFun δ := Function.update δ a (!(δ a))
  left_inv δ := by funext b; by_cases h : b=a <;> simp [h]
  right_inv δ := by funext b; by_cases h : b=a <;> simp [h]

theorem partial_penalty {d k : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (k+1) G)
    (hb : boundary R = 0) (A : Finset (Fin d)) :
    average (fun δ => unitPenalty (partialPush δ A R)) ≤ unitPenalty R := by
  induction A using Finset.induction_on with
  | empty => simp [partialPush_empty,average_const]
  | insert a A ha ih =>
    let E := flipShift a
    let f := fun δ => unitPenalty (partialPush δ (insert a A) R)
    let g := fun δ => unitPenalty (partialPush δ A R)
    have he δ : partialPush (E δ) A R = partialPush δ A R := partialPush_congr _ (fun b hb => by
      have hne : b ≠ a := fun e => ha (e ▸ hb)
      simp [E,flipShift,hne]) R
    have step δ : f δ + f (E δ) ≤ 2*g δ := by
      have H := axis_penalty _ (partialPush_cycle hb A δ) a
      dsimp only [f,g]
      rw [← partialPush_insert δ ha,← partialPush_insert (E δ) ha,he]
      have hEa : E δ a = !(δ a) := by simp [E,flipShift]
      rw [hEa]
      cases h : δ a <;> simpa [add_comm] using H
    have H := average_mono step
    have he' : average (fun δ => f (E δ)) = average f := by unfold average; rw [E.sum_comp]
    rw [average_add,he',average_mul] at H
    change average g ≤ _ at ih
    change average f ≤ _
    linarith

end FIFN
