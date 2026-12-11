module

public import FIFN.Proofs.Cubical.FaceLoad
public import FIFN.Proofs.Cubical.AxisCoefficients

/-! # Local comparison of the two complementary coarsenings in Proposition 3.6 -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

def loadTerm {d k : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (k+1) G) (F : Cube d k) (b : Fin d) :=
  if h : b ∈ activeAxes F then 0 else ‖R (parentCell F b h false)‖ + ‖R (parentCell F b h true)‖

theorem load_eq {d k : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (k+1) G) (F : Cube d k) :
    load R F = (∑ b, loadTerm R F b)/2 := rfl

private theorem base_other {d k : ℕ} (F : Cube d k) (a b : Fin d) (h : b ∉ activeAxes F) (hne : b ≠ a) (u : Bool) :
    (parentCell F b h u).base a = F.base a := by simp [parentCell,slide,withBase,extrude,shiftVertex,hne]

private theorem extrude_slide {d k : ℕ} (F : Cube d k) (a b : Fin d) (n : ℤ) (h : b ∉ activeAxes F) :
    extrude (slide F a n) b h = slide (extrude F b h) a n := by
  apply Cube.eq_of_base_axes
  · rfl
  · exact (extrude_axes (slide F a n) b h).trans (extrude_axes F b h).symm

private theorem parallel_pair {d k : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (k+1) G)
    (F : Cube d k) (a : Fin d) (ha : a ∈ activeAxes F) :
    V (load (axisPush a false R) F) + V (load (axisPush a true R) (slide F a 1)) =
      V (load R F) + V (load R (slide F a 1)) := by
  let P := slide F a 1
  let X := axisPush a false R
  let Y := axisPush a true R
  have h (b : Fin d) :
      (loadTerm X F b,loadTerm Y P b) =
        if F.base a%2=0 then (loadTerm R P b,loadTerm R F b) else (loadTerm R F b,loadTerm R P b) := by
    by_cases hb : b ∈ activeAxes F
    · by_cases hz : F.base a%2=0 <;> simp [loadTerm,P,hb,hz]
    have hn : b ≠ a := fun e => hb (e ▸ ha)
    have he u := axis_coeff_pair a (parentCell F b hb u) R
    simp only [parent_axes,Finset.mem_insert,ha,or_true,ite_true,base_other F a b hb hn] at he
    by_cases hz : F.base a%2=0 <;> simp only [hz,ite_true,ite_false] at he ⊢
    all_goals
      simp only [loadTerm,P,axes_slide,dite_eq_right hb,parent_slide,X,Y]
      simp only [Prod.mk.injEq] at he
      rw [(he false).1,(he true).1,(he false).2,(he true).2]
  by_cases hz : F.base a%2=0 <;> simp only [hz,ite_true,ite_false] at h
  all_goals
    change V (load X F) + V (load Y P) = _
    rw [load_eq X,load_eq Y,Finset.sum_congr rfl (fun b _ => congrArg Prod.fst (h b)),
      Finset.sum_congr rfl (fun b _ => congrArg Prod.snd (h b))]
    first | rfl | exact add_comm _ _

private theorem transverse_pair {d k : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (k+1) G)
    (hbR : boundary R = 0) (F : Cube d k) (a : Fin d) (ha : a ∉ activeAxes F) :
    V (load (axisPush a false R) F) + V (load (axisPush a true R) (slide F a 1)) ≤
      V (load R F) + V (load R (slide F a 1)) := by
  let P := slide F a 1
  let C := extrude F a ha
  let X := axisPush a false R
  let Y := axisPush a true R
  let merged := fun b => if F.base a%2=0 then loadTerm X F b else loadTerm Y P b
  let inner := fun b => if F.base a%2=0 then loadTerm Y P b else loadTerm X F b
  have hAxis : merged a = loadTerm R F a + loadTerm R P a - 2*‖R C‖ ∧ inner a = 2*‖R C‖ := by
    have he := axis_coeff_pair a C R
    have hf := axis_coeff_pair a (slide C a (-1)) R
    have he' : a ∈ activeAxes C := by simp [C]
    have hp : (slide C a (-1)).base a%2=0 ↔ ¬ F.base a%2=0 := by
      change (shiftVertex F.base a (-1) a)%2=0 ↔ _; simp only [shiftVertex,ite_true]; omega
    have hbase : C.base a = F.base a := rfl
    simp only [axes_slide,ite_eq_left he',hbase,hp,slide_slide,neg_add_cancel,slide_zero] at he hf
    by_cases hz : F.base a%2=0 <;> simp only [hz,ite_true,ite_false,not_true_eq_false,not_false_eq_true] at he hf
    all_goals
      simp only [merged,inner,hz,ite_true,ite_false,loadTerm,P,axes_slide,dite_eq_right ha,parentCell,
        Bool.false_eq_true,slide_zero,extrude_slide,slide_slide,add_neg_cancel,C,X,Y] at *
      simp only [Prod.mk.injEq] at he hf
      rw [he.1,he.2,hf.1,hf.2]; constructor <;> ring
  have hOther (b : Fin d) (hne : b ≠ a) :
      merged b ≤ loadTerm R F b + loadTerm R P b ∧ inner b = 0 := by
    by_cases hb : b ∈ activeAxes F
    · by_cases hz : F.base a%2=0 <;> simp [merged,inner,hz,loadTerm,P,hb]
    have he u := axis_coeff_pair a (parentCell F b hb u) R
    simp only [parent_axes,Finset.mem_insert,ha,Ne.symm hne,false_or,ite_false,base_other F a b hb hne] at he
    by_cases hz : F.base a%2=0 <;> simp only [hz,ite_true,ite_false,Prod.mk.injEq] at he
    all_goals
      simp only [merged,inner,hz,ite_true,ite_false,loadTerm,P,axes_slide,dite_eq_right hb,parent_slide,X,Y]
      rw [(he false).1,(he true).1,(he false).2,(he true).2]
      simp only [norm_zero,add_zero,and_true]
      linarith [norm_add_le (R (parentCell F b hb false)) (R (slide (parentCell F b hb false) a 1)),
        norm_add_le (R (parentCell F b hb true)) (R (slide (parentCell F b hb true) a 1))]
  have hI : (∑ b, inner b)/2 = ‖R C‖ := by
    rw [Fintype.sum_eq_single a (fun b h => (hOther b h).2),hAxis.2]; ring
  have hm b : merged b ≤ loadTerm R F b + loadTerm R P b - if b=a then 2*‖R C‖ else 0 := by
    by_cases h : b=a
    · simpa [h] using hAxis.1.le
    · simpa [h] using (hOther b h).1
  have hM := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hm b)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hM
  have hbound : (∑ b, merged b)/2 ≤ load R F + load R P - ‖R C‖ := by rw [load_eq,load_eq]; linarith
  have hq₁ := norm_parent_le_load hbR F a ha false
  have hq₂ := norm_parent_le_load hbR P a ha true
  have hh : parentCell F a ha false = C := by simp [parentCell,C]
  have hh' : parentCell P a ha true = C := by simp [P,parentCell,C,extrude_slide]
  rw [hh] at hq₁; rw [hh'] at hq₂
  have hl : 0 ≤ (∑ b, merged b)/2 := by
    by_cases hz : F.base a%2=0
    · simpa [merged,hz,← load_eq] using load_nonneg X F
    · simpa [merged,hz,← load_eq] using load_nonneg Y P
  have H := add_le_add (V_mono_nonneg hl hbound) (le_refl (V ‖R C‖))
  have H' := H.trans (V_merge (norm_nonneg _) hq₁ hq₂)
  rw [← hI] at H'
  by_cases hz : F.base a%2=0 <;> simpa [merged,inner,hz,← load_eq,X,Y,P,add_comm] using H'

theorem face_pair_penalty {d k : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (k+1) G)
    (hb : boundary R = 0) (F : Cube d k) (a : Fin d) :
    V (load (axisPush a false R) F) + V (load (axisPush a true R) (slide F a 1)) ≤
      V (load R F) + V (load R (slide F a 1)) := by
  by_cases h : a ∈ activeAxes F
  · exact (parallel_pair R F a h).le
  · exact transverse_pair R hb F a h

end FIFN
