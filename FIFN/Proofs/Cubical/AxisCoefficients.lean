module

public import FIFN.Proofs.Cubical.DyadicPrism

/-! # The two adjacent coefficients under complementary coordinate shifts -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

@[simp] theorem slide_same_iff {d k : ℕ} (Q : Cube d k) (a : Fin d) {u v : ℤ} :
    slide Q a u = slide Q a v ↔ u=v := by
  constructor
  · intro h
    have he := congrArg (fun P => P.base a) h
    simpa [slide,withBase,shiftVertex] using he
  · rintro rfl; rfl

@[simp] theorem slide_eq_self {d k : ℕ} (Q : Cube d k) (a : Fin d) (u : ℤ) :
    slide Q a u = Q ↔ u=0 := by simpa only [slide_zero] using slide_same_iff Q a (u := u) (v := 0)

@[simp] theorem self_eq_slide {d k : ℕ} (Q : Cube d k) (a : Fin d) (u : ℤ) :
    Q = slide Q a u ↔ u=0 := eq_comm.trans (slide_eq_self Q a u)

theorem axis_coeff_pair {d k : ℕ} {G : Type*} [AddCommGroup G] (a : Fin d) (Q : Cube d k) (R : Chain d k G) :
    let P := slide Q a 1
    (axisPush a false R Q,axisPush a true R P) =
      if a ∈ activeAxes Q then
        if Q.base a%2=0 then (R P,R Q) else (R Q,R P)
      else if Q.base a%2=0 then (R Q+R P,0) else (0,R Q+R P) := by
  dsimp only
  induction R using Finsupp.induction_linear with
  | zero => split_ifs <;> simp
  | add R S hr hs =>
    simp only [map_add,Finsupp.add_apply]
    split_ifs at hr hs ⊢ <;> simp_all [Prod.ext_iff] <;> abel
  | single Z x =>
    by_cases line : ∃ n : ℤ, Z = slide Q a n
    · obtain ⟨n,rfl⟩ := line
      have hbase : (slide Q a n).base a = Q.base a+n := by simp [slide,withBase,shiftVertex]
      have collapse (z : ℤ) (b : Bool) : coarseIndex (z+1) b = coarseIndex z b ↔ (z%2=0 ↔ b=false) := by
        cases b <;> simp [coarseIndex] <;> omega
      simp only [axisPush_single,axisPushCell,axes_slide,hbase,collapse,offset]
      by_cases ha : a ∈ activeAxes Q <;> by_cases hz : Q.base a%2=0 <;> by_cases hn : (Q.base a+n)%2=0 <;>
        simp only [ha,hz,hn,ite_true,ite_false,Bool.false_eq_true,
          iff_true,AddMonoidHom.zero_apply,AddMonoidHom.add_apply,Finsupp.singleAddHom_apply,
          Finsupp.single_apply,slide_slide,slide_eq_self,slide_same_iff,zero_add,add_zero,Int.reduceNeg,
          Int.reduceAdd,Prod.mk.injEq] <;>
        split_ifs <;> simp_all
      all_goals first | omega | (rw [Finsupp.single_eq_of_ne' (fun h => by have := (slide_eq_self Q a _).mp h; omega)])
    · have hne (u v : ℤ) : slide Z a u ≠ slide Q a v := by
        intro hh
        have he := congrArg (fun P => slide P a (-u)) hh
        simp only [slide_slide,add_neg_cancel,slide_zero] at he
        exact line ⟨_,he⟩
      have h₀ (u : ℤ) : slide Z a u ≠ Q := by simpa using hne u 0
      have h₁ (v : ℤ) : Z ≠ slide Q a v := fun h => line ⟨v,h⟩
      have h₂ : Z ≠ Q := by simpa using h₁ 0
      simp only [axisPush_single,axisPushCell]
      split_ifs <;> simp [hne,h₀,h₁,h₂]

end FIFN
