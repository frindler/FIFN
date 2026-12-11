module

public import FIFN.Proofs.Cubical.BranchingCoarsening
public import FIFN.Statements.Young

/-! # Young's cellular lifting theorem at modulus two

The external theorem is stated for ordinary integer and mod-two cellular chains.
The passage to the order-two subgroup of the circle is proved coefficient by coefficient.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

theorem norm_half : ‖half‖ = 1/2 := by
  change ‖((1/2 : ℝ) : Circle)‖ = _
  rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).mpr (by norm_num)]
  norm_num

theorem half_ne_zero : half ≠ 0 := by
  intro h
  have e := norm_half
  rw [h,norm_zero] at e
  norm_num at e

private theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | left; rfl | right; rfl

def bitToCircle : ZMod 2 →+ Circle where
  toFun b := if b = 0 then 0 else half
  map_zero' := by simp
  map_add' a b := by
    rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
      simp [show (1+1 : ZMod 2) = 0 by decide,half_add_self]

@[simp] theorem bitToCircle_one : bitToCircle 1 = half := by simp [bitToCircle]

theorem bitToCircle_injective : Function.Injective bitToCircle := by
  intro a b h
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp_all [half_ne_zero,Ne.symm half_ne_zero]

def halfOfInt : ℤ →+ ℝ where
  toFun n := (n : ℝ)/2
  map_zero' := by simp
  map_add' a b := by simp [add_div]

theorem halfOfInt_mod (n : ℤ) : ((halfOfInt n : ℝ) : Circle) = bitToCircle (n : ZMod 2) := by
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  have he : q.comp halfOfInt = bitToCircle.comp (Int.castAddHom (ZMod 2)) := by
    ext
    simp [q,halfOfInt,half]
  exact DFunLike.congr_fun he n

def halfBits {d p : ℕ} (R : Chain d p Circle) : Chain d p (ZMod 2) :=
  R.mapRange (fun x => if x = 0 then 0 else 1) (by simp)

theorem halfBits_apply {d p : ℕ} (R : Chain d p Circle) (Q : Cube d p) :
    halfBits R Q = if R Q = 0 then 0 else 1 := rfl

theorem halfBits_support {d p : ℕ} (R : Chain d p Circle) : (halfBits R).support = R.support := by
  ext Q; simp [Finsupp.mem_support_iff,halfBits_apply]

theorem halfBits_decode {d p : ℕ} (R : Chain d p Circle) (hr : halfResidue R) :
    mapCoeff bitToCircle (halfBits R) = R := by
  ext Q
  rcases hr Q with h | h <;> simp [halfBits_apply,h,half_ne_zero]

theorem halfBits_closed {d k : ℕ} (R : Chain d (k+1) Circle) (hr : halfResidue R)
    (hb : boundary R = 0) : boundary (halfBits R) = 0 := by
  have he := congrArg boundary (halfBits_decode R hr)
  rw [boundary_mapCoeff,hb] at he
  ext Q
  apply bitToCircle_injective
  simpa using DFunLike.congr_fun he Q

theorem mass_of_halfResidue {d p : ℕ} (R : Chain d p Circle) (hr : halfResidue R) :
    mass 1 R = (R.support.card : ℝ)/2 := by
  simp only [mass_eq,one_pow,one_mul,l1,Finsupp.sum]
  calc
    _ = ∑ _Q ∈ R.support, (1/2 : ℝ) := by
      apply Finset.sum_congr rfl
      intro Q hQ
      rw [(hr Q).resolve_left (Finsupp.mem_support_iff.mp hQ),norm_half]
    _ = _ := by simp; ring

theorem mass_halfOfInt {d p : ℕ} (Z : Chain d p ℤ) :
    mass 1 (mapCoeff halfOfInt Z) = mass 1 Z / 2 := by
  simp only [mass_eq,one_pow,one_mul]
  change l1 (Z.mapRange halfOfInt halfOfInt.map_zero) = _
  rw [l1_mapRange,l1,Finsupp.sum,Finsupp.sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro Q _
  simp only [halfOfInt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,norm_div,Real.norm_ofNat,Int.norm_cast_real]

theorem youngModTwo_of_cellular (hy : Challenge.youngCellularTwo) : Intermediate.youngModTwo := by
  intro d k _
  by_cases hd : k+1 ≤ d
  · obtain ⟨C,hC,h⟩ := hy d k hd
    refine ⟨C,hC,?_⟩
    intro R hb hr
    obtain ⟨Z,hbZ,hZ,hm⟩ := h (halfBits R) (halfBits_closed R hr hb)
    refine ⟨mapCoeff halfOfInt Z,?_,by rw [boundary_mapCoeff,hbZ,map_zero],?_⟩
    · rw [← halfBits_decode R hr,← hZ]
      ext Q
      exact halfOfInt_mod (Z Q)
    · rw [mass_halfOfInt,mass_of_halfResidue R hr]
      rw [halfBits_support] at hm
      linarith
  · refine ⟨1,by norm_num,?_⟩
    intro R _ _
    rw [chain_eq_zero_of_dim (by omega) R]
    exact ⟨0,map_zero _,by simp [boundary],by simp [mass_eq]⟩

end FIFN
