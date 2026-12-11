module

public import FIFN.Proofs.Currents.ChartFunctional
public import FIFN.Proofs.Currents.TopDegree

/-! # Atomic representation and mass of integral zero-currents -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open Set MeasureTheory Filter
namespace FIFN.Euclidean

def pointCurrent {d} (x : E d) : Functional d 0 where
  toFun ω := ω.val x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def atomCurrent {d} (a : E d →₀ ℤ) : Functional d 0 :=
  ∑ x ∈ a.support, (a x : ℝ) • pointCurrent x

theorem atomCurrent_apply {d} (a : E d →₀ ℤ) (ω : Test d 0) :
    atomCurrent a ω = ∑ x ∈ a.support, (a x : ℝ) * ω.val x 0 := by
  simp [atomCurrent,pointCurrent,LinearMap.sum_apply]

private theorem jacobian_zeroDegree {d} (f : E 0 → E d) (x : E 0) : jacobian f x = 1 := by
  let A : Matrix (Fin 0) (Fin 0) ℝ := fun i j => inner ℝ (frame f x i) (frame f x j)
  exact (congrArg Real.sqrt (Matrix.det_isEmpty (A := A))).trans Real.sqrt_one

theorem exists_atoms {d} {T : Functional d 0} (hT : integerRectifiable T) :
    ∃ a : E d →₀ ℤ, atomCurrent a = T := by
  obtain ⟨f,θ,_,_,_,hs,he⟩ := hT
  simp only [volume_euclideanSpace_eq_dirac,integral_dirac,jacobian_zeroDegree,mul_one] at hs
  let w n := θ n 0
  have hlim := hs.tendsto_atTop_zero
  have hev := (Metric.tendsto_nhds.mp hlim 1 zero_lt_one)
  simp only [Real.dist_eq,sub_zero,abs_abs, eventually_atTop] at hev
  obtain ⟨N,hN⟩ := hev
  have hz (i : ℕ) (hi : N ≤ i) : w i = 0 := by
    have h := hN i hi
    have h' : |w i| < 1 := by exact_mod_cast h
    rw [abs_lt] at h'
    omega
  let a : E d →₀ ℤ := ∑ i ∈ Finset.range N, Finsupp.single (f i 0) (w i)
  refine ⟨a,?_⟩
  ext ω
  have H := (he ω).tsum_eq
  simp only [volume_euclideanSpace_eq_dirac,integral_dirac] at H
  rw [←H,tsum_eq_sum (s := Finset.range N)]
  · rw [atomCurrent_apply]
    let ev := Finsupp.liftAddHom fun x : E d => (AddMonoidHom.mulRight (ω.val x 0)).comp (Int.castAddHom ℝ)
    change ev a = _
    simp only [a,map_sum,ev,Finsupp.liftAddHom_apply_single,AddMonoidHom.comp_apply,
      AddMonoidHom.mulRight_apply,Int.coe_castAddHom,w]
    apply Finset.sum_congr rfl
    intro i _
    rw [Subsingleton.elim (frame (f i) 0) 0]
  · intro i hi
    simp [show θ i 0 = 0 from hz i (by simpa using hi)]

def scalarTest {d} (g : E d → ℝ) (hg : ContDiff ℝ (⊤:ℕ∞) g) (hc : HasCompactSupport g) :
    Test d 0 :=
  ⟨fun x => ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (E d) ℝ (Fin 0) (g x),
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (E d) ℝ (Fin 0)).toContinuousLinearEquiv.contDiff.comp hg,
    hc.comp_left (map_zero _)⟩

/-- A finite set of prescribed values in the unit interval of the real line
can be interpolated by a compactly supported smooth function of norm at most one. -/
theorem smooth_finite_interpolation {d} (s : Finset (E d)) (v : E d → ℝ)
    (hv : ∀ x ∈ s, |v x| ≤ 1) : ∃ g : E d → ℝ,
    ContDiff ℝ (⊤:ℕ∞) g ∧ HasCompactSupport g ∧
    (∀ x, |g x| ≤ 1) ∧ (∀ x ∈ s, g x = v x) := by
  obtain ⟨U,hU,hd⟩ := s.finite_toSet.t2_separation
  choose b hsub hcomp hsmooth hr hb using fun x =>
    exists_contDiff_tsupport_subset (n := (⊤:ℕ∞)) ((hU x).2.mem_nhds (hU x).1)
  let g (y : E d) := ∑ x ∈ s, v x * b x y
  have hval (x y : E d) (hx : x ∈ s) (hy : y ∈ U x) : g y = v x * b x y := by
    apply Finset.sum_eq_single_of_mem x hx
    intro z hz hn
    have hnot : y ∉ U z := fun h => Set.disjoint_left.mp (hd hz hx hn) h hy
    rw [image_eq_zero_of_notMem_tsupport (fun h => hnot (hsub z h)),mul_zero]
  have hreg (u : Finset (E d)) :
      ContDiff ℝ (⊤:ℕ∞) (fun y => ∑ x ∈ u, v x * b x y) ∧
      HasCompactSupport (fun y => ∑ x ∈ u, v x * b x y) := by
    induction u using Finset.induction_on with
    | empty => simpa using ⟨contDiff_const (n := (⊤:ℕ∞)) (𝕜 := ℝ) (E := E d) (c := (0:ℝ)),
        HasCompactSupport.zero (α := E d) (β := ℝ)⟩
    | insert x u hx ih =>
      simp only [Finset.sum_insert hx]
      exact ⟨(contDiff_const.mul (hsmooth x)).add ih.1,((hcomp x).mul_left (f := fun _ => v x)).add ih.2⟩
  refine ⟨g,(hreg s).1,(hreg s).2,?_,?_⟩
  · intro y
    by_cases he : ∃ x ∈ s, y ∈ U x
    · obtain ⟨x,hx,hy⟩ := he
      rw [hval x y hx hy,abs_mul,abs_of_nonneg (hr x (mem_range_self y)).1]
      exact (mul_le_mul (hv x hx) (hr x (mem_range_self y)).2 (hr x (mem_range_self y)).1 zero_le_one).trans_eq (by norm_num)
    · have hg : g y = 0 := Finset.sum_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => he ⟨x,hx,hsub x h⟩),mul_zero]
      simp [hg]
  · intro x hx; rw [hval x x hx (hU x).1,hb x,mul_one]

theorem mass_atomCurrent {d} (a : E d →₀ ℤ) :
    mass (atomCurrent a) = ENNReal.ofReal (∑ x ∈ a.support, |(a x : ℝ)|) := by
  apply le_antisymm
  · apply iSup_le fun ω => iSup_le fun hω => ENNReal.ofReal_le_ofReal ?_
    rw [atomCurrent_apply]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro x _
    rw [abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    simpa [Real.norm_eq_abs] using ((ω.val x).le_opNorm (0 : Fin 0 → E d)).trans (by simpa using hω x)
  · let v (x : E d) : ℝ := if 0 ≤ a x then 1 else -1
    obtain ⟨g,hg,hc,h₁,hval⟩ := smooth_finite_interpolation a.support v (by intro x _; dsimp [v]; split <;> norm_num)
    let ω := scalarTest g hg hc
    have he : atomCurrent a ω = ∑ x ∈ a.support, |(a x : ℝ)| := by
      rw [atomCurrent_apply]
      apply Finset.sum_congr rfl
      intro x hx
      change (a x : ℝ) * g x = _
      rw [hval x hx]; dsimp [v]; split <;> rename_i h
      · rw [mul_one,abs_of_nonneg (by exact_mod_cast h)]
      · rw [mul_neg_one,abs_of_neg (by exact_mod_cast lt_of_not_ge h)]
    have h := eval_le_mass (atomCurrent a) ω (fun x => by simpa [ω,scalarTest,Real.norm_eq_abs] using h₁ x)
    rw [he,abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h
    exact h

theorem support_atomCurrent {d} (a : E d →₀ ℤ) :
    support (atomCurrent a) = (a.support : Set (E d)) := by
  ext x
  constructor
  · intro hx
    by_contra hn
    apply (notMem_support_iff _ _).mpr ⟨(a.support : Set (E d))ᶜ,
      a.support.finite_toSet.isClosed.isOpen_compl,hn,?_⟩ hx
    intro ω hω
    rw [atomCurrent_apply]
    apply Finset.sum_eq_zero
    intro y hy
    have hz := image_eq_zero_of_notMem_tsupport (f := ω.val) (x := y) (fun h => hω h hy)
    simp [hz]
  · intro hx U hU hxu
    let V := U ∩ ((a.support.erase x : Finset _) : Set (E d))ᶜ
    have hV : IsOpen V := hU.inter (a.support.erase x).finite_toSet.isClosed.isOpen_compl
    obtain ⟨b,hs,hc,hb,_,hbx⟩ := exists_contDiff_tsupport_subset (n := (⊤:ℕ∞))
      (hV.mem_nhds (show x∈V from ⟨hxu,by simp⟩))
    refine ⟨scalarTest b hb hc,?_,?_⟩
    · apply Set.Subset.trans (closure_mono (show Function.support (scalarTest b hb hc).val ⊆ Function.support b from ?_)) (hs.trans inter_subset_left)
      intro y hy e
      apply hy
      change ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (E d) ℝ (Fin 0) (b y) = 0
      rw [e,map_zero]
    · rw [atomCurrent_apply,Finset.sum_eq_single_of_mem x hx]
      · change (a x : ℝ) * b x ≠ 0
        simpa [hbx] using Finsupp.mem_support_iff.mp hx
      · intro y hy hn
        change (a y : ℝ) * b y = 0
        rw [image_eq_zero_of_notMem_tsupport (fun h => (hs h).2 (Finset.mem_erase.mpr ⟨hn,hy⟩)),mul_zero]

theorem point_rectifiable {d} (x : E d) : integerRectifiable (pointCurrent x) := by
  refine ⟨fun _ _ => x, fun n _ => if n=0 then 1 else 0,fun _ => ⟨0,LipschitzWith.const _⟩,?_,?_,?_,?_⟩
  · intro n; rw [volume_euclideanSpace_eq_dirac]; exact integrable_dirac (enorm_lt_top)
  · intro n; rw [volume_euclideanSpace_eq_dirac]; exact integrable_dirac (enorm_lt_top)
  · simp only [volume_euclideanSpace_eq_dirac,integral_dirac,jacobian_zeroDegree,mul_one]
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn; simp_all
  · intro ω
    simp only [volume_euclideanSpace_eq_dirac,integral_dirac]
    apply (hasSum_ite_eq (0:ℕ) (pointCurrent x ω)).congr_fun
    intro n; by_cases hn : n=0
    · simp [hn,pointCurrent,Subsingleton.elim (frame (fun _ : E 0 => x) 0) 0]
    · simp [hn]

theorem point_integral {d} (x : E d) : integral (pointCurrent x) := by
  have he : atomCurrent (Finsupp.single x 1) = pointCurrent x := by
    ext ω; simp [atomCurrent_apply,pointCurrent]
  refine ⟨⟨?_,?_⟩,point_rectifiable x⟩
  · rw [←he,support_atomCurrent]; exact Finset.finite_toSet _ |>.isCompact
  · rw [←he,mass_atomCurrent]; exact ENNReal.ofReal_ne_top

theorem integral_zsmul {d k} {T : Functional d k} (hT : integral T) (n : ℤ) :
    integral (n • T) := by
  have H (m : ℕ) : integral (m • T) := by
    induction m with
    | zero => simpa using (integral_zero : integral (0 : Functional d k))
    | succ m ih => simpa [succ_nsmul] using integral_add ih hT
  cases n with
  | ofNat m => simpa using H m
  | negSucc m => simpa [negSucc_zsmul] using integral_neg (H (m+1))

end FIFN.Euclidean
