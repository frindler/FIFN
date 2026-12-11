module

public import FIFN.Proofs.Cubical.Young
public import FIFN.Proofs.Cubical.Prism

/-! # Cellular fillings, qualitative lifts and top-dimensional rigidity -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

private theorem partial_prism_exists {d p : ℕ} {G : Type*} [AddCommGroup G]
    (δ : Shift d) (A : Finset (Fin d)) {B : Chain d p G} (hb : isCycle B) :
    ∃ P : Chain d (p+1) G, boundary P = partialPush δ A B - B := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simp [partialPush_empty,boundary]⟩
  | insert a A ha ih =>
    obtain ⟨P,hP⟩ := ih
    have hc := sweep_cycle a (δ a) (cycle_of_difference hb hP)
    refine ⟨P+sweep a (δ a) (partialPush δ A B),?_⟩
    rw [boundary_add,hP,hc,←partialPush_insert δ ha]
    abel

private theorem telescope_prisms {d k : ℕ} {G : Type*} [AddCommGroup G] {R : Chain d (k+1) G}
    (hb : boundary R = 0) (n : ℕ) (σ : Fin n → Shift d) :
    ∃ P : Chain d (k+2) G, boundary P = subdivide (2^n) (iterCoarsen R n σ) - R := by
  induction n with
  | zero => exact ⟨0,by simp [iterCoarsen,boundary]⟩
  | succ j ih =>
    let τ (i : Fin j) := σ i.castSucc
    let δ := σ (Fin.last j)
    let Y := iterCoarsen R j τ
    have hc : isCycle Y := by
      rintro l e; have he : k=l := by omega
      subst l; exact iterCoarsen_cycle hb j τ
    obtain ⟨P,hP⟩ := ih τ
    obtain ⟨X,hX⟩ := partial_prism_exists δ Finset.univ hc
    refine ⟨P+subdivide (2^j) X,?_⟩
    rw [boundary_add,hP,boundary_subdivide,hX,partialPush_univ,subdivide_sub,subdivide_comp,pow_succ']
    change subdivide (2^j) Y - R + (subdivide (2*2^j) (coarsen δ Y)-subdivide (2^j) Y) = _
    unfold iterCoarsen
    abel

/-- Positive-degree homology of the finite-support cubical chain complex of Euclidean
space vanishes over every abelian coefficient group. -/
theorem cubical_cycle_bounds {d k : ℕ} {G : Type*} [AddCommGroup G] {R : Chain d (k+1) G}
    (hb : boundary R = 0) : ∃ P : Chain d (k+2) G, boundary P = R := by
  by_cases hd : k+1 ≤ d
  · obtain ⟨N,hN⟩ := many_terminal_histories hd R
    have hex : ∃ σ : Fin N → Shift d, iterCoarsen R N σ = 0 := by
      by_contra! hn
      have h1 := average_mono (f := fun _ : Fin N → Shift d => (1:ℝ))
        (g := fun σ => ((iterCoarsen R N σ).support.card : ℝ))
        (fun σ => by exact_mod_cast (Finsupp.support_nonempty_iff.mpr (hn σ)).card_pos)
      rw [average_const] at h1
      linarith
    obtain ⟨σ,hσ⟩ := hex
    obtain ⟨P,hP⟩ := telescope_prisms hb N σ
    rw [hσ,subdivide_zero,zero_sub] at hP
    refine ⟨0-P,by rw [boundary_sub,hP]; simp [boundary]⟩
  · rw [chain_eq_zero_of_dim (by omega) R]
    exact ⟨0,by simp [boundary]⟩

/-- Even without a uniform mass estimate, mod-two cycles always have integral cycle lifts. -/
theorem modTwo_integral_cycle_lift {d k} (A : Chain d (k+1) (ZMod 2)) (hb : boundary A = 0) :
    ∃ Z : Chain d (k+1) ℤ, boundary Z = 0 ∧ mapCoeff (Int.castAddHom (ZMod 2)) Z = A := by
  obtain ⟨B,hB⟩ := cubical_cycle_bounds hb
  let C := B.mapRange (fun x : ZMod 2 => (x.val : ℤ)) (by simp)
  have he : mapCoeff (Int.castAddHom (ZMod 2)) C = B := by
    ext Q
    change (((B Q).val : ℤ) : ZMod 2) = B Q
    simp
  refine ⟨boundary C,boundary_boundary _,?_⟩
  rw [←boundary_mapCoeff,he,hB]

theorem top_cycle_zero {k : ℕ} {G : Type*} [AddCommGroup G]
    (R : Chain (k+1) (k+1) G) (hb : boundary R = 0) : R=0 := by
  obtain ⟨P,hP⟩ := cubical_cycle_bounds hb
  rw [chain_eq_zero_of_dim (by omega) P] at hP
  simpa [boundary] using hP.symm

/-- For a codimension-one cubical boundary the filling is unique. Its coefficients
are integers as soon as its boundary coefficients are integers. The sharp constant is one. -/
theorem filling_codimension_one {k : ℕ} (T : Chain (k+1) k ℤ) (R : Chain (k+1) (k+1) ℝ)
    (hb : boundary R = castInt T) : ∃ S : Chain (k+1) (k+1) ℤ,
      castInt S = R ∧ boundary S = T ∧ mass 1 S = mass 1 R := by
  have hm : boundary (modOne R) = 0 := by rw [modOne,boundary_mapCoeff,hb]; exact modOne_castInt T
  obtain ⟨S,hS⟩ := (integral_iff_modOne_zero R).mpr (top_cycle_zero _ hm)
  refine ⟨S,hS,castInt_injective ?_,?_⟩
  · rw [←hb,←hS]; exact (boundary_mapCoeff _ S).symm
  · rw [←mass_castInt 1 S,hS]

/-- The quotient map on finite cycles is surjective in positive degree. -/
theorem circle_cycle_lift {d k} (R : Chain d (k+1) Circle) (hb : boundary R=0) :
    ∃ Z : Chain d (k+1) ℝ, modOne Z = R ∧ boundary Z = 0 := by
  obtain ⟨B,hB⟩ := cubical_cycle_bounds hb
  refine ⟨boundary (representativeChain B),?_,boundary_boundary _⟩
  change mapCoeff _ (boundary _) = _
  rw [←boundary_mapCoeff]
  exact (congrArg boundary (modOne_representative B)).trans hB

/-- The unquantified integral-filling problem always has a solution. Only its mass
relative to a real competitor is at issue in Theorem 1.4. -/
theorem integral_filling_exists {d k} (T : Chain d k ℤ) (R : Chain d (k+1) ℝ) (hb : boundary R = castInt T) :
    ∃ S : Chain d (k+1) ℤ, boundary S = T := by
  have hm : boundary (modOne R) = 0 := by rw [modOne,boundary_mapCoeff,hb]; exact modOne_castInt T
  obtain ⟨Z,hZ,hbZ⟩ := circle_cycle_lift _ hm
  obtain ⟨S,hS⟩ := (integral_iff_modOne_zero (R-Z)).mpr (by rw [map_sub,hZ,sub_self])
  refine ⟨S,castInt_injective ?_⟩
  change mapCoeff _ (boundary S) = _
  rw [←boundary_mapCoeff]
  change boundary (castInt S) = _
  rw [hS,boundary_sub,hbZ,sub_zero,hb]

theorem lifting_of_filling (hf : Challenge.theorem1_4) : Challenge.theorem1_5 := by
  intro d k hd
  obtain ⟨C,hC,h⟩ := hf d k hd
  refine ⟨1+C,by linarith,?_⟩
  intro R hb
  let X := representativeChain R
  have hx : modOne X = R := modOne_representative R
  have hxm : mass 1 X = mass 1 R := mass_representative 1 R
  have hc : modOne (boundary X) = 0 := by
    change mapCoeff _ (boundary X) = _
    rw [← boundary_mapCoeff]
    exact (congrArg boundary hx).trans hb
  obtain ⟨T,hT⟩ := (integral_iff_modOne_zero (boundary X)).mpr hc
  obtain ⟨S,hs,hm⟩ := h T X hT.symm
  refine ⟨X-castInt S,by rw [map_sub,hx,modOne_castInt,sub_zero],?_,?_⟩
  · rw [boundary_sub,castInt,boundary_mapCoeff,hs]
    exact sub_eq_zero.mpr hT.symm
  · have hsub := mass_sub_le 1 (by norm_num) X (castInt S)
    rw [mass_castInt] at hsub
    rw [hxm] at hsub hm
    linarith

private theorem bitToCircle_half {d p} (A : Chain d p (ZMod 2)) :
    halfResidue (mapCoeff bitToCircle A) := by
  intro Q
  change (if A Q = 0 then 0 else half) = 0 ∨ (if A Q = 0 then 0 else half) = half
  split <;> simp

private theorem bitToCircle_support {d p} (A : Chain d p (ZMod 2)) :
    (mapCoeff bitToCircle A).support = A.support := by
  ext Q
  simp [Finsupp.mem_support_iff,bitToCircle_injective.eq_iff' (map_zero bitToCircle)]

theorem youngCellularTwo_of_lifting (hl : Challenge.theorem1_5) : Challenge.youngCellularTwo := by
  intro d k hd
  obtain ⟨C,hC,h⟩ := hl d k (by omega)
  refine ⟨C,hC,?_⟩
  intro A hA
  let R := mapCoeff bitToCircle A
  have hb : boundary R = 0 := by simp [R,boundary_mapCoeff,hA]
  obtain ⟨X,hX,hbX,hm⟩ := h R hb
  have ht : twiceIntegral X := (twiceIntegral_iff X).mpr (hX ▸ bitToCircle_half A)
  obtain ⟨Z,hZ⟩ := ht
  have he : mapCoeff halfOfInt Z = X := by
    ext Q
    have hc : X Q + X Q = (Z Q : ℝ) := DFunLike.congr_fun hZ Q
    change (Z Q : ℝ)/2 = X Q
    linarith
  have hzero : boundary Z = 0 := by
    apply castInt_injective
    rw [map_zero]
    change mapCoeff _ (boundary Z) = _
    rw [←boundary_mapCoeff]
    change boundary (castInt Z) = _
    rw [←hZ,boundary_add,hbX,zero_add]
  refine ⟨Z,hzero,?_,?_⟩
  · ext Q
    apply bitToCircle_injective
    change bitToCircle (Z Q : ZMod 2) = bitToCircle (A Q)
    rw [←halfOfInt_mod]
    exact (congrArg (fun x : ℝ => (x : Circle)) (DFunLike.congr_fun he Q)).trans (DFunLike.congr_fun hX Q)
  · have hhalf := mass_halfOfInt Z
    rw [he] at hhalf
    rw [mass_of_halfResidue R (bitToCircle_half A)] at hm
    change mass 1 X ≤ C*((mapCoeff bitToCircle A).support.card/2 : ℝ) at hm
    rw [bitToCircle_support] at hm
    linarith

/-- Theorems 1.4 and 1.5 are equivalent. Combined with the multiscale proof, their
remaining uniform estimate is equivalent to Young's modulus-two statement. -/
theorem cubical_filling_iff_young : Challenge.theorem1_4 ↔ Challenge.youngCellularTwo :=
  ⟨fun h => youngCellularTwo_of_lifting (lifting_of_filling h),
    fun h => cubical_filling_of_young (youngModTwo_of_cellular h)⟩

end FIFN
