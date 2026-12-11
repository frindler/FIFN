module

public import FIFN.Proofs.Currents.Locality
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-! # Smooth pushforward of a current localized by a compact cutoff -/
@[expose] public section
noncomputable section
open scoped Classical ENNReal Topology
open Set Filter
namespace FIFN.Euclidean

theorem smooth_pullback {n d k} {f : E n → E d} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (ω : Test d k) : ContDiff ℝ (⊤ : ℕ∞)
      (fun x => (ω.val (f x)).compContinuousLinearMap (fderiv ℝ f x)) := by
  let L : Covector n k →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E n) ℝ := ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
    (E := E n) (F := ℝ) (ι := Fin k)
  let L' : Covector d k →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E d) ℝ := ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
    (E := E d) (F := ℝ) (ι := Fin k)
  let M := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin k => E n) (fun _ => E d) ℝ
  let C := ContinuousMultilinearMap ℝ (fun _ : Fin k => E n) ℝ
  let J : C →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin k => E n) ℝ := ContinuousMultilinearMap.toMultilinearMapLinear
  have : FiniteDimensional ℝ C := FiniteDimensional.of_injective J
    ContinuousMultilinearMap.toMultilinearMap_injective
  have hL : L.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr
    ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  have hm := (M.contDiff.comp (contDiff_pi.mpr (fun _ : Fin k => hf.fderiv_right (by simp)))).clm_apply
    (L'.contDiff.comp (ω.property.1.comp hf))
  have H := L.toLinearMap.leftInverse.toContinuousLinearMap.contDiff.comp hm
  convert! H using 1
  funext x
  exact (LinearMap.leftInverse_apply_of_inj hL _).symm

/-- Pull back a test form and multiply by a smooth compactly supported scalar. -/
def pullTest {n d k} (f : E n → E d) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (χ : E n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) :
    Test d k →ₗ[ℝ] Test n k where
  toFun ω := ⟨fun x => χ x • (ω.val (f x)).compContinuousLinearMap (fderiv ℝ f x),
    hχ.smul (smooth_pullback hf ω),hc.smul_right⟩
  map_add' ω η := by apply Subtype.ext; funext x; ext v; exact mul_add _ _ _
  map_smul' c ω := by apply Subtype.ext; funext x; ext v; exact mul_left_comm _ _ _

/-- A cutoff equal to one near the current's support gives the usual smooth pushforward. -/
def pushWithCut {n d k} (f : E n → E d) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (χ : E n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ)
    (T : Functional n k) : Functional d k := T.comp (pullTest f hf χ hχ hc)

theorem eval_eq_of_local {d k} (T : Functional d k) (ω η : Test d k)
    (h : ∀ x ∈ support T, ω.val =ᶠ[𝓝 x] η.val) : T ω = T η := by
  apply sub_eq_zero.mp
  rw [←eval_test_sub]
  apply eval_zero_off_support
  apply disjoint_left.mpr
  intro x hx hs
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  filter_upwards [h x hs] with y hy
  exact sub_eq_zero.mpr hy

theorem bdry_pushWithCut {n d k} (f : E n → E d) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (χ : E n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ)
    (T : Functional n (k+1)) (h1 : ∀ x ∈ support T, χ =ᶠ[𝓝 x] 1) :
    bdry (pushWithCut f hf χ hχ hc T) = pushWithCut f hf χ hχ hc (bdry T) := by
  ext ω
  apply eval_eq_of_local T
  intro x hx
  filter_upwards [(h1 x hx).eventually_nhds] with y hy
  have H : (pullTest f hf χ hχ hc ω).val =ᶠ[𝓝 y]
      fun z => (ω.val (f z)).compContinuousLinearMap (fderiv ℝ f z) := by
    filter_upwards [hy] with z hz
    change χ z • _ = _
    rw [show χ z = 1 from hz,one_smul]
  change χ y • (extDeriv ω.val (f y)).compContinuousLinearMap _ = extDeriv _ y
  rw [show χ y = 1 from (show χ =ᶠ[𝓝 y] 1 from hy).eq_of_nhds,one_smul,H.extDeriv_eq]
  exact (extDeriv_pullback (r := (⊤ : ℕ∞)) (ω := ω.val) (f := f) (x := y)
    (ω.property.1.differentiable (by simp)).differentiableAt hf.contDiffAt (by simp)).symm

theorem support_pushWithCut {n d k} (f : E n → E d) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (χ : E n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ)
    (T : Functional n k) (hT : IsCompact (support T)) :
    support (pushWithCut f hf χ hχ hc T) ⊆ f '' support T := by
  intro y hy
  by_contra hn
  apply (notMem_support_iff _ _).mpr ⟨_,(hT.image hf.continuous).isClosed.isOpen_compl,hn,?_⟩ hy
  intro ω hω
  apply eval_zero_off_support T
  apply disjoint_left.mpr
  intro x hx hs
  have hpre : tsupport (pullTest f hf χ hχ hc ω).val ⊆ f ⁻¹' tsupport ω.val := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage hf.continuous)
    intro z hz
    apply subset_tsupport
    intro he; apply hz
    change χ z • (ω.val (f z)).compContinuousLinearMap _ = 0
    rw [he]; exact smul_zero _
  exact hω (hpre hx) ⟨x,hs,rfl⟩

end FIFN.Euclidean
