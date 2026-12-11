module
public import FIFN.Proofs.Deformation.SmoothDeformationIntegrality
public import FIFN.Proofs.Deformation.VertexRepresentation

/-! # Projecting a localized normal current onto a coordinate space -/
@[expose] public section
noncomputable section
open scoped BigOperators NNReal ENNReal Classical Topology
open Set Filter Metric MeasureTheory
namespace FIFN.Euclidean

def weightedCurrent {d k} (χ : E d → ℝ) (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (T : Functional d k) : Functional d k where
  toFun ω := T (multiplyTest χ hχ ω)
  map_add' ω η := by rw [←map_add]; congr 1; apply Subtype.ext; funext x; exact smul_add ..
  map_smul' r ω := by rw [←map_smul]; congr 1; apply Subtype.ext; funext x; exact smul_comm (χ x) r (ω.val x)

private theorem weightedMassFinite {d k} (χ : E d → ℝ) (hχ : ContDiff ℝ (⊤:ℕ∞) χ)
    (hI : ∀ x, χ x ∈ Icc 0 1) (T : Functional d k) (hm : mass T ≠ ⊤) :
    mass (weightedCurrent χ hχ T) ≠ ⊤ := by
  apply ne_top_of_le_ne_top hm
  refine iSup_le fun ω => iSup_le fun hω => eval_le_mass T _ fun x => ?_
  change ‖χ x • ω.val x‖ ≤ 1
  rw [norm_smul,Real.norm_of_nonneg (hI x).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hI x).2).trans (hω x)

theorem weightedCurrent_normal {d k} (χ : E d → ℝ) (hχ : ContDiff ℝ (⊤:ℕ∞) χ)
    (hc : HasCompactSupport χ) (hI : ∀ x, χ x ∈ Icc 0 1) (T : Functional d k) (hn : normal T) :
    normal (weightedCurrent χ hχ T) := by
  have hs : support (weightedCurrent χ hχ T) ⊆ support T := by
    intro x hx
    by_contra ho
    obtain ⟨V,hV,hxV,hz⟩ := (notMem_support_iff _ _).mp ho
    exact (notMem_support_iff _ _).mpr ⟨V,hV,hxV,fun ω hω => hz (multiplyTest χ hχ ω) ((tsupport_smul_subset_right ..).trans hω)⟩ hx
  have hK := (support_compact hn).of_isClosed_subset (isClosed_support _) hs
  have hm := weightedMassFinite χ hχ hI T (mass_finite hn)
  cases k with
  | zero => exact ⟨hK,hm⟩
  | succ k =>
    refine ⟨hK,hm,?_⟩
    let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ (E d) ℝ
    obtain ⟨B,hB⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hχ.continuous_fderiv (by simp))
    have hB₀ := (norm_nonneg _).trans (hB 0)
    let C := (mass (bdry T)).toReal + (mass T).toReal*(((k:ℝ)+1)*B)
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b := ENNReal.ofReal C)
    refine iSup_le fun ω => iSup_le fun hω => ENNReal.ofReal_le_ofReal ?_
    let η := multiplyTest χ hχ (exterior ω) - exterior (multiplyTest χ hχ ω)
    have he x : η.val x = -(L (((fderiv ℝ χ x).smulRight (ω.val x)))) := by
      have D := ((hχ.differentiable (by simp) x).hasFDerivAt.smul ((ω.property.1.differentiable (by simp) x).hasFDerivAt)).fderiv
      change χ x • L (fderiv ℝ ω.val x) - L (fderiv ℝ (χ • ω.val) x) = _
      rw [D,map_add,map_smul]; abel
    have hη x : ‖η.val x‖ ≤ ((k:ℝ)+1)*B := by
      rw [he,norm_neg]
      apply (ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hω x)).trans (hB x)
    have H := abs_eval_le (mass_finite hn) η (mul_nonneg (by positivity) hB₀) hη
    have H' := abs_eval_le (mass_finite (normal_bdry hn)) (multiplyTest χ hχ ω) zero_le_one (fun x => by
      change ‖χ x • ω.val x‖ ≤ 1; rw [norm_smul,Real.norm_of_nonneg (hI x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hI x).2).trans (hω x))
    change |T (multiplyTest χ hχ (exterior ω))| ≤ C
    have e : T (multiplyTest χ hχ (exterior ω)) = bdry T (multiplyTest χ hχ ω) + T η := by
      rw [show T η = _ from eval_test_sub ..]; change _ = T _ + (_ - T _); abel
    rw [e]
    exact (abs_add_le ..).trans (by simpa only [C,mul_one] using add_le_add H' H)

theorem normal_push_with_cut {d m k} (f : E d → E m) (hf : ContDiff ℝ (⊤:ℕ∞) f)
    (b : ContDiffBump (0:E d)) (T : Functional d k) (hn : normal T)
    (hb : support T ⊆ ball 0 b.rIn) : normal (pushWithCut f hf b b.contDiff b.hasCompactSupport T) := by
  have hs := ((support_compact hn).image hf.continuous).of_isClosed_subset (isClosed_support _) (support_pushWithCut f hf b b.contDiff b.hasCompactSupport T (support_compact hn))
  have hm := mass_cut_push_finite hf b b.contDiff b.hasCompactSupport (fun x => ⟨b.nonneg,b.le_one⟩) (mass_finite hn)
  cases k with
  | zero => exact ⟨hs,hm⟩
  | succ k =>
    refine ⟨hs,hm,?_⟩
    rw [bdry_pushWithCut _ _ _ _ _ _ (fun x hx => b.eventuallyEq_one_of_mem_ball (hb hx))]
    exact mass_cut_push_finite hf b b.contDiff b.hasCompactSupport (fun x => ⟨b.nonneg,b.le_one⟩) (mass_finite (normal_bdry hn))

theorem normal_localized_push {d m k} (f : E d → E m) (hf : ContDiff ℝ (⊤:ℕ∞) f)
    (χ : E d → ℝ) (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hc : HasCompactSupport χ)
    (hI : ∀ x, χ x ∈ Icc 0 1) (T : Functional d k) (hn : normal T) :
    normal (pushWithCut f hf χ hχ hc T) := by
  let W := weightedCurrent χ hχ T
  have hW := weightedCurrent_normal χ hχ hc hI T hn
  obtain ⟨r,hr⟩ := ((support_compact hW).union hc).isBounded.subset_ball (0:E d)
  let b : ContDiffBump (0:E d) := ⟨|r|+1,|r|+2,by positivity,by linarith⟩
  have hb : support W ∪ tsupport χ ⊆ ball 0 b.rIn :=
    hr.trans (ball_subset_ball (by change r ≤ |r|+1; linarith [le_abs_self r]))
  have he : pushWithCut f hf χ hχ hc T = pushWithCut f hf b b.contDiff b.hasCompactSupport W := by
    ext ω
    apply congrArg T
    apply Subtype.ext
    funext x
    change χ x • _ = χ x • (b x • _)
    by_cases hz : χ x = 0
    · simp [hz]
    · rw [(b.eventuallyEq_one_of_mem_ball (hb (Or.inr (subset_tsupport χ hz)))).eq_of_nhds]
      simp
  rw [he]
  exact normal_push_with_cut f hf b W hW (fun _ hx => hb (Or.inl hx))

theorem bdry_localized_push_eval {n d k} (f : E n → E d) (hf : ContDiff ℝ (⊤:ℕ∞) f)
    (χ : E n → ℝ) (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hc : HasCompactSupport χ)
    (T : Functional n (k+1)) (hn : normal T) (ω : Test d k)
    (hl : ∀ x ∈ support T, f x ∈ tsupport ω.val → χ =ᶠ[𝓝 x] 0 ∨ χ =ᶠ[𝓝 x] 1) :
    bdry (pushWithCut f hf χ hχ hc T) ω = pushWithCut f hf χ hχ hc (bdry T) ω := by
  apply eval_eq_of_eq_on_support hn
  intro x hx
  change χ x • (extDeriv ω.val (f x)).compContinuousLinearMap _ = extDeriv (pullTest f hf χ hχ hc ω).val x
  by_cases hs : f x ∈ tsupport ω.val
  · rcases hl x hx hs with h0 | h1
    · have H : (pullTest f hf χ hχ hc ω).val =ᶠ[𝓝 x] 0 := by
        filter_upwards [h0] with z hz
        change χ z • _ = 0; rw [show χ z = 0 from hz,zero_smul]
      rw [show χ x = 0 from h0.eq_of_nhds,zero_smul,H.extDeriv_eq]
      simp only [extDeriv,fderiv_zero,Pi.zero_apply,ContinuousAlternatingMap.alternatizeUncurryFin,map_zero]
    · have H : (pullTest f hf χ hχ hc ω).val =ᶠ[𝓝 x]
          fun z => (ω.val (f z)).compContinuousLinearMap (fderiv ℝ f z) := by
        filter_upwards [h1] with z hz
        change χ z • _ = _; rw [show χ z = 1 from hz,one_smul]
      rw [show χ x = 1 from h1.eq_of_nhds,one_smul,H.extDeriv_eq]
      exact (extDeriv_pullback (r := (⊤:ℕ∞)) (ω := ω.val) (f := f) (x := x)
        (ω.property.1.differentiable (by simp)).differentiableAt hf.contDiffAt (by simp)).symm
  · have hω := notMem_tsupport_iff_eventuallyEq.mp hs
    have H : (pullTest f hf χ hχ hc ω).val =ᶠ[𝓝 x] 0 := by
      filter_upwards [hf.continuous.continuousAt (x := x) hω] with z hz
      change χ z • (ω.val (f z)).compContinuousLinearMap _ = 0
      rw [show ω.val (f z) = 0 from hz]; ext v; exact mul_zero _
    rw [H.extDeriv_eq,hω.extDeriv_eq]
    simp only [extDeriv,fderiv_zero,Pi.zero_apply,ContinuousAlternatingMap.alternatizeUncurryFin,map_zero]
    ext v
    exact mul_zero _

end FIFN.Euclidean
