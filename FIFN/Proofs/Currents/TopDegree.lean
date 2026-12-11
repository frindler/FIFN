module

public import FIFN.Proofs.Currents.Locality
public import FIFN.Proofs.Slicing.LowerTimeCut
public import FIFN.Proofs.Filling.NormComparison

/-! # Top-dimensional compactly supported cycles and uniqueness of fillings -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open Set MeasureTheory Filter
namespace FIFN.Euclidean

theorem covector_eq_zero_of_dimension_lt {d k : ℕ} (h : d < k) (w : Covector d k) : w = 0 := by
  ext v
  apply w.toAlternatingMap.map_linearDependent v
  intro hv
  exact h.not_ge (by simpa using hv.fintype_card_le_finrank)

theorem current_eq_zero_of_dimension_lt {d k : ℕ} (h : d < k) (T : Functional d k) : T = 0 := by
  ext ω
  have e : ω = 0 := Subtype.ext (funext fun x => covector_eq_zero_of_dimension_lt h (ω.val x))
  rw [e,map_zero]; rfl

/-- Spatial translation by a vector times the time coordinate. -/
def shearProj {d : ℕ} (v : E d) : E (d+1) →L[ℝ] E d :=
  spaceProj d + (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d+1)) 0).smulRight v

theorem shearProj_time {d} (v : E d) (t : ℝ) (x : E d) :
    shearProj v (spaceTime t x) = x + t • v := rfl

def shearForm {d k} (v : E d) (ω : Test d k) (z : E (d+1)) : Covector (d+1) k :=
  (ω.val (shearProj v z)).compContinuousLinearMap (shearProj v)

def shearTest {d k} (v : E d) (ω : Test d k) : Test (d+1) k :=
  let τ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d+1)) 0
  let A : Covector d k →L[ℝ] Covector (d+1) k := ContinuousAlternatingMap.compContinuousLinearMapCLM (shearProj v)
  ⟨fun z => lowerTimeCut 4 2 (τ z) • shearForm v ω z,by
    refine ⟨((lowerTimeCut_smooth 4 2).comp τ.contDiff).smul (A.contDiff.comp (ω.property.1.comp (shearProj v).contDiff)),?_⟩
    let inv (p : ℝ × E d) := spaceTime p.1 (p.2 - p.1 • v)
    have hi : Continuous inv := spaceTime_smooth.continuous.comp (continuous_fst.prodMk (continuous_snd.sub (continuous_fst.smul continuous_const)))
    apply HasCompactSupport.of_support_subset_isCompact (((lowerTimeCut_compact 4 2).prod ω.property.2).image hi)
    intro z hz
    refine ⟨(z 0,shearProj v z),⟨subset_tsupport _ ?_,subset_tsupport _ ?_⟩,?_⟩
    · intro he; apply hz; change lowerTimeCut 4 2 (z 0) • _ = 0; rw [he,zero_smul]
    · intro he; apply hz; change _ • A (ω.val (shearProj v z)) = 0; rw [he,map_zero,smul_zero]
    · change spaceTime (z 0) ((spaceProj d z + (z 0) • v) - (z 0) • v) = z
      rw [add_sub_cancel_right,spaceTime_recover]⟩

private theorem shearCut_eq {t : ℝ} (h : t ∈ Ioo (-1) 2) : lowerTimeCut 4 2 t = 1 := by
  simp only [lowerTimeCut, Real.smoothTransition.one_of_one_le
    (show 1 ≤ (((2:ℕ):ℝ)+1) * (4-t) by have := h.2; norm_num at *; linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ t + (((2:ℕ):ℝ)+1) by have := h.1; norm_num at *; linarith),mul_one]

theorem shearTest_exterior_top {d} (v : E d) (ω : Test d d) {t : ℝ} (ht : t ∈ Icc 0 1) (x : E d) :
    (exterior (shearTest v ω)).val (spaceTime t x) = 0 := by
  have he : (shearTest v ω).val =ᶠ[𝓝 (spaceTime t x)] shearForm v ω := by
    let τ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d+1)) 0
    have ht' : τ (spaceTime t x) ∈ Ioo (-1) 2 := ⟨by change -1 < t; linarith [ht.1],by change t<2; linarith [ht.2]⟩
    filter_upwards [τ.continuous.continuousAt (isOpen_Ioo.mem_nhds ht')] with z hz
    change lowerTimeCut 4 2 (τ z) • shearForm v ω z = _
    rw [shearCut_eq hz,one_smul]
  change extDeriv (shearTest v ω).val _ = _
  rw [he.extDeriv_eq]
  have H := extDeriv_pullback (r := (⊤ : ℕ∞)) (ω := ω.val) (f := shearProj v) (x := spaceTime t x)
    (ω.property.1.differentiable (by simp)).differentiableAt (shearProj v).contDiff.contDiffAt (by simp)
  simp only [(shearProj v).fderiv] at H
  rw [show extDeriv (shearForm v ω) (spaceTime t x) = _ from H,
    covector_eq_zero_of_dimension_lt (Nat.lt_succ_self _) (extDeriv ω.val _)]
  rfl

theorem shear_spatial_value {d k} (v : E d) (ω : Test d k) {t : ℝ} (ht : t ∈ Icc 0 1) (x : E d) :
    (timeTest (spatialForm d k) t (shearTest v ω)).val x = ω.val (x+t • v) := by
  ext vs
  change lowerTimeCut 4 2 t * (ω.val (x+t • v)) (fun i => shearProj v (spaceTime 0 (vs i))) = _
  rw [shearCut_eq ⟨by linarith [ht.1],by linarith [ht.2]⟩,one_mul]
  simp only [shearProj_time,zero_smul,add_zero]

theorem topCycle_zero {k} (T : Functional (k+1) (k+1)) (h : normal T) (hc : bdry T = 0) : T = 0 := by
  ext ω
  let diff (p : E (k+1) × E (k+1)) := p.1-p.2
  have hK := (ω.property.2.prod (support_compact h)).image (show Continuous diff from continuous_fst.sub continuous_snd)
  obtain ⟨v,hv⟩ := (ne_univ_iff_exists_notMem _).mp hK.ne_univ
  let Ω := shearTest v ω
  have h0 : timeTest (spatialForm (k+1) (k+1)) 0 Ω = ω := by
    apply Subtype.ext; funext x
    simpa using shear_spatial_value v ω (t := 0) ⟨le_rfl,zero_le_one⟩ x
  have h1 : T (timeTest (spatialForm (k+1) (k+1)) 1 Ω) = 0 := by
    apply eval_zero_off_support
    have hs : tsupport (timeTest (spatialForm (k+1) (k+1)) 1 Ω).val ⊆
        (fun x => x+v) ⁻¹' tsupport ω.val := by
      apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_id.add continuous_const))
      intro x hx
      apply subset_tsupport
      simpa [Function.mem_support,shear_spatial_value v ω (t := 1) ⟨zero_le_one,le_rfl⟩,Ω] using hx
    apply Set.disjoint_left.mpr
    intro x hx hT
    apply hv
    exact ⟨(x+v,x),⟨hs hx,hT⟩,by change x+v-x=v; abel⟩
  have hz : bdry (cylinder T (mass_finite h)) Ω = 0 := by
    change (∫ t in (0:ℝ)..1, T (timeTest _ t (exterior Ω))) = 0
    apply intervalIntegral.integral_zero_ae
    apply Eventually.of_forall
    intro t ht
    have he : timeTest (contractedForm (k+1) (k+1)) t (exterior Ω) = 0 := by
      apply Subtype.ext; funext x
      change contractedForm _ _ ((exterior Ω).val (spaceTime t x)) = 0
      rw [shearTest_exterior_top v ω (by simpa [uIoc_of_le zero_le_one] using (uIoc_subset_uIcc ht)),map_zero]
    rw [he,map_zero]
  have hC : cylinder (bdry T) (mass_finite (normal_bdry h)) Ω = 0 := by
    change (∫ t in (0:ℝ)..1, (bdry T) _) = 0
    simp [hc]
  rw [bdry_cylinder T h] at hz
  change T (timeTest _ 1 Ω) - T (timeTest _ 0 Ω) - cylinder (bdry T) _ Ω = 0 at hz
  rw [h0,h1,hC] at hz
  simpa using hz

theorem topFilling_unique {k} {S R : Functional (k+1) (k+1)} (hS : normal S) (hR : normal R)
    (h : bdry S = bdry R) : S = R := by
  apply sub_eq_zero.mp
  exact topCycle_zero (S-R) (by simpa [sub_eq_add_neg] using normal_add hS (normal_neg hR)) (by simp [h])

theorem fillingNorm_eq_codimension_one {k} (T : Functional (k+1) k) (h : integralBoundary T) :
    fillingNorm integral T = fillingNorm normal T := by
  refine le_antisymm ?_ (normal_filling_le_integral T)
  obtain ⟨S,hS,hb⟩ := h
  refine le_iInf fun R => le_iInf fun hR => le_iInf fun hbR => ?_
  rw [←topFilling_unique (normal_of_integral hS) hR (hb.trans hbR.symm)]
  exact filling_le_of_competitor S hS hb

theorem flatNorm_eq_mass_of_dimension_le {d k} (hk : d ≤ k) (T : Functional d k)
    (A : Functional d (k+1) → Prop) (hz : A 0) : flatNorm A T = mass T := by
  refine le_antisymm (by simpa using flat_le_of_competitor T 0 hz) ?_
  refine le_iInf fun S => le_iInf fun _ => ?_
  rw [current_eq_zero_of_dimension_lt (Nat.lt_succ_of_le hk) S,bdry_zero,sub_zero,mass_zero,add_zero]

end FIFN.Euclidean
