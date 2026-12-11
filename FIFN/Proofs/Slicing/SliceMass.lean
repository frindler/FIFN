module

public import FIFN.Proofs.Slicing.StripMass
public import FIFN.Proofs.Slicing.SharpProjectedSlice

/-! # An integrated mass estimate for projected slices -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open MeasureTheory Filter Set
namespace FIFN.Euclidean

def stripIndex (n : ℕ) (t : ℝ) : ℕ := ⌊((n:ℝ)+1)*t⌋₊

theorem stripCut_eventually {t : ℝ} (ht : 0≤t) (s : ℝ) :
    ∀ᶠ n : ℕ in atTop, lowerTimeCut (stripCenter n (stripIndex n t)) n s = if s<t then 1 else 0 := by
  have he (n : ℕ) : ((n:ℝ)+1)*(stripCenter n (stripIndex n t)-s) = (stripIndex n t : ℝ)-((n:ℝ)+1)*s := by
    dsimp [stripCenter]; field_simp
  by_cases h : s<t
  · obtain ⟨M,hM⟩ := exists_nat_gt (max (2/(t-s)) (1-s))
    filter_upwards [eventually_ge_atTop M] with n hn
    have hMn : (M:ℝ)≤n := by exact_mod_cast hn
    have hN : 2 < ((n:ℝ)+1)*(t-s) := (div_lt_iff₀ (sub_pos.mpr h)).mp (by linarith [(le_max_left (2/(t-s)) (1-s)).trans_lt hM])
    have hf := Nat.lt_floor_add_one (((n:ℝ)+1)*t)
    change _ < (stripIndex n t : ℝ)+1 at hf
    have ha : 1 ≤ (stripIndex n t : ℝ)-((n:ℝ)+1)*s := by nlinarith
    have hb : 1 ≤ s+((n:ℝ)+1) := by linarith [(le_max_right (2/(t-s)) (1-s)).trans_lt hM]
    simp [lowerTimeCut,he,Real.smoothTransition.one_of_one_le ha,Real.smoothTransition.one_of_one_le hb,h]
  · apply Eventually.of_forall
    intro n
    have hf := Nat.floor_le (mul_nonneg (by positivity : 0≤(n:ℝ)+1) ht)
    change (stripIndex n t : ℝ) ≤ _ at hf
    have ha : (stripIndex n t : ℝ)-((n:ℝ)+1)*s ≤ 0 :=
      sub_nonpos.mpr (hf.trans (mul_le_mul_of_nonneg_left (le_of_not_gt h) (by positivity)))
    simp [lowerTimeCut,he,h,Real.smoothTransition.zero_of_nonpos ha]

theorem stripCurrent_limit {d k} {S : Functional (d+1) (k+1)} (hS : integral S) {t : ℝ} (ht : 0≤t) (ω : Test d k) :
    Tendsto (fun n => stripCurrent S n (stripIndex n t) ω) atTop (𝓝 (projectedSlice S hS t ω)) := by
  let c (n) := stripCenter n (stripIndex n t)
  have aux {j} {R : Functional (d+1) j} (hR : integerRectifiable R) (η : Test d j) :
      Tendsto (fun n => R (lowerTimeTest (c n) n η)) atTop (𝓝 (projectedBelow R hR t η)) := by
    have H := (exists_chartFamily hR).choose.lowerTimeTest_limit_of_cut η c (stripCut_eventually ht)
    rwa [(exists_chartFamily hR).choose_spec] at H
  apply ((aux (rectifiable_of_integral hS) (exterior ω)).sub (aux (rectifiable_of_integral (integral_bdry hS)) ω)).congr'
  filter_upwards [eventually_stripTest_eval (support_compact (normal_of_integral hS))] with n hn
  exact (eval_test_sub S _ _).symm.trans (hn (c n) ω).symm

def stripMassStep {d k} (S : Functional (d+1) (k+1)) (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range (n+1), (Ico (stripCenter n i) (stripCenter n (i+1))).indicator
    (fun _ => mass (stripCurrent S n i)) t

theorem stripMassStep_measurable {d k} (S : Functional (d+1) (k+1)) (n : ℕ) :
    Measurable (stripMassStep S n) :=
  Finset.measurable_fun_sum _ fun _ _ => measurable_const.indicator measurableSet_Ico

theorem stripMassStep_eq {d k} (S : Functional (d+1) (k+1)) (n : ℕ) {t : ℝ} (ht : t ∈ Ico 0 1) :
    stripMassStep S n t = mass (stripCurrent S n (stripIndex n t)) := by
  let N : ℝ := (n:ℝ)+1
  have hN : 0<N := by dsimp [N]; positivity
  have hfloor := Nat.floor_le (mul_nonneg hN.le ht.1)
  change (stripIndex n t : ℝ) ≤ N*t at hfloor
  have hfloor' := Nat.lt_floor_add_one (N*t)
  change N*t < (stripIndex n t : ℝ)+1 at hfloor'
  have hm (i : ℕ) : t ∈ Ico (stripCenter n i) (stripCenter n (i+1)) ↔ i=stripIndex n t := by
    change ((i:ℝ)/N ≤ t ∧ t < ((i+1:ℕ):ℝ)/N) ↔ _
    rw [div_le_iff₀ hN,lt_div_iff₀ hN,Nat.cast_add,Nat.cast_one,mul_comm t N]
    constructor
    · intro ⟨ha,hb⟩
      have h1 : i < stripIndex n t + 1 := by exact_mod_cast ha.trans_lt hfloor'
      have h2 : stripIndex n t < i + 1 := by exact_mod_cast hfloor.trans_lt hb
      omega
    · rintro rfl; exact ⟨hfloor,hfloor'⟩
  have hi : stripIndex n t ∈ Finset.range (n+1) := by
    apply Finset.mem_range.mpr
    have he : (stripIndex n t : ℝ) < (n:ℝ)+1 := hfloor.trans_lt (show N*t<N by simpa using mul_lt_mul_of_pos_left ht.2 hN)
    exact_mod_cast he
  rw [stripMassStep,Finset.sum_eq_single_of_mem _ hi (fun j _ hj => indicator_of_notMem (mt (hm j).mp hj) _),
    indicator_of_mem ((hm _).mpr rfl)]

theorem stripMassStep_integral {d k} {S : Functional (d+1) (k+1)} (hS : mass S ≠ ⊤) (n : ℕ)
    (B : ℝ) (hB : ∀ x, ‖transitionDensity x‖≤B) :
    (∫⁻ t, stripMassStep S n t) ≤ ENNReal.ofReal (B*‖timeWedge d k‖) * mass S := by
  let N : ℝ := (n:ℝ)+1
  have hN : 0<N := by dsimp [N]; positivity
  have hB0 := (norm_nonneg _).trans (hB 0)
  have hwidth (i : ℕ) : stripCenter n (i+1)-stripCenter n i = N⁻¹ := by
    simp [stripCenter,N,add_div]
  unfold stripMassStep
  rw [lintegral_finsetSum _ (fun _ _ => measurable_const.indicator measurableSet_Ico)]
  simp_rw [lintegral_indicator_const measurableSet_Ico,Real.volume_Ico,hwidth]
  rw [←Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_right (strip_mass_sum hS n _ B hB) zero_le).trans
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_toReal hS,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  change (mass S).toReal * (N*B*‖timeWedge d k‖) * N⁻¹ ≤ _
  field_simp
  ring_nf; exact le_rfl

theorem mass_projectedSlice_le_liminf {d k} {S : Functional (d+1) (k+1)} (hS : integral S)
    {t : ℝ} (ht : t∈Ico 0 1) :
    mass (projectedSlice S hS t) ≤ liminf (fun n => stripMassStep S n t) atTop := by
  apply iSup_le fun ω => iSup_le fun hw => ?_
  have hL := (ENNReal.continuous_ofReal.tendsto _).comp (stripCurrent_limit hS ht.1 ω).abs
  change ENNReal.ofReal |projectedSlice S hS t ω| ≤ _
  rw [←hL.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => (eval_le_mass _ ω hw).trans_eq (stripMassStep_eq S n ht).symm)

theorem projectedSlice_mass_bound {d k} {S : Functional (d+1) (k+1)} (hS : integral S)
    (B : ℝ) (hB : ∀ x, ‖transitionDensity x‖≤B) :
    (∫⁻ t in Ioc (0:ℝ) 1, mass (projectedSlice S hS t)) ≤ ENNReal.ofReal (B*‖timeWedge d k‖) * mass S := by
  rw [←Measure.restrict_congr_set (μ := (volume : Measure ℝ)) Ico_ae_eq_Ioc]
  apply le_trans (lintegral_mono_ae (g := fun t => liminf (fun n => stripMassStep S n t) atTop) ?_) ?_
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ico (a := (0:ℝ)) (b := 1))] with t ht
    exact mass_projectedSlice_le_liminf hS ht
  · apply (lintegral_liminf_le (stripMassStep_measurable S)).trans
    exact (liminf_le_limsup).trans (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n =>
      (setLIntegral_le_lintegral _ _).trans (stripMassStep_integral (mass_finite (normal_of_integral hS)) n B hB)))

theorem ae_projectedSlice_mass_finite {d k} {S : Functional (d+1) (k+1)} (hS : integral S) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), mass (projectedSlice S hS t) ≠ ⊤ :=
  ae_projectedSlice_mass_finite_sharp hS

end FIFN.Euclidean
