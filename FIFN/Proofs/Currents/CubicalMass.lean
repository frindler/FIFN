module

public import FIFN.Proofs.Currents.Cutoff

/-! # Equality of Euclidean mass and cubical mass -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open MeasureTheory Set Filter
namespace FIFN.Euclidean

private def coeffSign (a : ℝ) : ℝ := if a<0 then -1 else 1

private theorem coeffSign_mul (a : ℝ) : a*coeffSign a = |a| := by
  by_cases ha : a<0 <;> simp [coeffSign,ha,abs_of_neg,abs_of_nonneg,le_of_not_gt]

private def localTest {d k} (u : Margin) {h : ℝ} (hh : 0<h) (Q : Cube d k) (a : ℝ) : Test d k :=
  ⟨fun x => cellCut u h Q x • (coeffSign a • coordinateForm Q),
    (cellCut_smooth _ _ _).smul contDiff_const,(cellCut_compact u hh Q).smul_right⟩

private def massTest {d k} (u : Margin) {h : ℝ} (hh : 0<h) (P : Chain d k ℝ) : Test d k :=
  ∑ Q ∈ P.support, localTest u hh Q (P Q)

private theorem massTest_apply {d k} (u : Margin) {h : ℝ} (hh : 0<h) (P : Chain d k ℝ) (x : E d) :
    (massTest u hh P).val x = ∑ Q ∈ P.support, cellCut u h Q x • (coeffSign (P Q) • coordinateForm Q) := by
  unfold massTest
  rw [AddSubmonoidClass.coe_finsetSum,Finset.sum_apply]
  rfl

private theorem massTest_norm {d k} (u : Margin) {h : ℝ} (hh : 0<h) (P : Chain d k ℝ) (x : E d) :
    ‖(massTest u hh P).val x‖ ≤ 1 := by
  rw [massTest_apply]
  by_cases hex : ∃ Q ∈ P.support, cellCut u h Q x ≠ 0
  · obtain ⟨Q,hQ,hx⟩ := hex
    rw [Finset.sum_eq_single_of_mem Q hQ (fun Z _ hZ => by
      rw [show cellCut u h Z x = 0 from not_ne_iff.mp (fun hn => hZ (cellCut_unique hn hx)),zero_smul])]
    rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (cellCut_interval _ _ _ _).1]
    have hsgn : ‖coeffSign (P Q)‖ = 1 := by unfold coeffSign; split <;> simp
    rw [hsgn,one_mul]
    simpa using mul_le_mul (cellCut_interval u h Q x).2 (norm_coordinateForm Q) (norm_nonneg _) zero_le_one
  · push Not at hex
    rw [Finset.sum_eq_zero (fun Q hQ => by rw [hex Q hQ,zero_smul])]
    simp

private theorem massTest_chart {d k} (u : Margin) {h : ℝ} (hh : 0<h) (P : Chain d k ℝ)
    (Q : Cube d k) (hQ : Q ∈ P.support) {t : Coordinates k} (ht : t ∈ coordBox k) :
    (massTest u hh P).val (chart h Q t) (cubeFrame Q) = coeffSign (P Q) * cellCut u h Q (chart h Q t) := by
  rw [massTest_apply,Finset.sum_eq_single_of_mem Q hQ (fun Z _ hZ => by
    rw [show cellCut u h Z (chart h Q t) = 0 from not_ne_iff.mp
      (fun hn => hZ (cellCut_on_chart hh Q Z ht hn).symm),zero_smul])]
  simp [coordinateForm_frame,mul_comm]

theorem innerBox_volume (u : Margin) (k : ℕ) :
    volume.real (innerBox u k) = (1-2*u.val)^k := by
  rw [innerBox,Measure.real,Real.volume_Icc_pi_toReal (show (fun _ : Fin k => u.val) ≤ (fun _ => 1-u.val) from
    fun _ => by linarith [u.property.2])]
  simp [show 1-u.val-u.val = 1-2*u.val by ring]

private theorem innerBox_integral_le {d k} (u : Margin) {h : ℝ} (hh : 0<h) (Q : Cube d k) :
    (1-2*u.val)^k ≤ ∫ t in coordBox k, cellCut u h Q (chart h Q t) := by
  have he : (∫ t in innerBox u k, cellCut u h Q (chart h Q t)) = (1-2*u.val)^k := by
    calc
      _ = ∫ _ in innerBox u k, (1 : ℝ) := setIntegral_congr_fun measurableSet_Icc (fun t ht => cellCut_one u hh Q ht)
      _ = _ := by simp [innerBox_volume]
  rw [←he]
  apply setIntegral_mono_set
  · apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact ((cellCut_smooth u h Q).continuous.comp
      (continuous_iff_continuousAt.mpr fun t => (chart_hasFDerivAt h Q t).continuousAt)).continuousOn
  · exact Eventually.of_forall fun _ => (cellCut_interval _ _ _ _).1
  · apply Eventually.of_forall
    intro t ht
    exact ⟨fun i => u.property.1.le.trans (ht.1 i),fun i => (ht.2 i).trans (by linarith [u.property.1] : 1-u.val ≤ 1)⟩

private theorem massTest_chain_lower {d k} (u : Margin) {h : ℝ} (hh : 0<h) (P : Chain d k ℝ) :
    (1-2*u.val)^k * FIFN.mass h P ≤ chainCurrent h P (massTest u hh P) := by
  rw [chainCurrent_represents]
  unfold FIFN.mass weightedMass Finsupp.sum
  rw [←mul_assoc,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro Q hQ
  change (1-2*u.val)^k * h^k * ‖P Q‖ ≤ P Q * cubeEval h Q _
  rw [cubeEval_coords]
  rw [setIntegral_congr_fun (s := coordBox k) (μ := volume) (g := fun t => coeffSign (P Q) * cellCut u h Q (chart h Q t))
    measurableSet_Icc (fun t ht => massTest_chart u hh P Q hQ ht),MeasureTheory.integral_const_mul]
  have he : P Q * (h^k*(coeffSign (P Q)*(∫ t in coordBox k, cellCut u h Q (chart h Q t)))) =
      (h^k*|P Q|)*(∫ t in coordBox k, cellCut u h Q (chart h Q t)) := by rw [←coeffSign_mul]; ring
  rw [he,Real.norm_eq_abs]
  linarith only [mul_le_mul_of_nonneg_left (innerBox_integral_le u hh Q) (mul_nonneg (pow_nonneg hh.le k) (abs_nonneg (P Q)))]

/-- The upper estimate follows from comass. For the reverse estimate the smooth
test form calibrates all cubes on the trimmed box, whose volume tends to one. -/
theorem chainCurrent_mass {d k} {h : ℝ} (hh : 0<h) (P : Chain d k ℝ) :
    mass (chainCurrent h P) = ENNReal.ofReal (FIFN.mass h P) := by
  apply le_antisymm (chainCurrent_mass_le hh.le P)
  have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal ((1-2*t)^k * FIFN.mass h P))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (FIFN.mass h P))) := by
    have hc : Continuous (fun t : ℝ => ENNReal.ofReal ((1-2*t)^k * FIFN.mass h P)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  apply le_of_tendsto hlim
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1/2 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hsmall] with t ht₀ ht₁
  let u : Margin := ⟨t,ht₀,ht₁⟩
  have he := (massTest_chain_lower u hh P).trans (le_abs_self _)
  exact (ENNReal.ofReal_le_ofReal he).trans (eval_le_mass _ _ (massTest_norm u hh P))

end FIFN.Euclidean
