module

public import FIFN.Proofs.Currents.CellProjection
public import FIFN.Proofs.Currents.CubicalMass
public import FIFN.Proofs.Currents.CutoffLimit

/-! # Recovering the contribution of a single cell using smooth forms -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
open MeasureTheory Set
namespace FIFN.Euclidean

def cellTest {d k} (u : Margin) {h : ℝ} (hh : 0<h) (Q : Cube d k)
    (n : ℕ) (ψ : E k → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) : Test d k :=
  ⟨fun x => cellCut u h Q x •
    ((cellCut u h Q x^n * ψ (cellProjection h Q x)) • coordinateForm Q),
    (cellCut_smooth u h Q).smul ((((cellCut_smooth u h Q).pow n).mul
      (hψ.comp (cellProjection_smooth h Q))).smul contDiff_const),
    (cellCut_compact u hh Q).smul_right⟩

theorem cellTest_eval {d k} (u : Margin) {h : ℝ} (hh : 0<h) (Q : Cube d k)
    (n : ℕ) (ψ : E k → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : E d) (v : Fin k → E d) :
    (cellTest u hh Q n ψ hψ).val x v =
      coordinateForm Q v * ψ (cellProjection h Q x) * cellCut u h Q x^(n+1) := by
  change cellCut u h Q x * ((cellCut u h Q x^n * ψ (cellProjection h Q x)) * coordinateForm Q v) = _
  rw [pow_succ]; ring

theorem chainCurrent_cellTest {d k} (u : Margin) {h : ℝ} (hh : 0<h) (Q : Cube d k)
    (P : Chain d k ℝ) (n : ℕ) (ψ : E k → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    chainCurrent h P (cellTest u hh Q n ψ hψ) =
      P Q * (h^k * ∫ t in unitBox k, ψ t * cellCut u h Q (cubeChart h Q t)^(n+1)) := by
  rw [chainCurrent_represents h P (cellTest u hh Q n ψ hψ)]
  unfold Finsupp.sum
  rw [Finset.sum_eq_single Q]
  · simp only [cubeEval_eq,cellTest_eval,coordinateForm_frame,one_mul,cellProjection_chart hh]
  · intro Z _ hZ
    change P Z * cubeEval h Z (cellTest u hh Q n ψ hψ) = 0
    rw [cubeEval_eq]
    have hi : (∫ t in unitBox k, (cellTest u hh Q n ψ hψ).val (cubeChart h Z t) (cubeFrame Z)) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      have ht' : t.ofLp ∈ coordBox k := ⟨fun i => (ht i).1,fun i => (ht i).2⟩
      have hz : cellCut u h Q (cubeChart h Z t) = 0 :=
        not_ne_iff.mp (fun hn => hZ (cellCut_on_chart hh Z Q ht' hn))
      simp [cellTest_eval,hz]
    simp [hi]
  · intro hQ
    simp [Finsupp.notMem_support_iff.mp hQ]

def cellPlateau {d k} (u : Margin) (h : ℝ) (Q : Cube d k) : Set (E k) :=
  unitBox k ∩ {t | cellCut u h Q (cubeChart h Q t)=1}

theorem cellPlateau_measurable {d k} (u : Margin) (h : ℝ) (Q : Cube d k) :
    MeasurableSet (cellPlateau u h Q) := (unitBox_compact k).measurableSet.inter
  (measurableSet_eq_fun ((cellCut_smooth u h Q).continuous.comp (cubeChart_continuous h Q)).measurable measurable_const)

theorem cellPlateau_pos {d k} (u : Margin) {h : ℝ} (hh : 0<h) (Q : Cube d k) :
    volume (cellPlateau u h Q) ≠ 0 := by
  have hsub : (@WithLp.ofLp 2 (Fin k → ℝ)) ⁻¹' innerBox u k ⊆ cellPlateau u h Q := by
    intro t ht
    refine ⟨fun i => ⟨u.property.1.le.trans (ht.1 i),?_⟩,cellCut_one u hh Q ht⟩
    exact (ht.2 i).trans (sub_le_self _ u.property.1.le)
  apply ne_of_gt
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [(PiLp.volume_preserving_ofLp (Fin k)).measure_preimage (s := innerBox u k) measurableSet_Icc.nullMeasurableSet]
  apply pos_iff_ne_zero.mpr
  intro hz
  have H := innerBox_volume u k
  rw [Measure.real,hz,ENNReal.toReal_zero] at H
  exact (pow_pos (show 0 < 1-2*u.val by linarith [u.property.2]) k).ne H

end FIFN.Euclidean
