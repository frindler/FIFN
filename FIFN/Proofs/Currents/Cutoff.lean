module

public import FIFN.Proofs.Currents.Calibration

/-! # Disjoint smooth cutoffs on the interiors of cells -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal
open MeasureTheory Set
namespace FIFN.Euclidean

abbrev Margin := Set.Ioo (0 : ℝ) (1/2)

def window (u : Margin) (m : ℤ) (active : Prop) [Decidable active] :
    ContDiffBump ((m:ℝ) + if active then 1/2 else 0) where
  rIn := if active then 1/2 - u.val else u.val/4
  rOut := if active then 1/2 - u.val/2 else u.val/2
  rIn_pos := by split <;> linarith [u.property.1,u.property.2]
  rIn_lt_rOut := by split <;> linarith [u.property.1]

private theorem window_bounds (u : Margin) (m : ℤ) {A : Prop} [Decidable A] {y : ℝ}
    (h : window u m A y ≠ 0) :
    (m : ℝ)-u.val/2 < y ∧ y < m+1-u.val/2 ∧ (A ↔ (m : ℝ)+u.val/2 < y) := by
  have hb := (window u m A).support_eq ▸ (show y ∈ Function.support (window u m A) from h)
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hb
  by_cases ha : A <;> simp [window,ha] at hb ⊢ <;> refine ⟨?_,?_,?_⟩ <;>
    linarith [hb.1,hb.2,u.property.1,u.property.2]

def cellCut {d k} (u : Margin) (h : ℝ) (Q : Cube d k) (x : E d) : ℝ :=
  ∏ a, window u (Q.base a) (a ∈ activeAxes Q) (x a / h)

theorem cellCut_smooth {d k} (u : Margin) (h : ℝ) (Q : Cube d k) :
    ContDiff ℝ (⊤ : ℕ∞) (cellCut u h Q) := by
  unfold cellCut
  generalize (Finset.univ : Finset (Fin d)) = S
  induction S using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : E d => (1 : ℝ)))
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact ((window u (Q.base a) (a ∈ activeAxes Q)).contDiff.comp ((EuclideanSpace.proj a).contDiff.div_const h)).mul ih

theorem cellCut_interval {d k} (u : Margin) (h : ℝ) (Q : Cube d k) (x : E d) :
    cellCut u h Q x ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨Finset.prod_nonneg (fun _ _ => ContDiffBump.nonneg _),
    Finset.prod_le_one₀ (fun _ _ => ContDiffBump.nonneg _) (fun _ _ => ContDiffBump.le_one _)⟩

theorem cellCut_bounds {d k} {u : Margin} {h : ℝ} {Q : Cube d k} {x : E d} (hx : cellCut u h Q x ≠ 0) (a : Fin d) :
    (Q.base a : ℝ) - u.val/2 < x a/h ∧ x a/h < Q.base a+1-u.val/2 ∧
    (a ∈ activeAxes Q ↔ (Q.base a : ℝ)+u.val/2 < x a/h) :=
  window_bounds u _ (Finset.prod_ne_zero_iff.mp hx a (Finset.mem_univ a))

theorem cellCut_unique {d k} {u : Margin} {h : ℝ} {Q P : Cube d k} {x : E d}
    (hQ : cellCut u h Q x ≠ 0) (hP : cellCut u h P x ≠ 0) : Q = P := by
  have base (a : Fin d) : Q.base a = P.base a := by
    have hz {Z : Cube d k} (hZ : cellCut u h Z x ≠ 0) : ⌊x a/h+u.val/2⌋ = Z.base a := by
      obtain ⟨hl,hu,_⟩ := cellCut_bounds hZ a
      exact Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
    exact (hz hQ).symm.trans (hz hP)
  apply Cube.eq_of_base_axes (funext base)
  ext a
  rw [(cellCut_bounds hQ a).2.2,(cellCut_bounds hP a).2.2,base]

theorem cellCut_compact {d k} (u : Margin) {h : ℝ} (hh : 0<h) (Q : Cube d k) :
    HasCompactSupport (cellCut u h Q) := by
  let lo : Coordinates d := fun a => h*((Q.base a : ℝ)-u.val/2)
  let hi : Coordinates d := fun a => h*((Q.base a : ℝ)+1-u.val/2)
  apply HasCompactSupport.of_support_subset_isCompact
    ((PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr (isCompact_Icc (a := lo) (b := hi)))
  intro x hx
  constructor
  · intro a
    change h*((Q.base a : ℝ)-u.val/2) ≤ x a
    exact (by simpa [lo,mul_comm] using ((lt_div_iff₀ hh).mp (cellCut_bounds hx a).1).le)
  · intro a
    change x a ≤ h*((Q.base a : ℝ)+1-u.val/2)
    exact (by simpa [hi,mul_comm] using ((div_lt_iff₀ hh).mp (cellCut_bounds hx a).2.1).le)

def innerBox (u : Margin) (k : ℕ) : Set (Coordinates k) :=
  Icc (fun _ => u.val) (fun _ => 1-u.val)

theorem cellCut_one {d k} (u : Margin) {h : ℝ} (hh : 0<h) (Q : Cube d k)
    {t : Coordinates k} (ht : t ∈ innerBox u k) : cellCut u h Q (chart h Q t) = 1 := by
  apply Finset.prod_eq_one
  intro a _
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
  by_cases ha : a ∈ activeAxes Q
  · obtain ⟨i,rfl⟩ := axis_index Q ha
    rw [chart_on_axis,mul_div_cancel_left₀ _ hh.ne']
    simp [window,ha]
    constructor <;> linarith [ht.1 i,ht.2 i]
  · rw [chart_off_axis _ _ _ _ ha,mul_div_cancel_left₀ _ hh.ne']
    simp [window,ha]; linarith [u.property.1]

private theorem int_eq_of_close {m n : ℤ} (hl : (m:ℝ)-1 < n) (hu : (n:ℝ) < m+1) : m=n := by
  have h₁ : m-1 < n := by exact_mod_cast hl
  have h₂ : n < m+1 := by exact_mod_cast hu
  omega

theorem cellCut_on_chart {d k} {u : Margin} {h : ℝ} (hh : 0<h) (P Q : Cube d k) {t : Coordinates k}
    (ht : t ∈ coordBox k) (hx : cellCut u h Q (chart h P t) ≠ 0) : P = Q := by
  have hactive (a : Fin d) (ha : a ∈ activeAxes Q) :
      (Q.base a : ℝ) < chart h P t a / h ∧ chart h P t a / h < Q.base a + 1 := by
    have hb := cellCut_bounds hx a
    exact ⟨by linarith [hb.2.2.mp ha,u.property.1],by linarith [hb.2.1,u.property.1]⟩
  have hs : activeAxes Q ⊆ activeAxes P := by
    intro a ha
    by_contra hp
    have hb := hactive a ha
    rw [chart_off_axis _ _ _ _ hp,mul_div_cancel_left₀ _ hh.ne'] at hb
    have hl : Q.base a < P.base a := by exact_mod_cast hb.1
    have hu : P.base a < Q.base a+1 := by
      apply (Int.cast_lt (R := ℝ)).mp
      simpa only [Int.cast_add,Int.cast_one] using hb.2
    omega
  have he := Finset.eq_of_subset_of_card_le hs (by simp only [card_activeAxes,le_refl])
  apply Cube.eq_of_base_axes _ he.symm
  funext a
  by_cases ha : a ∈ activeAxes Q
  · obtain ⟨i,hi⟩ := axis_index P (hs ha)
    obtain ⟨hl,hu⟩ := hactive a ha
    rw [←hi,chart_on_axis,mul_div_cancel_left₀ _ hh.ne'] at hl hu
    rw [←hi]
    have ht₀ : 0 ≤ t i := ht.1 i
    have ht₁ : t i ≤ 1 := ht.2 i
    exact int_eq_of_close (by linarith) (by linarith)
  · have hp : a ∉ activeAxes P := he ▸ ha
    obtain ⟨hl,hu,_⟩ := cellCut_bounds hx a
    rw [chart_off_axis _ _ _ _ hp,mul_div_cancel_left₀ _ hh.ne'] at hl hu
    exact int_eq_of_close (by linarith [u.property.1]) (by linarith [u.property.2])

end FIFN.Euclidean
