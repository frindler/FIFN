module

public import FIFN.Proofs.Slicing.Cylinder

/-! # Simultaneous weak limits under uniform mass bounds

A single ultrafilter refining the sequence filter gives compatible limits for a
current, its boundary and all the terms in a homotopy identity.
-/
@[expose] public section
noncomputable section
open scoped ENNReal NNReal Topology
open Filter Set
namespace FIFN.Euclidean

def currentLimitFilter : Ultrafilter ℕ := Ultrafilter.of atTop

theorem currentLimitFilter_le : (currentLimitFilter : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

private theorem exists_eval_limit {d k} (T : ℕ → Functional d k) {C : ℝ≥0}
    (hC : ∀ n, mass (T n) ≤ C) (ω : Test d k) :
    ∃ l : ℝ, Tendsto (fun n => T n ω) currentLimitFilter (𝓝 l) := by
  obtain ⟨B,hB⟩ := ω.property.2.exists_bound_of_continuous ω.property.1.continuous
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hb (n : ℕ) : |T n ω| ≤ C*B := by
    have hf := (hC n).trans_lt ENNReal.coe_lt_top
    exact (abs_eval_le hf.ne ω hB₀ hB).trans (mul_le_mul_of_nonneg_right
      (by simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (hC n)) hB₀)
  have hmem : Icc (-((C:ℝ)*B)) ((C:ℝ)*B) ∈ currentLimitFilter.map (fun n => T n ω) :=
    by
      change {n : ℕ | T n ω ∈ Icc (-((C:ℝ)*B)) ((C:ℝ)*B)} ∈ (currentLimitFilter : Filter ℕ)
      exact Filter.Eventually.of_forall fun n => abs_le.mp (hb n)
  obtain ⟨l,_,hl⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hmem
  exact ⟨l,hl⟩

def weakCurrentLimit {d k} (T : ℕ → Functional d k) {C : ℝ≥0} (hC : ∀ n, mass (T n) ≤ C) :
    Functional d k where
  toFun ω := limUnder (currentLimitFilter : Filter ℕ) (fun n => T n ω)
  map_add' ω η := by
    have h := (tendsto_nhds_limUnder (exists_eval_limit T hC ω)).add
      (tendsto_nhds_limUnder (exists_eval_limit T hC η))
    exact (by simpa only [map_add] using h : Tendsto (fun n => T n (ω+η)) _ _).limUnder_eq
  map_smul' c ω := by
    have h := (tendsto_nhds_limUnder (exists_eval_limit T hC ω)).const_smul c
    exact (by simpa only [map_smul,RingHom.id_apply] using h : Tendsto (fun n => T n (c • ω)) _ _).limUnder_eq

theorem tendsto_weakCurrentLimit {d k} (T : ℕ → Functional d k) {C : ℝ≥0}
    (hC : ∀ n, mass (T n) ≤ C) (ω : Test d k) :
    Tendsto (fun n => T n ω) currentLimitFilter (𝓝 (weakCurrentLimit T hC ω)) :=
  tendsto_nhds_limUnder (exists_eval_limit T hC ω)

theorem mass_weakCurrentLimit {d k} (T : ℕ → Functional d k) {C : ℝ≥0}
    (hC : ∀ n, mass (T n) ≤ C) : mass (weakCurrentLimit T hC) ≤ C := by
  refine iSup_le fun ω => iSup_le fun hω => ?_
  apply le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_weakCurrentLimit T hC ω).abs)
  exact Eventually.of_forall fun n => (eval_le_mass _ ω hω).trans (hC n)

theorem bdry_weakCurrentLimit {d k} (T : ℕ → Functional d (k+1)) {C B : ℝ≥0}
    (hC : ∀ n, mass (T n) ≤ C) (hB : ∀ n, mass (bdry (T n)) ≤ B) :
    bdry (weakCurrentLimit T hC) = weakCurrentLimit (fun n => bdry (T n)) hB := rfl

end FIFN.Euclidean
