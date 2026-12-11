module

public import FIFN.Definitions.CurrentAlgebra
public import Mathlib.Topology.UniformSpace.Completion

/-! # Normal and integral flat chains
The two completions use the distances given by their respective flat norms. -/

@[expose] public section
noncomputable section
namespace FIFN.Euclidean
open UniformSpace

abbrev NormalCurrent (d k : ℕ) := {T : Functional d k // normal T}
abbrev IntegralCurrent (d k : ℕ) := {T : Functional d k // integral T}

variable {d k : ℕ}

theorem flat_le_of_competitor {A : Functional d (k+1) → Prop}
    (T : Functional d k) (S : Functional d (k+1)) (hs : A S) :
    flatNorm A T ≤ mass (T - bdry S) + mass S :=
  iInf_le_of_le S (iInf_le _ hs)

@[instance_reducible] def flatPseudoEMetric (P : Functional d k → Prop) (A : Functional d (k+1) → Prop)
    (hz : A 0) (hn : ∀ {R}, A R → A (-R)) (ha : ∀ {R S}, A R → A S → A (R + S)) :
    PseudoEMetricSpace (Subtype P) :=
  PseudoEMetricSpace.ofEDist (fun T U => flatNorm A (T.val - U.val))
    (by
      intro T
      simpa using flat_le_of_competitor (0 : Functional d k) 0 hz)
    (by
      suffices h : ∀ T U : Subtype P, flatNorm A (T.val - U.val) ≤ flatNorm A (U.val - T.val) from
        fun T U => le_antisymm (h T U) (h U T)
      intro T U
      refine le_iInf fun R => le_iInf fun hR => ?_
      have h := flat_le_of_competitor (T.val - U.val) (-R) (hn hR)
      rwa [bdry_neg, show T.val - U.val - -bdry R = -(U.val - T.val - bdry R) by abel,
        mass_neg, mass_neg] at h)
    (by
      intro T U V
      apply ENNReal.le_iInf₂_add_iInf₂
      intro R hR S hS
      apply (flat_le_of_competitor _ (R + S) (ha hR hS)).trans
      rw [bdry_add, show T.val - V.val - (bdry R + bdry S) =
        (T.val - U.val - bdry R) + (U.val - V.val - bdry S) by abel]
      exact (add_le_add (mass_add ..) (mass_add ..)).trans_eq (add_add_add_comm ..))

instance normalFlatPseudoEMetric (d k : ℕ) : PseudoEMetricSpace (NormalCurrent d k) :=
  flatPseudoEMetric normal normal normal_zero normal_neg normal_add

instance integralFlatPseudoEMetric (d k : ℕ) : PseudoEMetricSpace (IntegralCurrent d k) :=
  flatPseudoEMetric integral integral integral_zero integral_neg integral_add

abbrev FlatChain (d k : ℕ) := Completion (NormalCurrent d k)
abbrev IntegralFlatChain (d k : ℕ) := Completion (IntegralCurrent d k)

def integralToNormal (T : IntegralCurrent d k) : NormalCurrent d k :=
  ⟨T.val, normal_of_integral T.property⟩

/-- The canonical map induced by the inclusion of integral currents into normal currents. -/
def flatChainInclusion (d k : ℕ) : IntegralFlatChain d k → FlatChain d k :=
  Completion.map integralToNormal

end FIFN.Euclidean
