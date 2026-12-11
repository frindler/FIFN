module

public import FIFN.Proofs.Filling.NormComparison
import Mathlib.Topology.MetricSpace.Antilipschitz

/-! # Corollary 1.3 from the comparison of flat norms -/

public section
open UniformSpace Topology
namespace FIFN
open Euclidean

/-- The estimates on differences of integral currents make the canonical inclusion
a uniform embedding after completion. Its domain is complete, so its image is closed. -/
theorem flatChainInclusion_isClosedEmbedding (hflat : Challenge.corollary1_2)
    (d k : ℕ) (hk : k ≤ d) : IsClosedEmbedding (flatChainInclusion d k) := by
  obtain ⟨C, _, hC⟩ := hflat d k hk
  let f := @integralToNormal d k
  have hLip : LipschitzWith 1 f := by
    intro T U
    rw [ENNReal.coe_one, one_mul]
    exact normal_flat_le_integral (T.val - U.val)
  have hAnti : AntilipschitzWith C f :=
    fun T U => hC (T.val - U.val) (integral_sub T.property U.property)
  have h := (Completion.isUniformInducing_coe (NormalCurrent d k)).comp
    (hAnti.isUniformInducing hLip.uniformContinuous)
  exact (Completion.isUniformInducing_extension h).isUniformEmbedding.isClosedEmbedding

theorem corollary1_3_of_corollary1_2 (hflat : Challenge.corollary1_2) : Challenge.corollary1_3 :=
  fun d k hk => (flatChainInclusion_isClosedEmbedding hflat d k hk).isClosed_range

end FIFN
