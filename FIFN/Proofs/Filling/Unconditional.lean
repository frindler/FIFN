module

public import FIFN.Proofs.Filling.Main
public import FIFN.Proofs.Filling.FlatChains
public import FIFN.Proofs.Young.GroupLift
import Mathlib.Util.TermReduce

/-! # The deductions that use Young’s estimate

Supply the cubical proof to the manuscript reductions, keeping those
reductions available with their explicit argument.
-/

public section
namespace FIFN.Unconditional

-- Present the full manuscript statement to Comparator.
theorem theorem1_1 : delta% Challenge.theorem1_1 :=
  FIFN.theorem1_1_of_young Young.youngCellularTwo

theorem corollary1_2 : Challenge.corollary1_2 :=
  FIFN.corollary1_2_of_young Young.youngCellularTwo

theorem corollary1_3 : Challenge.corollary1_3 :=
  FIFN.corollary1_3_of_corollary1_2 corollary1_2

theorem theorem1_4 : Challenge.theorem1_4 :=
  FIFN.theorem1_4 Young.youngCellularTwo

theorem theorem1_5 : Challenge.theorem1_5 :=
  FIFN.theorem1_5 Young.youngCellularTwo

theorem proposition2_2 : Challenge.proposition2_2 :=
  FIFN.proposition2_2 Young.youngCellularTwo

end FIFN.Unconditional
