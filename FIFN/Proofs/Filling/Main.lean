module

public import FIFN.Proofs.Filling.Paper
public import FIFN.Proofs.Deformation.CellularRepresentation

/-! # The filling comparison and flat norm corollary under Young’s lifting estimate -/

public section
namespace FIFN

theorem theorem1_1_of_young (hy : Challenge.youngCellularTwo) : Challenge.theorem1_1 :=
  theorem1_1_of_young_and_deformation hy proposition4_1

theorem corollary1_2_of_young (hy : Challenge.youngCellularTwo) : Challenge.corollary1_2 :=
  corollary1_2_of_theorem1_1 (theorem1_1_of_young hy)

end FIFN
