# Normal and Integral Filling Norms — preprint and Lean

The [Lean statements](FIFN/Statements/Manuscript.lean) follow [arXiv:2612.18885v1](https://arxiv.org/abs/2612.18885v1) ([PDF](PAPER.pdf)). They cover all 16 numbered results outside the applications (Corollaries 1.6–1.8).

## Scope of the Euclidean results

Lean includes compact support in the definition of a normal current. Integral currents and competitors in both flat and filling norms inherit this condition. Theorem 1.1 and Corollary 1.2 therefore apply to compactly supported currents. Corollary 1.3 concerns the completions of these current spaces in their respective flat norms. See the [current definitions](FIFN/Definitions/Currents.lean) and [flat chain definitions](FIFN/Definitions/FlatChains.lean).

## Differences in the proofs

| Result | Preprint and formal proof |
| --- | --- |
| Corollary 1.3 | Lean applies both flat-norm inequalities to differences of integral currents. The inclusion extends to a uniform embedding between the separated completions. Its image is complete and hence closed. [Proof](FIFN/Proofs/Filling/FlatChains.lean) |
| Lemmas 3.2 and 3.3 | The average on $[1/8,3/8]$ equals four times the interval integral. Lean proves the two-summand estimate by integrating the jumps of the rounding map and computing their cumulative lengths at the lower cutoff. The averaged bounds have constants 8 for the additive defect and 16 for the boundary defect. [Rounding](FIFN/Proofs/Cubical/Rounding.lean) and [boundary](FIFN/Proofs/Cubical/LocalRounding.lean) |
| Proposition 3.6 | For each of the two transverse faces, both proofs use closedness to bound the shared coefficient norm $q$ by half the sum of incident norms. Lean derives $V(a+b-q)+V(q)\le V(a)+V(b)$ by applying concavity at $a$ and $b$ on the interval $[q,a+b-q]$. [Scalar inequality](FIFN/Proofs/Cubical/BranchingEstimates.lean) and [face comparison](FIFN/Proofs/Cubical/FacePair.lean) |
| Proposition 4.1 | The preprint invokes Federer’s deformation theorem on a rescaled mesh. Lean constructs the deformation on each fixed mesh and proves the decomposition and all four mass estimates. The stronger theorem `FIFN.proposition4_1_with_support` also bounds the distance from the supports of the three pieces to the support of the original current by $2d\varepsilon$. [Construction](FIFN/Proofs/Deformation/FedererDeformation.lean) and [deduction](FIFN/Proofs/Deformation/CellularRepresentation.lean) |
| Theorem 1.1, §4.1 | Both proofs use the exact integral competitor $S_\varepsilon+Q_\varepsilon$. The preprint starts with an $\varepsilon$-optimal normal filling. Lean fixes any normal filling, sends the mesh error to zero, and then takes the infimum over those fillings. [Proof](FIFN/Proofs/Filling/Deformation.lean) |
| Corollary 1.2, §4.2 | Both proofs obtain $4C$, where $C$ is the filling comparison constant in space-time. The preprint chooses a filling and a slice. Lean integrates the competitor inequality and takes infima. [Proof](FIFN/Proofs/Filling/FlatNorm.lean) |
| Young’s mod-two lifting estimate | The preprint invokes the modulus-two case of R. Young’s Theorem 1.2 in [17]. Lean proves this estimate directly for finite positive-dimensional mod-two cubical cycles. [Proof](FIFN/Proofs/Young/GroupLift.lean) |
