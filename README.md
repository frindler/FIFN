# Normal and Integral Filling Norms

[![Lean build and proof audit](https://github.com/frindler/FIFN/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/frindler/FIFN/actions/workflows/lean.yml)

Lean 4 formalization of the preprint by Luca Gennaioli, Luca Marinucci, Filip Rindler and Harry Turnbull.

[arXiv:2612.18885v1](https://arxiv.org/abs/2612.18885v1) · [PDF](PAPER.pdf) · [DOI](https://doi.org/10.48550/arXiv.2612.18885)

**Theorem 1.1** bounds the integral filling norm of an integral boundary
in Euclidean space by a dimensional constant times its normal filling norm.
**[Read the Lean challenge for Theorem 1.1](FIFN/Challenge.lean).**

The [16 formalized statements](FIFN/Statements/Manuscript.lean) follow the numbering of the preprint.
Only the applications (Corollaries 1.6–1.8) are omitted.
[DIFFERENCES.md](DIFFERENCES.md) explains the compact-support convention and compares the proofs.

The proofs of results 1.1–1.5 and Proposition 2.2 use the
[cubical proof of Young’s mod-two estimate](FIFN/Proofs/Young/GroupLift.lean).
Their [direct proofs](FIFN/Proofs/Filling/Unconditional.lean) are in
`FIFN.Unconditional`. Corollary 1.3 follows from Corollary 1.2 on passing to the two flat completions.

```lean
import FIFN

#check FIFN.Young.youngCellularTwo
#check FIFN.Unconditional.theorem1_1
#print axioms FIFN.Unconditional.theorem1_1
```

## Where to find a proof

| Argument | Where to read it |
| --- | --- |
| Theorem 1.1 and Corollary 1.2 | [Euclidean filling comparison](FIFN/Proofs/Filling/Deformation.lean), [constant-one slicing estimate](FIFN/Proofs/Slicing/SharpProjectedSlice.lean), [rectifiability of the projected slices](FIFN/Proofs/Slicing/RectifiableSlices.lean), [deductions from Young](FIFN/Proofs/Filling/Main.lean) |
| Corollary 1.3 | [Flat completions and their canonical map](FIFN/Definitions/FlatChains.lean), [closed embedding](FIFN/Proofs/Filling/FlatChains.lean) |
| Young’s lifting estimate and its use in the cubical comparison | [Statement](FIFN/Statements/Young.lean), [proof](FIFN/Proofs/Young/GroupLift.lean), [conversion to circle-valued chains](FIFN/Proofs/Cubical/Young.lean), [integral lifts and codimension one](FIFN/Proofs/Cubical/CellularLifts.lean), [Proposition 2.2 and Theorems 1.4 and 1.5](FIFN/Proofs/Filling/Paper.lean) |
| Lemma 2.1 | [Boundary mass on a scaled cubical grid](FIFN/Proofs/Cubical/Cubical.lean) |
| Lemmas 2.3 and 2.4 | [General weight criterion for non-branching and the total branching bound](FIFN/Proofs/Cubical/Branching.lean), [quantitative weight estimate](FIFN/Proofs/Cubical/BranchingEstimates.lean) |
| Proposition 3.1 | [Construction of the half-integral approximation and choice of a vanishing terminal chain](FIFN/Proofs/Cubical/Assembly.lean), [summed rounding and branching estimates](FIFN/Proofs/Cubical/History.lean) |
| Lemmas 3.2 and 3.3 | [Averaged rounding defect](FIFN/Proofs/Cubical/Rounding.lean), [facewise and summed boundary estimates](FIFN/Proofs/Cubical/LocalRounding.lean) |
| Lemmas 3.4 and 3.5 | [Mean image volume of a cube](FIFN/Proofs/Cubical/Coarsening.lean), [coordinate homotopy and mass estimate](FIFN/Proofs/Cubical/Prism.lean) |
| Proposition 3.6 | [Comparison at adjacent faces](FIFN/Proofs/Cubical/FacePair.lean), [one-step branching estimate](FIFN/Proofs/Cubical/BranchingCoarsening.lean) |
| Cubical chains as currents | [Stokes’ theorem](FIFN/Proofs/Currents/Stokes.lean), [integrality](FIFN/Proofs/Currents/CubicalCurrent.lean), [exact mass](FIFN/Proofs/Currents/CubicalMass.lean), [identification of integer coefficients](FIFN/Proofs/Currents/GridCoefficients.lean) |
| Proposition 4.1, deformation on a fixed grid | [Descent through the skeleta](FIFN/Proofs/Deformation/MeshSkeletonDescent.lean), [integral boundary correction](FIFN/Proofs/Deformation/BoundarySkeleton.lean), [mass and support estimates](FIFN/Proofs/Deformation/FedererDeformation.lean) |
| Proposition 4.1, identification of the resulting chain | [Tangency and vanishing on lower skeleta](FIFN/Proofs/Deformation/SkeletonDimension.lean), [projection onto each open face](FIFN/Proofs/Deformation/FaceLocalization.lean), [cellular representation and final theorem](FIFN/Proofs/Deformation/CellularRepresentation.lean) |

The proof of Proposition 4.1 gives all four mass estimates at each prescribed mesh $\varepsilon>0$.
The stronger theorem `FIFN.proposition4_1_with_support` also gives the $2d\varepsilon$ support bound. In Euclidean codimension one the filling masses agree with constant one.
[Codimension-one proof](FIFN/Proofs/Currents/TopDegree.lean)

For the projected slices in §4.2, `projectedSlice_mass_bound_sharp` proves
$\int_0^1 M(S(t))\,dt \le M(S)$. The unit cylinder over a coordinate $k$-cube attains equality
for every $k \le d$, so one is optimal (`one_le_projectedSlice_mass_constant`).

## Repository layout

| Location | What to read there |
| --- | --- |
| [Definitions](FIFN/Definitions/) | Cubical chains, currents, mass, filling norms and the mesh. |
| [Statements](FIFN/Statements/) | The numbered propositions, Young’s estimate and the auxiliary deformation statements. `import FIFN.Statements` loads these together. |
| [Proofs](FIFN/Proofs/) | The arguments, grouped by subject. `import FIFN` loads the mathematical library. |

## Build

From the repository root with [elan](https://lean-lang.org/install/) installed:

```sh
lake exe cache get
lake build
```

The first command downloads the pinned mathlib artifacts. The second checks the
proofs, checks that the statements can be imported on their own, and audits
axiom dependencies. The allowed axioms are `propext`, `Classical.choice` and
`Quot.sound`.

On pushes and pull requests, [GitHub Actions](.github/workflows/lean.yml) runs
the build and the Comparator check for Theorem 1.1 in separate jobs.
The badge above shows the combined result on `main`.

### Check Theorem 1.1 with Comparator

On Linux with `elan` and `bubblewrap` installed, run

```sh
lake comparator
```

On macOS with `elan` installed, run the following from the repository root.
The pinned Lean release uses a Linux-only sandbox. This command disables it,
so use it only with a checkout and dependencies you trust.

```sh
lake comparator --inadvisably-no-sandbox
```

On either platform, a successful check ends with `Your solution is okay!`.

[Challenge.lean](FIFN/Challenge.lean) states Theorem 1.1 in full and imports only the
current definitions. Its `sorry` marks the proof to be supplied. The
[Comparator configuration](comparator.json) checks the [unconditional proof](FIFN/Proofs/Filling/Unconditional.lean)
under the same theorem name and permits only the three axioms listed above.
Young’s estimate enters through its proof in the project.
The automated check uses the challenge and configuration from the same revision as the proof.
When checking a contributed proof, use the challenge, its imported definitions
and the Comparator configuration from the agreed revision.

## Citation and credits

The preprint cites this repository as reference [11]. [CITATION.cff](CITATION.cff)
gives the citation details for the formalization and the preprint.

The Lean translation was prepared with AI assistance and used
[A-free-measures](https://github.com/scottnarmstrong/A-free-measures) as a reference
for definitions. The preprint’s AI declaration refers to the
[original AI-generated draft of the proof of Theorem 1.4](FIFN_by_AI.pdf).

Public distribution requires agreement on software credits, licensing and
permission to distribute the preprint.
