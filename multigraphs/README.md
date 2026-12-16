# Total coloring of multigraphs in Lean

[Paper.lean](lean_v40_reconciled/MultiReconcile/Paper.lean) proves
`MultiTotal.reconciled_results`, the conjunction of Theorems 1.3–1.6.
[Statements.lean](lean_v40/MultiTotal/Statements.lean) defines the four
propositions for finite loopless multigraphs with distinct edge names.

| Result | Lean proof |
| --- | --- |
| 1.3 | [theorem_1_3_reconciled](lean_v40_reconciled/MultiReconcile/Two.lean) |
| 1.4 | [theorem_1_4](lean_v40/MultiTotal/AllDegrees.lean) |
| 1.5 | [theorem_1_5](lean_v40/MultiTotal/Extend.lean) |
| 1.6 | [theorem_1_6_reconciled](lean_v40_reconciled/MultiReconcile/Paper.lean) |

## Build and verification

Keep the sibling packages together. They use Lean 4.34.1 and the
[existing simple-graph proof](../lean/). With Git and Elan installed,
run these commands from the repository root.

```sh
cd multigraphs/lean_v40_reconciled
lake build MultiReconcile
lake env lean -DwarningAsError=true Audit.lean
lake env lean --run Replay.lean
```

The build follows the imports of the final library. Its [audit](lean_v40_reconciled/Audit.lean)
checks the transitive axiom dependencies of the local theorems,
including the combined result. It allows only `propext`,
`Classical.choice` and `Quot.sound`. The [replay](lean_v40_reconciled/Replay.lean)
checks the final package's declarations in the kernel against the
imported libraries and checks the dependencies of the combined result.

Each earlier package has its own library root, audit and replay.
To include the additional results outside the final library's import
graph, run the following command in the same directory using Bash.

```bash
roots=(../lean_v40*/Multi*.lean)
names=("${roots[@]##*/}")
lake build "${names[@]%.lean}"
```

## Dependencies

The [Lake manifest](lean_v40_reconciled/lake-manifest.json) pins the
external dependencies, including a revision of
[Overfull](https://github.com/Altifina-Dev/overfull-lean/tree/318aa42fafb03caed4bfacd8c680791283c40fe3)
with the multigraph palette theorem.

[GSProof](lean_v40/GSProof/) adapts Juan Pablo Traverso Gianini's
[Goldberg–Seymour](https://github.com/jtraverso/goldberg-seymour/tree/76b97d2544ab1d30f00833e99270c19f964055df)
and [Shannon](https://github.com/jtraverso/shannon-edge-colouring/tree/d590cfeb50d88710b454905f896aab928fcb5156)
proofs under the [Apache 2.0 license](lean_v40/GSProof/LICENSE).
The port groups modules, narrows Mathlib imports and removes module
exposure markers for Lean 4.34.1.
