# Total Coloring Conjecture Holds for Graphs with Large Constant Maximum Degree

**Guantao Chen, Frederic Folz, and Songling Shan**

Preprint · December 13, 2026 · v66

[Read the paper (PDF, 76 pages)](manuscript/total_coloring.pdf) · [LaTeX source](manuscript/total_coloring.tex) · [Lean proof](lean/TotalColoring/Theorem.lean)

A vertex of degree $\Delta$ and the $\Delta$ edges meeting it need
$\Delta+1$ different colors. The Total Coloring Conjecture asks whether
one more color always suffices for the whole graph. Adjacent vertices,
edges sharing a vertex, and each edge and its endpoints must receive
different colors.

**Theorem 1.2** in the preprint asserts that there is an absolute
constant $\Delta_0$ such that every finite simple graph of maximum
degree $\Delta \geq \Delta_0$ has a total coloring with at most
$\Delta+2$ colors. The graph can have arbitrarily many vertices for
each such degree. The proof gives no explicit threshold and leaves
the conjecture for all degrees open.

The [immutable v1.0.0 release](https://github.com/Altifina-Dev/total-coloring/releases/tag/v1.0.0)
contains the original v66 source and the PDF built from it.

## Checking Theorem 1.2 in Lean

[Theorem.lean](lean/TotalColoring/Theorem.lean) proves
`TotalColoring.theorem_1_2`. The equivalent statement
`TotalColoring.total_coloring` displays the vertex coloring, edge
coloring and incidence condition separately. Both use a single degree
threshold chosen before the graph and its order.

With Elan installed, run these commands from the repository root.
The project uses Lean 4.34.1. The [Lake manifest](lean/lake-manifest.json)
pins the dependencies, including Conformability, Overfull and Mathlib.

```sh
cd lean
lake build
lake env lean -DwarningAsError=true Audit.lean
```

[Audit.lean](lean/Audit.lean) checks every local theorem for transitive
axiom dependencies. Both forms of Theorem 1.2 use only `propext`,
`Classical.choice` and `Quot.sound`.

For a separate rebuild of the local proof files, run the following
command from `lean/` after `lake build`. It reuses the built dependencies,
checks the v66 source digest and writes the input hashes and audit
output to a new file. Choose a fresh receipt name on each run.

```sh
lake env python3 -B verify.py --scratch .lake/check --paper ../manuscript/total_coloring.tex --receipt .lake/result.json
```

## Building the PDF

Run the following command from the repository root with Tectonic installed.
The source includes all three figures and the bibliography.

```sh
tectonic --untrusted manuscript/total_coloring.tex
```
