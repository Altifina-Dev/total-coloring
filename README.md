# Total Coloring Conjecture Holds for Graphs with Large Constant Maximum Degree

**Guantao Chen, Frederic Folz, and Songling Shan**

Preprint · December 13, 2026 · v66

[Read the paper (PDF, 76 pages)](manuscript/total_coloring.pdf) · [LaTeX source](manuscript/total_coloring.tex)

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

The PDF was built from the unmodified v66 source. Lean verification
of Theorem 1.2 is outstanding.

## Building the PDF

Run the following command from the repository root with Tectonic installed.
The source includes all three figures and the bibliography.

```sh
tectonic --untrusted manuscript/total_coloring.tex
```
