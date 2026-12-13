import TotalColoring.StagesBounds
import TotalColoring.StagesIncidence
import TotalColoring.StagesImbalance
import TotalColoring.StagesLayout

/-! Estimates for the early color classes on the original
replacement host. The incidence bound holds for every row of
neighbors, including the row of all possible virtual neighbors. -/

namespace TotalColoring.Host.Parts

open Finset Round Restore Stages
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {L β γ s : ℝ} {d N p r n : ℕ} (R : P.Rows G L d)

def lab (x y : P.Vertex G L d) : Bool := decide ((P.virtuals G R).Adj x y)

abbrev samples := EvenHost.tests (P.host G R) (P.embed G L d)

structure Classes (Q : SimpleGraph (P.Vertex G L d)) [DecidableRel Q.Adj]
    (T : Finset (Finset (P.Vertex G L d))) (J : Fin r → SimpleGraph (P.Vertex G L d))
    (γ s : ℝ) : Prop where
  thin : ∀ c, Thin (J c)
  sep : Pairwise fun i j => Disjoint (J i) (J j)
  avoid : ∀ c, Disjoint Q (J c)
  allowed : ∀ c x y, (J c).Adj x y → (P.host G R).Adj x y ∨
    (¬ (P.host G R).Adj x y ∧ ∃ i : P.Paired, across (P.pairedLong G L d i)
      (P.pairedShort G L d i) (x,y))
  incidences : ∀ W : P.Vertex G L d → Finset (P.Vertex G L d), ∀ x,
    (((selected J).neighborFinset x ∩ W x).card : ℝ) + (Q.neighborFinset x ∩ W x).card ≤
      ((P.host G R).neighborFinset x ∩ W x).card + Restore.allowance d
  misses : ∀ x, (requests J x : ℝ) ≤ Restore.allowance d
  neighbors : ∀ y, (∑ x ∈ (P.host G R).neighborFinset y, (requests J x : ℝ)) ≤
    (3 + 6 / γ) * d / L
  small : ∀ S ∈ T, (∑ x ∈ S, (requests J x : ℝ)) ≤ 2*S.card + Restore.allowance d
  long : ∀ i, (∑ x ∈ P.longSet G L d i, (requests J x : ℝ)) ≤ 7008*d/γ
  short : ∀ i, (∑ x ∈ P.shortSet G L d i, (requests J x : ℝ)) ≤ 7008*d/γ
  difference : ∀ i, P.opposite i ≠ i →
    |(∑ x ∈ P.longSet G L d i, (requests J x : ℝ)) -
      (∑ x ∈ P.shortSet G L d i, (requests J x : ℝ))| ≤
        16*d/(γ*s) + (d : ℝ)^((9:ℝ)/10)

theorem sample_block (i : I) :
    P.longSet G L d i ∪ P.shortSet G L d i ∈ P.samples G R := by
  rw [P.both_sides]
  exact EvenHost.block (P.embed G L d) i

theorem classes {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    {T A : Finset (Finset (P.Vertex G L d))} {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {a w : P.Vertex G L d → ℕ}
    (realized : P.Realized G R β)
    (out : Original (P.host G R) Q (P.samples G R) A (P.pairedLong G L d)
      (P.pairedShort G L d) (P.pairedLong G L d) (P.rowsAt G L d) J a w d N n γ L)
    (sub : Q ≤ P.host G R) (inc : T ⊆ A) (size : ∀ S ∈ T, S.card ≤ d)
    (left : ∀ i, P.longSet G L d i ∈ A) (right : ∀ i, P.shortSet G L d i ∈ A)
    (lay : Layout (P.host G R) A (P.pairedLong G L d) (P.pairedShort G L d)
      (P.pairedLong G L d) (P.rowsAt G L d) d p N γ)
    (bound : Stages.Bounds d N r n γ L)
    (budget : n * (5 * Split.err d) ≤ Restore.allowance d)
    (diff : ∀ i, P.opposite i ≠ i →
      |(∑ x ∈ P.longSet G L d i, (requests J x : ℝ)) -
        (∑ x ∈ P.shortSet G L d i, (requests J x : ℝ))| ≤
          16*d/(γ*s) + (d : ℝ)^((9:ℝ)/10)) :
    P.Classes G R Q T J γ s := by
  refine ⟨out.thin, out.sep, out.avoid, out.allowed,
    fun W x => out.incidence_allowance sub W x budget,
    fun x => out.singleton bound x (lay.fam.singles x), ?_,
    fun S hs => out.small_sum bound S (inc hs) (size S hs), ?_, ?_, diff⟩
  · intro y
    exact out.test_sum bound _ (lay.orig y) (EvenHost.neighborhood (P.embed G L d) y)
      (by rw [SimpleGraph.card_neighborFinset_eq_degree, realized.regular y])
  · intro i
    exact out.side_sum bound _ (left i) _ (P.sample_block G R i) subset_union_left
      (lay.fam.size _ (left i))
  · intro i
    exact out.side_sum bound _ (right i) _ (P.sample_block G R i) subset_union_right
      (lay.fam.size _ (right i))

end
end TotalColoring.Host.Parts
