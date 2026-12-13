import TotalColoring.ReserveDoubleSwap
import TotalColoring.ReserveRestrictBasic
import TotalColoring.RoundGeometric

/-! Both parities use two copies. In even degree the copies are
disjoint. In odd degree two matchings are removed and the sample
controls the matching between the copies. -/

namespace TotalColoring.Reserve

open Finset SimpleGraph Restore
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {L : ℝ}

structure Doubled (G : SimpleGraph V) (P : SimpleGraph (Bool × V))
    [DecidableRel G.Adj] [DecidableRel P.Adj] (T : Finset (Finset V)) (d t : ℕ) (L : ℝ) :
    Prop where
  even : Even t
  low : d ≤ t + 1
  high : t ≤ d
  reg : P.IsRegularOfDegree t
  sub : ∀ i, restrict i P ≤ G
  lost : ∀ i x, (G.neighborFinset x \ (restrict i P).neighborFinset x).card ≤ 2
  one : ∀ i x, ((P.neighborFinset (i, x)).filter fun z => i ≠ z.1).card ≤ 1
  test : ∀ i, ∀ S ∈ T,
    (∑ x ∈ S, (((P.neighborFinset (i, x)).filter fun z => i ≠ z.1).card : ℝ)) ≤
      2003 * L * Round.eighth d

theorem doubled (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset (Finset V))
    (reg : G.IsRegularOfDegree d) (ln : 0 ≤ L)
    (odd : Odd d → EvenHost.Admits G d L T) :
    ∃ (P : SimpleGraph (Bool × V)) (_ : DecidableRel P.Adj) (t : ℕ), Doubled G P T d t L := by
  rcases Nat.even_or_odd d with even | parity
  · have zero (i : Bool) (x : V) :
        (((clone Bool G).neighborFinset (i, x)).filter fun z => i ≠ z.1).card = 0 := by
      rw [clone_neighbors, card_eq_zero]
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨hit, diff⟩ := mem_filter.mp hz
      exact diff ((mem_layer _ _ _).mp hit).1
    refine ⟨clone Bool G, inferInstance, d, even, Nat.le_succ _, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨i, x⟩
      rw [clone_degree, reg x]
    · exact fun _ _ _ adj => adj.2
    · intro i x
      have eq : (restrict i (clone Bool G)).neighborFinset x = G.neighborFinset x := by
        ext y
        rw [mem_neighborFinset, restrict_adj, mem_neighborFinset]
        exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
      simp [eq]
    · exact fun i x => (zero i x).le.trans (Nat.zero_le _)
    · intro i S _
      simp only [zero, Nat.cast_zero, sum_const_zero]
      unfold Round.eighth
      positivity
  · obtain ⟨M, decM, X, W, f, rep, _, _, done⟩ := odd parity
    let P : SimpleGraph (Bool × V) := (rep.doubled M).comap Prod.swap
    let dec : DecidableRel P.Adj := fun x y => Classical.propDecidable (P.Adj x y)
    have counts (i : Bool) (x : V) := swap_counts (rep.doubled M) P (fun _ _ _ _ => Iff.rfl) i x
    have same (i : Bool) (x y : V) :
        (restrict i P).Adj x y ↔ (rep.residual M).Adj x y :=
      EvenHost.same_copy (rep.residual M) (EvenHost.targets f) x y i
    refine ⟨P, dec, d - 1, done.parity, by omega, Nat.sub_le _ _, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨i, x⟩
      exact (counts i x).1.trans (done.regular (x, i))
    · exact fun i x y adj => ((same i x y).mp adj).1
    · intro i x
      have eq : (restrict i P).neighborFinset x = (rep.residual M).neighborFinset x := by
        ext y
        rw [mem_neighborFinset, mem_neighborFinset, same]
      have inc : (rep.residual M).neighborFinset x ⊆ G.neighborFinset x := by
        intro y hy
        exact (G.mem_neighborFinset x y).mpr (((rep.residual M).mem_neighborFinset x y).mp hy).1
      rw [eq, card_sdiff_of_subset inc, card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree, reg x]
      have remaining := done.remaining x
      split at remaining <;> omega
    · exact fun i x => (counts i x).2.trans_le (done.one i x)
    · intro i S hs
      simp_rw [fun x => (counts i x).2]
      exact done.tested i S hs

end TotalColoring.Reserve
