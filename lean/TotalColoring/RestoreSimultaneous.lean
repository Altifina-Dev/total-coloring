import TotalColoring.RestoreChoose
import TotalColoring.RestoreSimultaneousDemand
import TotalColoring.RestoreSimultaneousGraph
import Mathlib.Tactic.Choose

/-! Restore all paired units of demand in disjoint blocks at once.
The only remaining demand on each side is its excess over the other.
All new edges avoid the forbidden graph and stay inside their block. -/

namespace TotalColoring.Restore

open Finset
open scoped Classical

theorem simultaneous {V K : Type} [Fintype V] [DecidableEq V] [Fintype K]
    (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (L Z : K → Finset V) (q : V → ℕ) (E : K → Finset (V × V)) {d t : ℕ}
    (sub : G ≤ F) (deg : ∀ z, G.degree z + q z = t)
    (sepL : Pairwise fun i j => Disjoint (L i) (L j))
    (sepZ : Pairwise fun i j => Disjoint (Z i) (Z j))
    (sep : ∀ i j, Disjoint (L i) (Z j))
    (left : ∀ i x, ((E i).filter fun e => e.1 = x).card ≤ d)
    (right : ∀ i y, ((E i).filter fun e => e.2 = y).card ≤ d)
    (loc : ∀ i e, e ∈ E i → e.1 ∈ L i ∧ e.2 ∈ Z i ∧ G.Adj e.1 e.2)
    (low : ∀ z, F.degree z ≤ 2 * d)
    (big : ∀ i, (2 * (∑ z ∈ L i, q z) + 2 * (∑ z ∈ Z i, q z) + 4 * d) * d < (E i).card) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj) (r : V → ℕ),
      (∀ z, r z ≤ q z) ∧ (∀ z, H.degree z + r z = t) ∧
      (∀ i, (∑ z ∈ L i, r z) = (∑ z ∈ L i, q z) - (∑ z ∈ Z i, q z) ∧
        (∑ z ∈ Z i, r z) = (∑ z ∈ Z i, q z) - (∑ z ∈ L i, q z)) ∧
      (∀ a b, H.Adj a b → G.Adj a b ∨ (¬ F.Adj a b ∧
        ∃ i, (a ∈ L i ∧ b ∈ Z i) ∨ (b ∈ L i ∧ a ∈ Z i))) ∧
      ∀ z, (H.neighborFinset z \ G.neighborFinset z).card ≤ q z + 1 := by
  choose I inst x y u v ok iu iv cap remL remZ using fun i =>
    choose_block (L i) (Z i) q (E i) F (left i) (right i)
      (fun e h => ⟨(loc i e h).1, (loc i e h).2.1⟩) low (big i)
  let _ : ∀ i, Fintype (I i) := inst
  have xl (i j) : x i j ∈ L i := (ok i j).1
  have yz (i j) : y i j ∈ Z i := (ok i j).2.1
  have helper (i j) : u i j ∈ L i ∧ v i j ∈ Z i ∧ G.Adj (u i j) (v i j) :=
    loc i _ (ok i j).2.2.1
  have ul (i j) := (helper i j).1
  have vz (i j) := (helper i j).2.1
  let X := Blocks.join x
  let Y := Blocks.join y
  let U := Blocks.join u
  let W := Blocks.join v
  have distinct (i j : Σ l, I l) : U i ≠ W j := by
    intro eq
    exact disjoint_left.mp (sep i.1 j.1) (show U i ∈ L i.1 from ul i.1 i.2)
      (eq.symm ▸ (show W j ∈ Z j.1 from vz j.1 j.2))
  have facts (i : Σ l, I l) : 0 < q (X i) ∧ 0 < q (Y i) ∧ q (U i) = 0 ∧ q (W i) = 0 ∧
      ¬ F.Adj (X i) (W i) ∧ ¬ F.Adj (U i) (Y i) := (ok i.1 i.2).2.2.2
  have away (i j : Σ l, I l) : U i ≠ X j ∧ U i ≠ Y j ∧ W i ≠ X j ∧ W i ≠ Y j := by
    have ne {a b : V} (ha : q a = 0) (hb : 0 < q b) : a ≠ b :=
      fun eq => hb.ne' (eq ▸ ha)
    obtain ⟨_, _, hu, hw, _⟩ := facts i
    obtain ⟨hx, hy, _⟩ := facts j
    exact ⟨ne hu hx, ne hu hy, ne hw hx, ne hw hy⟩
  have place (i : Σ l, I l) : ∃ k, X i ∈ L k ∧ Y i ∈ Z k ∧ U i ∈ L k ∧ W i ∈ Z k :=
    ⟨i.1, xl i.1 i.2, yz i.1 i.2, ul i.1 i.2, vz i.1 i.2⟩
  obtain ⟨total, eqL, eqZ⟩ := Blocks.totals sepL sepZ sep xl yz q cap
  obtain ⟨H, adj, regular, safe, few⟩ :=
    Blocks.exchange sub deg distinct (Blocks.injective sepL ul iu) (Blocks.injective sepZ vz iv)
      away (fun i => (helper i.1 i.2).2.2) (fun i => (facts i).2.2.2.2) place total
  refine ⟨H, adj, fun z => q z - (demand X z + demand Y z), fun z => Nat.sub_le _ _,
    regular, ?_, safe, few⟩
  intro i
  constructor
  · refine (sum_congr rfl ?_).trans (remL i)
    exact fun z hz => congrArg (q z - ·) (eqL i z hz)
  · refine (sum_congr rfl ?_).trans (remZ i)
    exact fun z hz => congrArg (q z - ·) (eqZ i z hz)

end TotalColoring.Restore
