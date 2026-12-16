import MultiBalance.Balanced
import MultiBalance.Return
import MultiStep.Match

/-!
## Returning the balanced colors to their original edge names

The injection preserves the endpoints of every stripped name. Its
color classes therefore preserve coverage at every vertex, including
the original vertices in paired parts. Live neighborhood tests then
bound the number of missed destinations of actual jumps.
-/

namespace MultiTotal.Stage

open Finset Graph Protect Walk TotalColoring.Host
open scoped Classical
noncomputable section

private theorem color_images {X L D : Type} [Fintype L] {r : ℕ}
    (H : Graph X D) {K : Graph X L} (A : K.Painting (Fin r))
    (back : L ↪ D) (inc : ∀ x e, H.Inc x (back e) ↔ K.Inc x e) :
    ∃ T : Fin r → Finset D, (∀ j, H.Matching (T j)) ∧
      (Pairwise fun i j => Disjoint (T i) (T j)) ∧
      (∀ j e, e ∈ T j → ∃ t, back t = e) ∧
      ∀ j x, (H.star (T j) x).Nonempty ↔ A.hit j x := by
  let T (j : Fin r) := (univ.filter fun e => A.color e = j).map back
  have mem (j : Fin r) (e : D) : e ∈ T j ↔ ∃ t, A.color t = j ∧ back t = e := by
    simp only [T, mem_map, mem_filter, mem_univ, true_and]
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro j x
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨u, hu⟩ := H.mem_star.mp he
    obtain ⟨v, hv⟩ := H.mem_star.mp hf
    obtain ⟨s, hs, rfl⟩ := (mem j e).mp u
    obtain ⟨t, ht, rfl⟩ := (mem j f).mp v
    exact congrArg back (A.proper ((inc x s).mp hu) ((inc x t).mp hv) (hs.trans ht.symm))
  · intro i j ne
    apply disjoint_left.mpr
    intro e hi hj
    obtain ⟨s, hs, rfl⟩ := (mem i e).mp hi
    obtain ⟨t, ht, he⟩ := (mem j _).mp hj
    exact ne (hs.symm.trans ((congrArg A.color (back.injective he).symm).trans ht))
  · intro j e he
    obtain ⟨t, _, eq⟩ := (mem j e).mp he
    exact ⟨t, eq⟩
  · intro j x
    constructor
    · rintro ⟨e, he⟩
      obtain ⟨u, hu⟩ := H.mem_star.mp he
      obtain ⟨s, hs, rfl⟩ := (mem j e).mp u
      exact ⟨s, (inc x s).mp hu, hs⟩
    · rintro ⟨s, hs, hc⟩
      exact ⟨back s, H.mem_star.mpr ⟨(mem j _).mpr ⟨s, hc, rfl⟩, (inc x s).mpr hs⟩⟩

private theorem bundle_adj {X L : Type} [Fintype L] (H : Graph X L)
    {x y : X} {e : L} (he : e ∈ H.bundle x y) : (H.view univ).Adj x y := by
  obtain ⟨_, ne, ax, by'⟩ := mem_filter.mp he
  refine ⟨e, mem_univ _, ?_⟩
  unfold Graph.Inc at ax by'
  unfold Graph.Joins
  grind

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N r : ℕ} (Q : G.PadGraphs P N d)
    (C : Finset (G.padHost P Q).EdgeType) (J : SimpleGraph (G.PadVertex P N d))
    (U : Fin r → Finset (↥C ⊕ J.edgeSet))
    (A : (stripped G P Q C J U).Painting (Fin r))
    (R F : Finset (G.padHost P Q).EdgeType) (T : Fin r → Finset (G.padHost P Q).EdgeType)

local notation "H" => G.padHost P Q

structure Returned : Prop where
  matching : ∀ j, (H).Matching (T j)
  separate : Pairwise fun i j => Disjoint (T i) (T j)
  sub : ∀ j, T j ⊆ C
  avoid : ∀ j, Disjoint (T j) (R ∪ F)
  keep : ∀ j e, e ∈ T j →
    keepVertex G P ((H).a e) ∧ keepVertex G P ((H).b e)
  hit : ∀ j x, ((H).star (T j) x).Nonempty ↔ A.hit j x
  few : ∀ j x, (((regionNeighbors G P Q x).filter
    (fun y => ¬ ((H).star (T j) y).Nonempty)).card : ℝ) ≤ 2 * 10^8 * (d:ℝ)^((1:ℝ)/3)

variable {G P Q C J U A R F T}

theorem Recolored.back [DecidableRel J.Adj] {w : G.PadVertex P N d → G.PadVertex P N d → ℝ}
    {η : ℝ} (a : Recolored G P Q C J U A w η)
    (safe : ∀ x y, J.Adj x y → NewPair ((H).view univ)
      (side G P N d true) (side G P N d false) x y)
    (avoid : Disjoint C (R ∪ F)) :
    ∃ T : Fin r → Finset (H).EdgeType, Returned G P Q C J U A R F T := by
  obtain ⟨back, info⟩ := original_names G P Q C J U safe avoid
  have inc (x e) : (H).Inc x (back e) ↔ (stripped G P Q C J U).Inc x e := by
    rw [Graph.Inc, Graph.Inc, (info e).2.2.1, (info e).2.2.2.1]
  obtain ⟨T, thin, sep, names, hit⟩ := color_images (H) A back inc
  have sub (j) : T j ⊆ C := by
    intro e he
    obtain ⟨t, rfl⟩ := names j e he
    exact (info t).1
  refine ⟨T, thin, sep, sub, fun j => avoid.mono_left (sub j), ?_, hit, ?_⟩
  · intro j e he
    obtain ⟨t, rfl⟩ := names j e he
    exact (info t).2.2.2.2
  · intro j x
    have eq : (regionNeighbors G P Q x).filter (fun y => ¬ ((H).star (T j) y).Nonempty) =
        (regionNeighbors G P Q x).filter (fun y => ¬ A.hit j y) :=
      filter_congr fun y _ => not_congr (hit j y)
    rw [eq]
    exact a.spread.size j _ (watch_neighbors G P Q x)

theorem Returned.few_actual (a : Returned G P Q C J U A R F T)
    (D : Finset (H).EdgeType) (u : ℝ) (j : Fin r) (x : G.PadVertex P N d) :
    ∃ Z : Finset (G.PadVertex P N d), (Z.card : ℝ) ≤ 2 * 10^8 * (d:ℝ)^((1:ℝ)/3) ∧
      ∀ y, ¬ matchGood (H) (T j) (live G P N d) y → y ∉ Z → actual (H) D u x y = 0 := by
  refine ⟨_, a.few j x, ?_⟩
  intro y bad out
  have hy : y ∈ live G P N d := by_contra fun no => bad fun h => (no h).elim
  have empty : D ∩ (H).bundle x y = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    have adj := bundle_adj (H) (mem_inter.mp he).2
    exact out (mem_filter.mpr ⟨mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr adj,
      (mem_filter.mp hy).2⟩, fun h => bad fun _ => h⟩)
  rw [actual_apply, empty, card_empty, Nat.cast_zero, zero_div]

end
end MultiTotal.Stage
