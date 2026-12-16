import MultiDivision.Merge
import MultiDivision.Expand
import MultiGroup.Names

/-!
Transfer coverage counts through the merge of the two palettes and
the expansion of replacement groups. On a matching, each covered
vertex contributes exactly one incidence of an edge name.
-/

namespace MultiTotal.Graph.Painting

open Finset
open scoped Classical

variable {V E D C B : Type} {G : Graph V E} {K : Graph V D}

theorem coverage_of_hit (M : G.Painting C) (A : K.Painting B) (e : C ↪ B)
    (same : ∀ x c, A.hit (e c) x ↔ M.hit c x) (S : Finset V) (c : C) :
    A.coverage S (e c) = M.coverage S c := by
  unfold coverage
  exact congrArg Finset.card (filter_congr fun x _ => same x c)

theorem coverage_matching {R : Finset E} (A : (G.spanning R).Painting C)
    (U : Finset E) (i : C) (one : G.Matching U)
    (same : ∀ x, A.hit i x ↔ (G.star U x).Nonempty) (S : Finset V) :
    A.coverage S i = MultiTotal.Group.incidences G U S := by
  rw [coverage,card_filter,MultiTotal.Group.incidences]
  refine sum_congr rfl fun x _ => ?_
  have bound := one x
  rw [same,← card_pos]
  split <;> omega

theorem coverage_le_card (A : G.Painting C) (S : Finset V) (i : C) :
    A.coverage S i ≤ S.card := card_filter_le S _

end MultiTotal.Graph.Painting

namespace MultiTotal.Attach

open Finset Graph
open scoped Classical

variable {V E I P : Type} {G : Graph V E} {C F : I → Type}
    {loc : V → Option (Σ i, C i)} {sep : Separate G loc} {H : ∀ i, Graph (C i) (F i)}

theorem expand_coverage (A : (assemble G loc sep H).Painting P) (S : Finset V)
    (off : ∀ x ∈ S, loc x = none) (i : P) :
    (expand A).coverage S i = A.coverage (S.map Function.Embedding.inl) i := by
  unfold Painting.coverage
  rw [filter_map,card_map]
  exact congrArg Finset.card (filter_congr fun x hx => expand_hit A (off x hx) i)

end MultiTotal.Attach
