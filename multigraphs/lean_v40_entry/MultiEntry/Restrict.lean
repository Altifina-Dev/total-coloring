import MultiEntry.Pair
import MultiEntry.Point
import MultiCopies.Legal

/-!
Restrict to one of the two copies. At a given vertex this discards
only its possible joining name. The same comparison therefore holds
for every count defined by a predicate on the incident names.
-/

namespace MultiTotal.Entry

open Finset Layers
open scoped Classical

variable {V E : Type} (G : Graph V E) (U : Finset ((Bool × E) ⊕ V)) (k : Bool) (x : V)
    {f : Finset ((Bool × E) ⊕ V) → ℕ}

local notation "H" => (graph G (pair V))
local notation "T" => (copies Bool V (edgeSlice U k))

theorem mem_restrict (e : (Bool × E) ⊕ V) :
    e ∈ (H).star T (k,x) ↔ e ∈ (H).star U (k,x) ∧ e ≠ Sum.inr x := by
  rcases e with ⟨j,e⟩ | y
  · rw [Graph.mem_star,Graph.mem_star,inc_inl,inl_mem_copies,mem_edgeSlice]
    by_cases h : j = k <;> simp [h]
  · simp only [Graph.mem_star,inr_notMem_copies,inc_inr,pair_inc,ne_eq,Sum.inr.injEq]
    tauto

theorem restrict_count (h : AtVertex H (k,x) f) :
    f T ≤ f U ∧ f U ≤ f T + 1 := by
  obtain ⟨q,hq⟩ := h
  rw [hq,hq]
  constructor
  · refine card_le_card (filter_subset_filter q ?_)
    exact fun e he => ((mem_restrict G U k x e).mp he).1
  · have sub : ((H).star U (k,x)).filter q ⊆
        insert (Sum.inr x) (((H).star T (k,x)).filter q) := by
      intro e he
      by_cases eq : e = Sum.inr x
      · exact mem_insert.mpr (.inl eq)
      obtain ⟨mem,hit⟩ := mem_filter.mp he
      exact mem_insert.mpr (.inr (mem_filter.mpr
        ⟨(mem_restrict G U k x e).mpr ⟨mem,eq⟩,hit⟩))
    exact (card_le_card sub).trans (card_insert_le _ _)

theorem restrict_count_exact (h : AtVertex H (k,x) f) (miss : Sum.inr x ∉ U) :
    f T = f U := by
  have eq : (H).star T (k,x) = (H).star U (k,x) := by
    ext e
    rw [mem_restrict]
    exact ⟨And.left,fun he => ⟨he,fun same => miss (same ▸ ((H).mem_star.mp he).1)⟩⟩
  obtain ⟨q,hq⟩ := h
  rw [hq,hq,eq]

theorem restrict_degree :
    (G.star (edgeSlice U k) x).card ≤ ((H).star U (k,x)).card ∧
    ((H).star U (k,x)).card ≤ (G.star (edgeSlice U k) x).card + 1 := by
  simpa only [star_copies,card_map] using
    restrict_count G U k x (at_degree H (k,x))

theorem restrict_exact (miss : Sum.inr x ∉ U) :
    (G.star (edgeSlice U k) x).card = ((H).star U (k,x)).card := by
  simpa only [star_copies,card_map] using
    restrict_count_exact G U k x (at_degree H (k,x)) miss

end MultiTotal.Entry
