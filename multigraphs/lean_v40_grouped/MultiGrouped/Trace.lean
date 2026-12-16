import MultiGrouped.Run
import MultiComparison.Parts

/-! The projection and the embedding of surviving names form the
trace used in the original comparison estimates. An omitted edge
is wholly inside one core, irrespective of how its ends were packed. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}

open Division Division.Frame

variable [Fintype V] [Fintype U] [Fintype J] [DecidableEq F] {p : ℕ}
    {B : Packing C G μ d θ} {S : Support C G H A d}

omit [Fintype V] [Fintype J] in
theorem Grouping.pair {x y : V} {i : I} (C : Grouping P J) (a : x ∈ P.part i)
    (b : y ∈ P.part (P.opposite i)) (j : J) : x ∈ C.body j ↔ y ∈ C.body j := by
  rw [C.mem_body,C.mem_body]
  constructor
  · rintro (h | h)
    · exact Or.inr (P.unique a h ▸ b)
    · have eq := congrArg P.opposite (P.unique a h)
      rw [P.inv _] at eq
      exact Or.inl (eq ▸ b)
  · rintro (h | h)
    · have eq := congrArg P.opposite (P.unique b h)
      rw [P.inv _] at eq
      exact Or.inr (eq ▸ a)
    · exact Or.inl (P.inv.injective (P.unique b h) ▸ a)

omit [Fintype V] [Fintype J] in
theorem Grouping.omitted (C : Grouping P J) {e : E} (he : e ∉ G.keptEdges P) :
    ¬ P.exterior (G.a e) ∧ ¬ P.exterior (G.b e) ∧
      ∀ j, G.a e ∈ C.body j ↔ G.b e ∈ C.body j := by
  have hit : ∃ i, e ∈ G.retainedPart P i := by
    by_contra! h
    exact he (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨i,hi⟩ := hit
  simp only [retainedPart,mem_filter,mem_univ,true_and] at hi
  rcases hi with ⟨a,b⟩ | ⟨b,a⟩
  · exact ⟨fun h => h _ a,fun h => h _ b,C.pair a b⟩
  · exact ⟨fun h => h _ a,fun h => h _ b,fun j => (C.pair b a j).symm⟩

namespace Setup

variable (R : Setup B S p)

theorem original_body (i : J) :
    originalSet (fun x => B.project (.inl x)) ((R.frame.layer R.frame.A R.frame.D).B i)
      = C.body i := by
  rw [R.block]
  ext x
  exact mem_originalSet.trans (B.preimage i x)

def trace (c : Unit) : R.frame.Trace G c where
  vertex x := B.project (.inl x)
  used := G.keptEdges P
  name := S.name
  keep e := ⟨mem_univ _,Or.inl ⟨S.name_a B e,S.name_b B e⟩⟩
  internal e he i := by
    rw [R.block,B.preimage,B.preimage]
    exact (C.omitted he).2.2 i
  omitted e he := by
    rw [R.exterior,B.exterior_iff,B.exterior_iff]
    exact ⟨(C.omitted he).1,(C.omitted he).2.1⟩
  exterior x hx _ := by
    rw [R.exterior] at hx
    exact B.exterior_unique hx
  body i _ := congrArg card (R.original_body i)

theorem cover (reg : ∀ x, G.deg x = d) (c : Unit) (e : ↥A)
    (ha : (S.graph B).a e ∈ R.plan.X \ R.frame.pad) : ∃ q, (R.trace c).name q = e := by
  obtain ⟨x,hx⟩ := mem_sdiff.mp ha
  have ext : (S.graph B).a e ∈ (B.sites U).exterior :=
    by rw [← R.exterior]; exact mem_sdiff.mpr ⟨mem_union_left _ x,hx⟩
  obtain ⟨u,hu,eq⟩ := (B.mem_exterior _).mp ext
  have off : ¬ C.inside (Sum.inl u : V ⊕ U) := Packing.outer_off ⟨u,hu,rfl⟩
  have card : (H.star A (.inl u)).card = (G.star (G.keptEdges P) u).card := by
    rw [S.degree _ off,G.kept_exterior P hu,← reg u]
    rfl
  exact S.exhaust card e (Or.inl (B.isolated off _ eq.symm))

end Setup
end
end MultiTotal.Graph
