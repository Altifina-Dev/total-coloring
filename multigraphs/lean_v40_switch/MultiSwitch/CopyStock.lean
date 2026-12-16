import MultiSwitch.Stock
import MultiCopies.Vertical

/-! Copy the available names and the two shores together. Names
joining different copies may already be issued, as neither shore
pair in a copied group can cross between copies. -/

namespace MultiTotal.Switch

open Finset Layers

variable {V E F K I : Type} {G : Graph V E} {W S : Finset E} {L Z : I → Finset V}

theorem Stock.enlarge (h : Stock G W S L Z) {W' : Finset E} (inc : W ⊆ W')
    (safe : ∀ x y, (G.view S).Adj x y → ¬(G.view W').Adj x y) :
    Stock G W' S L Z := by
  refine ⟨?_,h.unique,?_⟩
  · refine disjoint_left.mpr fun e hw hs => ?_
    exact safe (G.a e) (G.b e) ⟨e,hs,Or.inl ⟨rfl,rfl⟩⟩ ⟨e,hw,Or.inl ⟨rfl,rfl⟩⟩
  · intro x y
    exact ⟨fun a => ⟨safe x y a,((h.all x y).mp a).2⟩,
      fun a => (h.all x y).mpr ⟨fun t => a.1 (G.view_mono inc t),a.2⟩⟩

private theorem pair_copy (L Z : I → Finset V) (k l : K) (x y : V) :
    pair (fun ki : K × I => (L ki.2).map (put ki.1))
      (fun ki : K × I => (Z ki.2).map (put ki.1)) (k,x) (l,y) ↔
      k = l ∧ pair L Z x y := by
  constructor
  · rintro ⟨⟨j,i⟩,side⟩
    simp only [mem_map_put] at side
    rcases side with ⟨⟨a,u⟩,b,v⟩ | ⟨⟨a,u⟩,b,v⟩
    · exact ⟨a.trans b.symm,i,Or.inl ⟨u,v⟩⟩
    · exact ⟨b.trans a.symm,i,Or.inr ⟨u,v⟩⟩
  · rintro ⟨eq,i,side⟩
    subst l
    exact ⟨(k,i),by simpa using side⟩

private theorem join_copy (G : Graph V E) (H : Graph (K × V) F)
    {k l j : K} {x y : V} {e : E} :
    (graph G H).Joins (.inl (j,e)) (k,x) (l,y) ↔ j = k ∧ k = l ∧ G.Joins e x y := by
  simp only [Graph.Joins,graph_a_inl,graph_b_inl,Prod.mk.injEq]
  grind

variable [Fintype K]

private theorem view_copy (G : Graph V E) (H : Graph (K × V) F)
    (S : Finset E) (k l : K) (x y : V) :
    ((graph G H).view (copies K F S)).Adj (k,x) (l,y) ↔ k = l ∧ (G.view S).Adj x y := by
  constructor
  · rintro ⟨e,he,h⟩
    rcases e with ⟨j,e⟩ | f
    · obtain ⟨_,eq,hit⟩ := (join_copy G H).mp h
      exact ⟨eq,e,(inl_mem_copies F S j e).mp he,hit⟩
    · exact (inr_notMem_copies K S f he).elim
  · rintro ⟨eq,e,he,h⟩
    exact ⟨.inl (k,e),(inl_mem_copies F S k e).mpr he,(join_copy G H).mpr ⟨rfl,eq,h⟩⟩

private theorem view_issued (G : Graph V E) (H : Graph (K × V) F)
    (cross : ∀ f, (H.a f).1 ≠ (H.b f).1) (W : Finset E) (B : Finset F)
    (k : K) (x y : V) :
    ((graph G H).view (active K W B)).Adj (k,x) (k,y) ↔ (G.view W).Adj x y := by
  constructor
  · rintro ⟨e,he,h⟩
    rcases e with ⟨j,e⟩ | f
    · exact ⟨e,(inl_mem_active W B j e).mp he,((join_copy G H).mp h).2.2⟩
    · change H.Joins f (k,x) (k,y) at h
      refine (cross f ?_).elim
      rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b]
  · rintro ⟨e,he,h⟩
    exact ⟨.inl (k,e),(inl_mem_active W B k e).mpr he,(join_copy G H).mpr ⟨rfl,rfl,h⟩⟩

theorem Stock.copy [Fintype F] (h : Stock G W S L Z) (H : Graph (K × V) F)
    (cross : ∀ f, (H.a f).1 ≠ (H.b f).1) :
    Stock (graph G H) (active K W univ) (copies K F S)
      (fun ki : K × I => (L ki.2).map (put ki.1))
      (fun ki : K × I => (Z ki.2).map (put ki.1)) := by
  refine ⟨?_,?_,?_⟩
  · apply disjoint_left.mpr
    rintro (⟨k,e⟩ | f) hw hs
    · exact disjoint_left.mp h.dis ((inl_mem_active W univ k e).mp hw)
        ((inl_mem_copies F S k e).mp hs)
    · exact inr_notMem_copies K S f hs
  · rintro ⟨k,x⟩
    rw [star_copies]
    have other (e : E) : (graph G H).other (k,x) (edge F k e) = (k,G.other x e) := by
      by_cases a : G.a e = x <;> simp [Graph.other,a]
    intro e he f hf eq
    obtain ⟨a,ha,rfl⟩ := mem_map.mp he
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hf
    rw [other,other] at eq
    exact congrArg (edge F k) (h.unique x ha hb (congrArg Prod.snd eq))
  · rintro ⟨k,x⟩ ⟨l,y⟩
    rw [view_copy,pair_copy,h.all]
    by_cases eq : k = l
    · subst l
      rw [view_issued G H cross]
      simp
    · simp [eq]

end MultiTotal.Switch
