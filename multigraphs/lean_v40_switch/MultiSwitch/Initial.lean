import MultiSwitch.Stock
import MultiCopies.Vertical
import MultiTotalNext.PadNames

/-! Initial unused names on a single copy. One unordered pair serves as
the name of each admissible pair of opposite shores outside the issued graph. -/

namespace MultiTotal.Switch

open Finset Graph Layers
open scoped Classical
noncomputable section

variable {V E F I : Type} (G : Graph V E) (W : Finset E) (L Z : I → Finset V)

def initial (sep : ∀ i j, Disjoint (L i) (Z j)) : SimpleGraph (Unit × V) where
  Adj x y := ¬ (G.view W).Adj x.2 y.2 ∧ pair L Z x.2 y.2
  symm.symm _ _ h := by
    obtain ⟨avoid,i,h⟩ := h
    exact ⟨fun hit => avoid hit.symm,i,Or.symm h⟩
  loopless.irrefl x h := by
    obtain ⟨i,hi⟩ := h.2
    rcases hi with ⟨a,b⟩ | ⟨a,b⟩ <;> exact disjoint_left.mp (sep i i) a b

variable (sep : ∀ i j, Disjoint (L i) (Z j))

theorem initial_adj (x y : Unit × V) :
    (initial G W L Z sep).Adj x y ↔ ¬ (G.view W).Adj x.2 y.2 ∧ pair L Z x.2 y.2 :=
  Iff.rfl

theorem view_unit (H : Graph (Unit × V) F) (x y : V) :
    ((graph G H).view (copies Unit F W)).Adj ((),x) ((),y) ↔ (G.view W).Adj x y := by
  constructor
  · rintro ⟨e,he,h⟩
    rcases e with ⟨⟨⟩,e⟩ | f
    · refine ⟨e,(inl_mem_copies F W () e).mp he,?_⟩
      simpa only [Joins,graph_a_inl,graph_b_inl,Prod.mk.injEq,true_and] using h
    · exact (inr_notMem_copies Unit W f he).elim
  · rintro ⟨e,he,h⟩
    refine ⟨.inl ((),e),(inl_mem_copies F W () e).mpr he,?_⟩
    simpa only [Joins,graph_a_inl,graph_b_inl,Prod.mk.injEq,true_and] using h

variable [Fintype V] (H : SimpleGraph (Unit × V))

theorem view_vertical (x y : Unit × V) :
    ((graph G (simpleNames H)).view (vertical E univ)).Adj x y ↔ H.Adj x y := by
  constructor
  · rintro ⟨e,he,h⟩
    rcases e with z | f
    · exact (inl_notMem_vertical _ z he).elim
    · change (simpleNames H).Joins f x y at h
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact simpleNames_adj H f
      · exact (simpleNames_adj H f).symm
  · intro hit
    let f : H.edgeSet := ⟨s(x,y),H.mem_edgeSet.mpr hit⟩
    refine ⟨.inr f,(inr_mem_vertical E Unit _ f).mpr (mem_univ f),?_⟩
    exact Sym2.eq_iff.mp (show s((simpleNames H).a f,(simpleNames H).b f) = s(x,y) from
      simpleNames_pair H f)

theorem vertical_simple [Fintype E] [DecidableEq E] (x y : Unit × V) :
    (((graph G (simpleNames H)).bundle x y) ∩ vertical E univ).card ≤ 1 := by
  rw [bundle_vertical,inter_univ,vertical,card_disjSum,card_empty,zero_add]
  exact ((simpleNames H).bundle_le x y).trans (simpleNames_mu H)

private theorem mem_simple_bundle {T B : Type} [Fintype B] (M : Graph T B)
    {x y : T} {e : B} (ne : x ≠ y) (a : M.Inc x e) (b : M.Inc y e) :
    e ∈ M.bundle x y :=
  mem_filter.mpr ⟨mem_univ _,ne,a,b⟩

private theorem vertical_unique (x : Unit × V) :
    Set.InjOn ((graph G (simpleNames H)).other x)
      ↑((graph G (simpleNames H)).star (vertical E univ) x) := by
  rw [star_vertical]
  rintro (z | e) he (w | f) hf eq
  · exact (inl_notMem_vertical _ z he).elim
  · exact (inl_notMem_vertical _ z he).elim
  · exact (inl_notMem_vertical _ w hf).elim
  · have a := ((simpleNames H).mem_star.mp ((inr_mem_vertical E Unit _ e).mp he)).2
    have b := ((simpleNames H).mem_star.mp ((inr_mem_vertical E Unit _ f).mp hf)).2
    change (simpleNames H).other x e = (simpleNames H).other x f at eq
    obtain ⟨ne,ae⟩ := (simpleNames H).other_spec a
    have af := ((simpleNames H).other_spec b).2
    rw [← eq] at af
    apply congrArg Sum.inr
    exact card_le_one.mp
      (((simpleNames H).bundle_le x ((simpleNames H).other x e)).trans (simpleNames_mu H))
      e (mem_simple_bundle _ ne a ae) f (mem_simple_bundle _ ne b af)

theorem initial_stock :
    let J := initial G W L Z sep
    Stock (graph G (simpleNames J)) (copies Unit (↥J.edgeSet) W) (vertical E univ)
      (fun i => (L i).map (put ())) (fun i => (Z i).map (put ())) := by
  refine ⟨copies_vertical_disjoint Unit W univ,vertical_unique G _,?_⟩
  rintro ⟨⟨⟩,x⟩ ⟨⟨⟩,y⟩
  rw [view_vertical,view_unit,initial_adj]
  simp only [pair,mem_map_put,true_and]

end
end MultiTotal.Switch
