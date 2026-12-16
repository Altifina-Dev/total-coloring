import MultiSwitch.Initial
import MultiEntry.Pair
import MultiIteration.Auxiliary

/-! The selected virtual edges of one copy are recorded by ordered pairs.
Their names in the simple graph are unordered pairs, so two colors
cannot use the same pair even with opposite orders. -/

namespace MultiTotal.Restriction

open Finset Layers Iteration
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] {t : ℕ}

private theorem project_slots (H : SimpleGraph (Unit × Bool × V)) (ok : V → V → Prop)
    (support : ∀ u v, H.Adj u v → u.2.1 = v.2.1 ∧ ok u.2.2 v.2.2)
    (M : Fin t → Finset ↥H.edgeSet) (disj : Pairwise fun c d => Disjoint (M c) (M d))
    (k : Bool) :
    ∃ F : Fin t → Finset (V × V),
      (∀ c x, (pairStar (F c) x).card = ((Graph.simpleNames H).star (M c) ((),k,x)).card) ∧
      (∀ c x y, (x,y) ∈ F c → ok x y) ∧
      (∀ c d x y, (x,y) ∈ F c → (x,y) ∈ F d ∨ (y,x) ∈ F d → c = d) := by
  let R := Graph.simpleNames H
  let proj (e : H.edgeSet) := ((R.a e).2.2,(R.b e).2.2)
  let F (c : Fin t) := univ.filter fun p : V × V =>
    ∃ e ∈ M c, R.a e = ((),k,p.1) ∧ R.b e = ((),k,p.2)
  have name {c : Fin t} {x y : V} (h : (x,y) ∈ F c) :
      ∃ e ∈ M c, e.val = s(((),k,x),((),k,y)) := by
    obtain ⟨_,e,he,ha,hb⟩ := mem_filter.mp h
    refine ⟨e,he,?_⟩
    rw [← Graph.simpleNames_pair H e]
    exact Sym2.eq_iff.mpr (Or.inl ⟨ha,hb⟩)
  have ends {c : Fin t} {x : V} {e : H.edgeSet} (he : e ∈ R.star (M c) ((),k,x)) :
      R.a e = ((),k,(proj e).1) ∧ R.b e = ((),k,(proj e).2) := by
    have same := (support (R.a e) (R.b e) (Graph.simpleNames_adj H e)).1
    have index : (R.a e).2.1 = k := by
      rcases (R.mem_star.mp he).2 with a | b
      · rw [a]
      · rw [same,b]
    exact ⟨Prod.ext (Subsingleton.elim _ _) (Prod.ext index rfl),
      Prod.ext (Subsingleton.elim _ _) (Prod.ext (same.symm.trans index) rfl)⟩
  refine ⟨F,?_,?_,?_⟩
  · intro c x
    symm
    apply card_bij (fun e _ => proj e)
    · intro e he
      obtain ⟨hit,inc⟩ := R.mem_star.mp he
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e,hit,ends he⟩,?_⟩
      exact inc.imp (congrArg (fun u : Unit × Bool × V => u.2.2))
        (congrArg (fun u : Unit × Bool × V => u.2.2))
    · intro e he f hf eq
      obtain ⟨ea,eb⟩ := ends he
      obtain ⟨fa,fb⟩ := ends hf
      apply Subtype.ext
      rw [← Graph.simpleNames_pair H e,← Graph.simpleNames_pair H f]
      change s(R.a e,R.b e) = s(R.a f,R.b f)
      rw [ea,eb,fa,fb,eq]
    · rintro ⟨a,b⟩ h
      obtain ⟨hit,inc⟩ := mem_filter.mp h
      obtain ⟨_,e,he,ea,eb⟩ := mem_filter.mp hit
      refine ⟨e,R.mem_star.mpr ⟨he,?_⟩,by simp [proj,ea,eb]⟩
      change a = x ∨ b = x at inc
      simpa [Graph.Inc,ea,eb] using inc
  · intro c x y h
    obtain ⟨_,e,_,ea,eb⟩ := mem_filter.mp h
    have good := (support (R.a e) (R.b e) (Graph.simpleNames_adj H e)).2
    rw [ea,eb] at good
    exact good
  · intro c d x y hc hd
    obtain ⟨e,he,ee⟩ := name hc
    have other : ∃ f ∈ M d, f.val = e.val := by
      rw [ee]
      rcases hd with h | h
      · exact name h
      · obtain ⟨f,hf,ef⟩ := name h
        exact ⟨f,hf,ef.trans (Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩))⟩
    obtain ⟨f,hf,eq⟩ := other
    have fe : f = e := Subtype.ext eq
    exact by_contra fun ne => disjoint_left.mp (disj ne) he (fe ▸ hf)

variable [Fintype E] (G : Graph V E) (L Z : I → Finset V)
    (sep : ∀ i j : Bool × I, Disjoint ((L i.2).map (put i.1)) ((Z j.2).map (put j.1)))

abbrev slotNet : SimpleGraph (Unit × Bool × V) :=
  Switch.initial (graph G (Entry.pair V)) univ
    (fun i : Bool × I => (L i.2).map (put i.1))
    (fun i : Bool × I => (Z i.2).map (put i.1)) sep

theorem slot_pairs (M : Fin t → Finset ↥(slotNet G L Z sep).edgeSet)
    (disj : Pairwise fun c d => Disjoint (M c) (M d)) (k : Bool) :
    ∃ F : Fin t → Finset (V × V),
      (∀ c x, (pairStar (F c) x).card =
        ((Graph.simpleNames (slotNet G L Z sep)).star (M c) ((),k,x)).card) ∧
      (∀ c x y, (x,y) ∈ F c → ¬(G.view univ).Adj x y ∧ Switch.pair L Z x y) ∧
      (∀ c d x y, (x,y) ∈ F c → (x,y) ∈ F d ∨ (y,x) ∈ F d → c = d) := by
  refine project_slots (slotNet G L Z sep) (fun x y => ¬(G.view univ).Adj x y ∧ Switch.pair L Z x y)
    ?_ M disj k
  rintro ⟨_,r,x⟩ ⟨_,s,y⟩ h
  change ¬((graph G (Entry.pair V)).view univ).Adj (r,x) (s,y) ∧
    Switch.pair (fun i : Bool × I => (L i.2).map (put i.1))
      (fun i : Bool × I => (Z i.2).map (put i.1)) (r,x) (s,y) at h
  obtain ⟨avoid,⟨l,i⟩,across⟩ := h
  simp only [mem_map_put] at across
  have info : r = s ∧ Switch.pair L Z x y := by
    rcases across with ⟨⟨a,b⟩,⟨c,d⟩⟩ | ⟨⟨a,b⟩,⟨c,d⟩⟩
    · exact ⟨a.trans c.symm,i,Or.inl ⟨b,d⟩⟩
    · exact ⟨c.trans a.symm,i,Or.inr ⟨b,d⟩⟩
  refine ⟨info.1,?_,info.2⟩
  rintro ⟨e,_,join⟩
  refine avoid ⟨.inl (r,e),mem_univ _,?_⟩
  have rs := info.1
  subst s
  simpa only [Graph.Joins,graph_a_inl,graph_b_inl,Prod.mk.injEq,true_and] using join

end
end MultiTotal.Restriction
