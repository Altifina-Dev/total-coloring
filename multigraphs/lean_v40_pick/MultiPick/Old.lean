import MultiRecolor.Old
import MultiMoving.Realize
import MultiShortcut.Estimates

/-! A selected path avoids the earlier transfers. Its old matching
steps therefore retain their physical partners. Both kinds of shortcut
instead witness a free vertex outside the live set. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [Fintype C] [DecidableEq C] {G : Graph V E} {R : Finset E}
    {A B : I → Finset V} {U Y : C → Finset E} {S : Finset V}
    {d n m μ : ℕ} {u κ g z γ T τ : ℝ} {K : Trial V C m → Prop}
    {X : System C S m T τ} {H : System.Transfers V C}
    {x : Index (misses G U S) → Pick V n}
    (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (swaps : Shortcut.Swaps G R U S A B u x Y d κ g)
    (pack : X.Pack H K) (usedEq : H.used = used x)

include spec swaps pack usedEq

private theorem PathEstimates.pack_partner {p : Trial V C m} (hp : K p)
    {v : V} (hv : v ∈ visits p) :
    (∃ e ∈ G.star (Y p.1) v, G.a e ∈ visits p ∧ G.b e ∈ visits p) ∨
    (G.star (Y p.1) v = ∅ ∧ ∃ i, v ∈ A i ∪ B i) := by
  obtain ⟨w,hw,step⟩ := X.paired_visit (pack.allowed p hp).2 hv
  have pos : 0 < X.M p.1 v w :=
    step.elim id fun h => h.trans_eq ((X.kernels p.1).matching.flip w v)
  have off : v ∉ used x p.1 := by
    rw [← usedEq]
    exact pack.untouched hp hv
  rw [swaps.outside _ v off]
  rcases spec.names.match_name _ (spec.matchings p.1) _ _ pos with
    ⟨e,⟨he,hb⟩,_⟩ | ⟨empty,_,i,link⟩
  · simp only [Graph.bundle,mem_filter,mem_univ,true_and] at hb
    obtain ⟨ne,a,b⟩ := hb
    refine .inl ⟨e,G.mem_star.mpr ⟨he,a⟩,?_⟩
    have pair : (G.a e = v ∧ G.b e = w) ∨ (G.a e = w ∧ G.b e = v) := by
      unfold Graph.Inc at a b
      grind
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hv,hw⟩
    · exact ⟨hw,hv⟩
  exact .inr ⟨empty,i,link.start⟩

theorem PathEstimates.pack_closed (c : C) (a : E) (ha : a ∈ Y c) :
    G.a a ∈ packSites K c ↔ G.b a ∈ packSites K c := by
  have both (v : V) (inc : G.Inc v a) (hit : v ∈ packSites K c) :
      G.a a ∈ packSites K c ∧ G.b a ∈ packSites K c := by
    obtain ⟨p,hp,rfl,hv⟩ := mem_packSites.mp hit
    rcases spec.pack_partner swaps pack usedEq hp hv with ⟨e,he,ea,eb⟩ | ⟨empty,_⟩
    · have eq := card_le_one.mp (swaps.matchings p.1 v) _ (G.mem_star.mpr ⟨ha,inc⟩) _ he
      subst e
      exact ⟨mem_packSites.mpr ⟨p,hp,rfl,ea⟩,mem_packSites.mpr ⟨p,hp,rfl,eb⟩⟩
    exact (not_nonempty_iff_eq_empty.mpr empty ⟨a,G.mem_star.mpr ⟨ha,inc⟩⟩).elim
  exact ⟨fun h => (both _ (.inl rfl) h).2,fun h => (both _ (.inr rfl) h).1⟩

theorem PathEstimates.pack_occupied (zones : Walk.Zones A B S) (c : C) (v : V)
    (hv : v ∈ packSites K c) (live : v ∈ S) : (G.star (Y c) v).Nonempty := by
  obtain ⟨p,hp,rfl,hit⟩ := mem_packSites.mp hv
  rcases spec.pack_partner swaps pack usedEq hp hit with ⟨e,he,_⟩ | ⟨_,i,out⟩
  · exact ⟨e,he⟩
  exact (zones.out v live i out).elim

end
end MultiTotal.Shortcut
