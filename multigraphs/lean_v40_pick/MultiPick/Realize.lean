import MultiPick.Cost
import MultiPick.Misses
import MultiPick.Result

/-! The selected paths now change the actual matchings. A named edge
is removed precisely when both its ends are visited in its color.
All predictions are converted into statements on stars. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open scoped Classical
noncomputable section

private theorem named_subset {V E C : Type} [DecidableEq E] (G : Graph V E)
    (Y : C → Finset E) (sites : C → Finset V) (added : C → Finset E) (c : C) :
    switched G Y sites added c ⊆ Y c ∪ added c :=
  union_subset_union (filter_subset _ _) (Subset.refl _)

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d N μ : ℕ} {u z γ η t l τ₁ τ : ℝ} {X : System C S m (τ₁/d) τ} {D : V → ℝ}
    {Z J : Type} [Fintype Z] [Fintype J]

open TotalColoring.Extraction

variable {H : SimpleGraph Z} [DecidableRel H.Adj] {O : Finset Z} {L : Finset (Finset Z)}
    {j : Z ↪ V} {part : J → Finset V} {θ δ ε ν ρ g κ : ℝ} {e : V → Option I}
    {W : Finset (Finset V)} {h : X.Screen} {n : ℕ}

omit [Fintype Z] [Fintype J] in
set_option maxHeartbeats 3200000 in
theorem Picked.recolor
    (picked : Shortcut.Picked G R U S A B e u ρ g κ ν W n h H O L j part θ δ ε)
    (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (p : Data G R A B S d γ u l μ)
    (live : ∀ v ∈ O, j v ∈ S)
    (nn : ∀ s v, 0 ≤ First.Contacts.light H d θ O L j s v) :
    Shortcut.Recolored G R U S A B e u ρ g κ ν W n h H O L j part θ δ ε := by
  obtain ⟨tab,x,Y,law,pos,safe,swaps,first,parity,sets,sites,dis,ind,prior,avg,
    M,K,usedEq,ins,pack,counts,terminal,label,proper,light,waiting⟩ := picked
  let added := packEdges G R ∅ u (extra A B (remain (actual G R u))) K
  let Y' := switched G Y (packSites K) added
  let missed := predicted S (fun c y => y ∈ ends S x c) K
  let paint := labelOf missed
  have data := spec.packSwitch pack swaps ins (spec.pack_closed swaps pack usedEq)
  have misses := spec.pack_misses swaps pack usedEq ins p.zones
  have agree : ∀ c v, v ∉ M.used c → G.star (Y c) v = G.star (U c) v := by
    rw [usedEq]
    exact swaps.outside
  have change := spec.pack_discrepancy pack agree p.zones data counts terminal
  have second := spec.pack_parity p pack agree data
  have allowed (c : C) : Y' c ⊆ U c ∪ R := by
    intro a ha
    rcases mem_union.mp (named_subset G Y (packSites K) added c ha) with base | add
    · exact swaps.allowed c base
    exact mem_union_right _ (mem_sdiff.mp (packEdges_subset G R ∅ u _ K c add)).1
  have outside (c v) (off : ¬changed K c v) : G.star (Y' c) v = G.star (Y c) v :=
    data.outside (fun hv => off (mem_packSites.mp hv))
  have painted (v) (hv : v ∈ S) (c) :
      paint v = some c ↔ ¬(G.star (Y' c) v).Nonempty :=
    (label v hv c).trans (misses c v hv).symm
  refine ⟨tab,x,Y,law,pos,safe,swaps,first,parity,sets,sites,dis,ind,prior,avg,M,K,usedEq,ins,
    pack,counts,terminal,Y',paint,?_,misses⟩
  refine ⟨rfl,data.matching,data.pairwise,allowed,outside,?_,painted,live,proper,?_,
    fun v i => (waiting v i).le,?_,fun i c => counts.visits (.inl i) c,change.1,change.2,second⟩
  · intro v hv c k hc hk
    exact Option.some.inj (((painted v hv c).mpr hc).symm.trans ((painted v hv k).mpr hk))
  · intro c s
    let B₀ := O.filter fun v => paint (j v) = some c
    have sub : B₀.map j ⊆ S.filter (missed c) := by
      intro v hv
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hv
      obtain ⟨inside,hit⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨live b inside,(label _ (live b inside) c).mp hit⟩
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => nn s v)).trans (light c s))
    rw [sum_map]
    exact sum_le_sum fun v hv =>
      (First.Contacts.light_map H d θ O L j s (mem_filter.mp hv).1).ge
  · intro v
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (counts.colors v)
    intro c hc
    exact mem_filter.mpr ⟨mem_univ _, by
      by_contra off
      exact (mem_filter.mp hc).2 (outside c v off)⟩

end
end MultiTotal.Shortcut
