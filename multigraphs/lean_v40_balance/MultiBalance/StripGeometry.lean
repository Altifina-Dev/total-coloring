import MultiBalance.StripData

/-! No incidence at a live vertex is removed. At an original vertex
in a paired part the surviving incidences are exactly the nonvirtual
ones. This uses the matching of ports and the bipartition of each
padding graph, including the newly inserted edges. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {N d : ℕ}

private theorem port_keep (N d : ℕ) (p : G.PadEnd P d) :
    keepVertex G P (N := N) (d := d) (.inr (.inl p)) ↔ P.opposite p.1 = p.1 := by
  have hit : Sum.inr (Sum.inl p) ∈ padSide (G.padEmbed P N d) (p.1,true) :=
    mem_map.mpr ⟨.inl (.inr (.inl p.2)),mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  constructor
  · rintro (h | h)
    · exact (mem_live G P).mp h _ (padSide_sub _ _ hit)
    · cases h
  · exact fun h => Or.inl (live_side G P N d h true hit)

private theorem nonvirtual_keep (e : (G.nonvirtual P N d).EdgeType) :
    keepVertex G P ((G.nonvirtual P N d).a e) ↔
      keepVertex G P ((G.nonvirtual P N d).b e) := by
  rcases e with e | e
  · exact iff_of_true (.inr rfl) (.inr rfl)
  · let K := portGraph V (G.PadExtra P N d) (G.padPeer P (d := d))
      (G.padPeer_involutive P) (G.padPeer_ne P)
    change keepVertex G P ((simpleNames K).a e) ↔ keepVertex G P ((simpleNames K).b e)
    have adj := simpleNames_adj K e
    generalize (simpleNames K).a e = x at adj ⊢
    generalize (simpleNames K).b e = y at adj ⊢
    rcases x with v | p | z <;> rcases y with w | q | b <;> try exact False.elim adj
    change G.padPeer P p = q at adj
    rw [← adj,port_keep,port_keep]
    change P.opposite p.1 = p.1 ↔ P.opposite (P.opposite p.1) = P.opposite p.1
    rw [P.inv p.1]
    exact eq_comm

theorem short_deleted {i : I} (hi : P.opposite i ≠ i) {v : G.PadVertex P N d}
    (hv : v ∈ padSide (G.padEmbed P N d) (i,false)) : ¬ keepVertex G P v := by
  rintro (act | orig)
  · exact hi ((mem_live G P).mp act _ (padSide_sub _ _ hv))
  · obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    rcases x with x | z
    · cases (mem_filter.mp hx).2
    · cases orig

variable (Q : G.PadGraphs P N d) (C : Finset (G.padHost P Q).EdgeType)
    (J : SimpleGraph (G.PadVertex P N d)) [DecidableRel J.Adj]

local notation "B" => onHost G P Q C J
local notation "A" => G.padEmbed P N d

theorem base_keep {e : ↥C ⊕ J.edgeSet} (he : e ∈ baseNames G P Q C J) :
    keepVertex G P ((B).a e) ↔ keepVertex G P ((B).b e) := by
  obtain ⟨⟨t,ht⟩,rfl,hl⟩ := (base_mem G P Q C J).mp he
  rcases t with x | y
  · exact nonvirtual_keep G P x
  · cases hl

variable (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (safe : ∀ x y, J.Adj x y → NewPair ((G.padHost P Q).view univ)
      (side G P N d true) (side G P N d false) x y)

include pads safe

theorem keep_live {v : G.PadVertex P N d} (hv : v ∈ live G P N d)
    {e : ↥C ⊕ J.edgeSet} (inc : (B).Inc v e) :
    keepVertex G P ((B).a e) ∧ keepVertex G P ((B).b e) := by
  by_cases base : e ∈ baseNames G P Q C J
  · have eq := base_keep G P Q C J base
    rcases inc with h | h
    · have a : keepVertex G P ((B).a e) := .inl (h.symm ▸ hv)
      exact ⟨a,eq.mp a⟩
    · have b : keepVertex G P ((B).b e) := .inl (h.symm ▸ hv)
      exact ⟨eq.mpr b,b⟩
  have same (i) : (B).a e ∈ padSet (A) i ↔ (B).b e ∈ padSet (A) i := by
    obtain ⟨l,r⟩ := virtual_opposite G P Q C J pads safe univ i e (mem_univ _) base
    rw [padSet_union (A) i,mem_union,mem_union,l,r,or_comm]
  have eq : (B).a e ∈ live G P N d ↔ (B).b e ∈ live G P N d := by
    rw [mem_live,mem_live]
    exact forall_congr' fun i => imp_congr (same i) Iff.rfl
  rcases inc with h | h
  · have a : (B).a e ∈ live G P N d := h.symm ▸ hv
    exact ⟨.inl a,.inl (eq.mp a)⟩
  · have b : (B).b e ∈ live G P N d := h.symm ▸ hv
    exact ⟨.inl (eq.mpr b),.inl b⟩

theorem keep_paired {i : I} (hi : P.opposite i ≠ i) {x : V} (hx : x ∈ P.part i)
    {e : ↥C ⊕ J.edgeSet} (inc : (B).Inc (.inl x) e) :
    (keepVertex G P ((B).a e) ∧ keepVertex G P ((B).b e)) ↔ e ∈ baseNames G P Q C J := by
  have hit : Sum.inl x ∈ padSide (A) (i,true) :=
    mem_map.mpr ⟨.inl (.inl ⟨x,hx⟩),mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  constructor
  · rintro ⟨a,b⟩
    by_contra off
    obtain ⟨l,r⟩ := virtual_opposite G P Q C J pads safe univ i e (mem_univ _) off
    rcases inc with h | h
    · exact short_deleted G P hi (l.mp (h.symm ▸ hit)) b
    · exact short_deleted G P hi (r.mpr (h.symm ▸ hit)) a
  · intro base
    have eq := base_keep G P Q C J base
    rcases inc with h | h
    · have a : keepVertex G P ((B).a e) := .inr (by rw [h]; rfl)
      exact ⟨a,eq.mp a⟩
    · have b : keepVertex G P ((B).b e) := .inr (by rw [h]; rfl)
      exact ⟨eq.mpr b,b⟩

omit pads safe in
theorem strip_base {r : ℕ} (U : Fin r → Finset (↥C ⊕ J.edgeSet))
    (p : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (s : ∀ x y, J.Adj x y → NewPair ((G.padHost P Q).view univ)
      (side G P N d true) (side G P N d false) x y)
    {i : I} (hi : P.opposite i ≠ i) :
    ∀ x ∈ P.part i, ∀ e ∈ strip G P Q C J U, (B).Inc (.inl x) e → e ∈ baseNames G P Q C J := by
  intro x hx e he inc
  exact (keep_paired G P Q C J p s hi hx inc).mp ((mem_strip G P Q C J U).mp he).2

end
end MultiTotal.Stage
