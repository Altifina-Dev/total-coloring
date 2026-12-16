import MultiGrouped.Active
import MultiTotalNext.RoundSpanning

/-!
For a vertex in an omitted part the active star is the image of
the original kept star. Every other vertex of the padded host
keeps its entire star, including the new padding vertices.
-/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical

private theorem port_excludes_left {V X Y : Type} (peer : X → X)
    (inv : Function.Involutive peer) (fixed : ∀ x, peer x ≠ x) (x : V)
    (e : (portGraph V Y peer inv fixed).edgeSet) :
    ¬ (simpleNames (portGraph V Y peer inv fixed)).Inc (.inl x) e := by
  have no (v : V ⊕ X ⊕ Y) : ¬ (portGraph V Y peer inv fixed).Adj (.inl x) v := by
    rcases v with y | z | p <;> simp [portGraph]
  have adj := simpleNames_adj (portGraph V Y peer inv fixed) e
  rintro (eq | eq)
  · rw [eq] at adj
    exact no _ adj
  · rw [eq] at adj
    exact no _ adj.symm

private theorem join_excludes_outside {V I : Type} {W : I → Type}
    (A : ∀ i, W i ↪ V) (J : ∀ i, SimpleGraph (W i)) (x : V)
    (out : ∀ i z, A i z ≠ x) (e : (TotalColoring.Host.join A J).edgeSet) :
    ¬ (simpleNames (TotalColoring.Host.join A J)).Inc x e := by
  obtain ⟨i,u,v,a,b,_⟩ := simpleNames_adj (TotalColoring.Host.join A J) e
  rintro (eq | eq)
  · exact out i u (a.trans eq)
  · exact out i v (b.trans eq)

variable {V E I : Type} [Fintype E] (G : Graph V E) (P : Parts I V)
    (K : Finset I) (opp : ∀ i ∈ K, P.opposite i ∈ K) {N d : ℕ}

theorem padExterior_inc (Q : G.PadGraphs P N d) {x : V} (out : P.exterior x)
    {e : (G.padHost P Q).EdgeType} (he : (G.padHost P Q).Inc (.inl x) e) :
    ∃ z : G.keptEdges P, G.keptName P Q z = e := by
  rcases e with (f | f) | f
  · exact ⟨f,rfl⟩
  · exact (port_excludes_left (Y := G.PadExtra P N d) (G.padPeer P (d := d))
      (G.padPeer_involutive P) (G.padPeer_ne P) x f he).elim
  · have away (i : I) (u : G.PadBlock P N d i) : G.padEmbed P N d i u ≠ .inl x := by
      rcases u with (y | p | b) | z
      · intro eq
        have same : y.val = x := Sum.inl.inj eq
        exact out i (same ▸ y.property)
      · exact Sum.inr_ne_inl
      · exact Sum.inr_ne_inl
      · exact Sum.inr_ne_inl
    exact (join_excludes_outside (G.padEmbed P N d) Q (.inl x) away f he).elim

variable [Fintype V] (J : G.PadGraphs (subParts P K opp) N d)

local notation "R" => (subParts P K opp)
local notation "H" => (G.padHost R J)
local notation "L" => (G.activePad P K opp J)

theorem activePad_incident {i : I} {x : V} (hi : i ∉ K) (hx : x ∈ P.part i)
    {e : (H).EdgeType} (he : e ∈ (H).star L (.inl x)) :
    ∃ f : G.keptEdges P, G.Inc x f.val ∧ e = (G.activeOriginal P K opp J f).val := by
  have out : (R).exterior x := by
    intro j mem
    have same : j.val = i := P.unique mem hx
    exact hi (same ▸ j.property)
  obtain ⟨mem,inc⟩ := (H).mem_star.mp he
  obtain ⟨z,rfl⟩ := G.padExterior_inc R J out inc
  have hz : z.val ∈ G.keptEdges P := (G.activePad_original P K opp J z).mp mem
  exact ⟨⟨z.val,hz⟩,(G.keptName_inc R J x z).mp inc,rfl⟩

theorem activePad_real {i : I} {x : V} (hi : i ∉ K) (hx : x ∈ P.part i)
    {e : (H).EdgeType} (he : e ∈ (H).star L (.inl x)) : G.hostReal R J e := by
  obtain ⟨f,_,rfl⟩ := G.activePad_incident P K opp J hi hx he
  trivial

theorem activePad_star {i : I} {x : V} (hi : i ∉ K) (hx : x ∈ P.part i) :
    (H).star L (.inl x) = G.liftNames R J (G.star (G.keptEdges P) x) := by
  ext e
  constructor
  · intro he
    obtain ⟨f,inc,rfl⟩ := G.activePad_incident P K opp J hi hx he
    exact (G.mem_liftNames R J).mpr
      ⟨⟨f.val,G.keptEdges_subParts P K opp f.property⟩,G.mem_star.mpr ⟨f.property,inc⟩,rfl⟩
  · intro he
    obtain ⟨z,hz,rfl⟩ := (G.mem_liftNames R J).mp he
    obtain ⟨keep,inc⟩ := G.mem_star.mp hz
    exact (H).mem_star.mpr ⟨(G.activePad_original P K opp J z).mpr keep,
      (G.keptName_inc R J x z).mpr inc⟩

theorem activePad_star_map {i : I} {x : V} (hi : i ∉ K) (hx : x ∈ P.part i) :
    ((H).spanning L).star univ (.inl x) =
      ((G.spanning (G.keptEdges P)).star univ x).map (G.activeOriginal P K opp J) := by
  ext e
  constructor
  · intro he
    have inc : (H).Inc (.inl x) e.val := (((H).spanning L).mem_star.mp he).2
    obtain ⟨f,hit,eq⟩ := G.activePad_incident P K opp J hi hx
      ((H).mem_star.mpr ⟨e.property,inc⟩)
    exact mem_map.mpr ⟨f,(G.spanning (G.keptEdges P)).mem_star.mpr
      ⟨mem_univ _,hit⟩,Subtype.ext eq.symm⟩
  · intro he
    obtain ⟨f,hf,rfl⟩ := mem_map.mp he
    exact ((H).spanning L).mem_star.mpr ⟨mem_univ _,(G.activeOriginal_inc P K opp J x f).mpr
      ((G.spanning (G.keptEdges P)).mem_star.mp hf).2⟩

theorem activePad_card {i : I} {x : V} (hi : i ∉ K) (hx : x ∈ P.part i) :
    ((H).star L (.inl x)).card = (G.star (G.keptEdges P) x).card := by
  rw [← (H).spanning_deg, deg, G.activePad_star_map P K opp J hi hx, card_map]
  exact G.spanning_deg (G.keptEdges P) x

theorem activePad_full (v : G.PadVertex R N d)
    (off : ∀ x : V, v = .inl x → ∀ i, i ∉ K → x ∉ P.part i) :
    (H).star L v = (H).star univ v := by
  ext e
  rw [mem_star, mem_star, and_iff_right (mem_univ _)]
  refine ⟨And.right, fun inc => ⟨?_,inc⟩⟩
  rcases e with (f | f) | f
  · have pick : ∃ x : V, v = .inl x ∧ G.Inc x f.val := by
      rcases inc with a | b
      · exact ⟨G.a f.val,a.symm,.inl rfl⟩
      · exact ⟨G.b f.val,b.symm,.inr rfl⟩
    obtain ⟨x,eq,hit⟩ := pick
    have mem : f.val ∈ G.star (G.keptEdges R) x := G.mem_star.mpr ⟨f.property,hit⟩
    rw [← G.star_subParts P K opp x (off x eq)] at mem
    exact (G.activePad_original P K opp J f).mpr (G.mem_star.mp mem).1
  · exact G.activePad_port P K opp J f
  · exact G.activePad_virtual P K opp J f

theorem activePad_full_original (x : V) (off : ∀ i, i ∉ K → x ∉ P.part i) :
    (H).star L (.inl x) = (H).star univ (.inl x) := by
  apply G.activePad_full P K opp J
  intro y eq
  exact Sum.inl.inj eq ▸ off

theorem activePad_full_aux (v : G.PadEnd R d ⊕ G.PadExtra R N d) :
    (H).star L (.inr v) = (H).star univ (.inr v) :=
  G.activePad_full P K opp J _ fun _ eq => (Sum.inr_ne_inl eq).elim

end MultiTotal.Graph
