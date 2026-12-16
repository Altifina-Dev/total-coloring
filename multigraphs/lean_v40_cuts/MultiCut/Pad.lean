import MultiReserve.Live
import MultiReserve.Kept

/-!
## Ordinary padding in the active host

All vertices of each ordinary block remain active. At every original
vertex in a paired part the active edges are original, so all surviving
virtual names have both endpoints in ordinary blocks.
-/

namespace MultiTotal.Stage

open Finset Graph Protect Walk TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N : ℕ}

local notation "X" => active G P N d

def ordinaryZone (N d : ℕ) : Finset (↥(active G P N d)) :=
  univ.filter fun x => ∃ i, P.opposite i = i ∧ x.val ∈ padSet (G.padEmbed P N d) i

local notation "O" => ordinaryZone G P N d

theorem mem_ordinaryZone (x : ↥(X)) :
    x ∈ (O) ↔ ∃ i, P.opposite i = i ∧ x.val ∈ padSet (G.padEmbed P N d) i := by
  simp only [ordinaryZone, mem_filter, mem_univ, true_and]

theorem ordinary_live (x : ↥(X)) (hx : x ∈ (O)) : x.val ∈ live G P N d := by
  obtain ⟨i, hi, hit⟩ := (mem_ordinaryZone G P x).mp hx
  refine (mem_live G P).mpr fun j hj => ?_
  have eq := Option.some.inj (((block_pad G P _ _).mp hit).symm.trans
    ((block_pad G P _ _).mp hj))
  exact eq ▸ hi

theorem outside_ordinaryZone (x : ↥(X)) (hx : x ∉ (O)) : ∃ v, x.val = .inl v := by
  rcases (mem_active G P).mp x.property with live | orig
  · have away (i : I) (z) : G.padEmbed P N d i z ≠ x.val := by
      intro eq
      have hit : x.val ∈ padSet (G.padEmbed P N d) i := mem_map.mpr ⟨z, mem_univ _, eq⟩
      exact hx ((mem_ordinaryZone G P x).mpr ⟨i, (mem_live G P).mp live i hit, hit⟩)
    obtain ⟨v, eq, _⟩ := G.padExterior P away
    exact ⟨v, eq⟩
  · generalize x.val = v at orig ⊢
    rcases v with v | aux
    · exact ⟨v, rfl⟩
    · cases orig

theorem ordinary_away {K : Type} [DecidableEq (↥(active G P N d))]
    {A B : K → Finset (↥(X))} (sides : Sides G P (X) A B) (k : K) :
    Disjoint (A k ∪ B k) (O) := by
  apply disjoint_left.mpr
  intro x hx ho
  have live := (mem_live G P).mp (ordinary_live G P x ho)
  obtain ⟨i, hi, ha, hb⟩ := sides k
  rcases mem_union.mp hx with a | b
  · have hit : x.val ∈ (P.part i).map Function.Embedding.inl :=
      ha ▸ mem_map.mpr ⟨x, a, rfl⟩
    obtain ⟨v, hv, eq⟩ := mem_map.mp hit
    exact hi (live i ((block_pad G P _ _).mpr (eq ▸ block_original G P N d hv)))
  · have hit : x.val ∈ (P.part (P.opposite i)).map Function.Embedding.inl :=
      hb ▸ mem_map.mpr ⟨x, b, rfl⟩
    obtain ⟨v, hv, eq⟩ := mem_map.mp hit
    have same := live (P.opposite i)
      ((block_pad G P _ _).mpr (eq ▸ block_original G P N d hv))
    exact hi (same.symm.trans (P.inv i))

variable (Q : G.PadGraphs P N d)

local notation "H" => G.padHost P Q
local notation "H₀" => induced (H) (X)

def virtualNames : Finset (H₀).EdgeType :=
  narrow (H) (X) (univ.filter fun e => e.isRight)

theorem mem_virtualNames {e : (H₀).EdgeType} :
    e ∈ virtualNames G P Q ↔ e.val.isRight := by
  simp only [virtualNames, mem_narrow, mem_filter, mem_univ, true_and]

private theorem virtual_end (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    {e : (H₀).EdgeType} (he : e ∈ virtualNames G P Q) (x : ↥(X))
    (inc : (H₀).Inc x e) : x ∈ (O) := by
  by_contra outside
  obtain ⟨v, hv⟩ := outside_ordinaryZone G P x outside
  have inc' := (induced_inc (H) (X) x e).mp inc
  obtain ⟨t, ht⟩ : ∃ t, e.val = Sum.inr t := by
    have right := (mem_virtualNames G P Q).mp he
    generalize e.val = name at right ⊢
    rcases name with name | name
    · cases right
    · exact ⟨name, rfl⟩
  have hit : ∃ i, x.val ∈ padSet (G.padEmbed P N d) i := by
    let J := TotalColoring.Host.join (G.padEmbed P N d) Q
    obtain ⟨i, a, b, ha, hb, _⟩ := simpleNames_adj J t
    rw [ht] at inc'
    change (simpleNames J).Inc x.val t at inc'
    exact ⟨i, inc'.elim (fun h => mem_map.mpr ⟨a, mem_univ _, ha.trans h⟩)
      (fun h => mem_map.mpr ⟨b, mem_univ _, hb.trans h⟩)⟩
  obtain ⟨i, hi⟩ := hit
  have paired : P.opposite i ≠ i := fun same =>
    outside ((mem_ordinaryZone G P x).mpr ⟨i, same, hi⟩)
  have old := (block_pad G P _ _).mp hi
  rw [hv] at old inc'
  have real := (paired_active G P Q pads paired ((block_iff G P N d v i).mp old) inc').mp
    e.property
  rw [ht] at real
  exact real

theorem virtual_in_zone (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    {e : (H₀).EdgeType} (he : e ∈ virtualNames G P Q) :
    (H₀).a e ∈ (O) ∧ (H₀).b e ∈ (O) :=
  ⟨virtual_end G P Q pads he _ (.inl rfl), virtual_end G P Q pads he _ (.inr rfl)⟩

private theorem right_degree {W D F : Type} [Fintype D] [Fintype F]
    (B : Graph W D) (J : Graph W F) (x : W) :
    ((B.overlay J).star (univ.filter fun e => e.isRight) x).card = J.deg x := by
  have eq : (B.overlay J).star (univ.filter fun e => e.isRight) x =
      (J.star univ x).map Function.Embedding.inr := by
    ext e
    cases e <;> simp [Graph.Inc, Graph.overlay]
  rw [eq, card_map]
  rfl

theorem padding (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (x : ↥(X)) (hx : x ∈ (O)) :
    0.9 * (d : ℝ) ≤ ((H₀).star (virtualNames G P Q) x).card := by
  have live := ordinary_live G P x hx
  obtain ⟨i, _, hit⟩ := (mem_ordinaryZone G P x).mp hx
  obtain ⟨z, _, eq⟩ := mem_map.mp hit
  rw [virtualNames, live_card G P Q _ x live, ← eq]
  let J := TotalColoring.Host.join (G.padEmbed P N d) Q
  rw [right_degree (G.nonvirtual P N d) (simpleNames J), simpleNames_deg,
    join_degree _ _ (G.padEmbed_sep P N d), ← simpleNames_deg]
  rw [show (0.9 : ℝ) = 9/10 by norm_num]
  exact (pads i).minimum z

end
end MultiTotal.Stage
