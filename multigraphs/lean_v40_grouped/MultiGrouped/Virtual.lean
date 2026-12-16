import MultiTotalNext.PadShore

/-!
The virtual names are the right summand of the padded host.
Their induced counts come from the disjoint padding graphs.
On the padded vertices all other incidences come from the
original kept stars or the auxiliary matching.
-/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

theorem inner_univ_iff {W I : Type} [Fintype W] [Fintype I] {A : I → Type}
    (U : ∀ i, A i ↪ W) (x : W) : x ∈ inner U univ ↔ ∃ i y, U i y = x := by
  constructor
  · intro hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨y,_,eq⟩ := mem_map.mp hi
    exact ⟨i,y,eq⟩
  · rintro ⟨i,y,eq⟩
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr ⟨y,mem_preimage.mpr (mem_univ _),eq⟩⟩

private theorem inside_iff {V E : Type} [Fintype E] (G : Graph V E) (S : Finset V) (e : E) :
    e ∈ G.inside S ↔ G.a e ∈ S ∧ G.b e ∈ S := by simp [inside]

private theorem right_inside {V E F : Type} [Fintype E] [Fintype F]
    (G : Graph V E) (B : Graph V F) (S : Finset V) (e : E ⊕ F) :
    e ∈ (G.overlay B).inside S ∧ e.isRight ↔
      e ∈ (B.inside S).map Function.Embedding.inr := by
  rcases e with e | e <;> simp [inside_iff,overlay]

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {N d : ℕ} (J : G.PadGraphs P N d)

local notation "H" => (G.padHost P J)
local notation "U" => (G.padEmbed P N d)
local notation "Q" => (TotalColoring.Host.join U J)

def virt : Finset (H).EdgeType := univ.filter fun e => e.isRight

@[simp] theorem virt_left (e : (G.nonvirtual P N d).EdgeType) :
    Sum.inl e ∉ G.virt P J := by simp [virt]

@[simp] theorem virt_right (e : (Q).edgeSet) :
    Sum.inr e ∈ G.virt P J := mem_filter.mpr ⟨mem_univ _,rfl⟩

theorem virt_ends {e : (H).EdgeType} (he : e ∈ G.virt P J) :
    (H).a e ∈ inner U univ ∧ (H).b e ∈ inner U univ := by
  rcases e with e | e
  · exact (G.virt_left P J e he).elim
  obtain ⟨i,x,y,a,b,_⟩ := simpleNames_adj Q e
  exact ⟨(inner_univ_iff U _).mpr ⟨i,x,a⟩,(inner_univ_iff U _).mpr ⟨i,y,b⟩⟩

theorem virt_inside (S : Finset (G.PadVertex P N d)) :
    ((H).inside S ∩ G.virt P J).card = ((simpleNames Q).inside S).card := by
  have eq : (H).inside S ∩ G.virt P J =
      ((simpleNames Q).inside S).map Function.Embedding.inr := by
    ext e
    rw [mem_inter,virt,mem_filter,and_iff_right (mem_univ _)]
    exact right_inside (G.nonvirtual P N d) (simpleNames Q) S e
  rw [eq,card_map]

theorem virt_sparse (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (J i))
    (S : Finset (G.PadVertex P N d)) (sm : S.card ≤ N * d) :
    2 * (((H).inside S ∩ G.virt P J).card : ℝ) ≤ 0.05 * d * S.card := by
  rw [G.virt_inside, show (0.05 : ℝ) = 1 / 20 by norm_num]
  apply le_trans (padded_virtual U J (G.padEmbed_sep P N d) pads S sm)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (inner_subset U S)))
    (by positivity)

theorem virt_compl_card (v : G.PadVertex P N d) :
    ((H).star (univ \ G.virt P J) v).card = (G.nonvirtual P N d).deg v := by
  symm
  unfold deg
  apply card_bij (fun e _ => Sum.inl e)
  · intro e he
    exact (H).mem_star.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,G.virt_left P J e⟩,
      ((G.nonvirtual P N d).mem_star.mp he).2⟩
  · exact fun _ _ _ _ h => Sum.inl.inj h
  · rintro (e | e) he
    · exact ⟨e,(G.nonvirtual P N d).mem_star.mpr ⟨mem_univ _,((H).mem_star.mp he).2⟩,rfl⟩
    · exact ((mem_sdiff.mp ((H).mem_star.mp he).1).2 (G.virt_right P J e)).elim

theorem virt_other {μ : ℕ} (mp : 0 < μ) (large : 100 * μ ≤ d)
    (cap : ∀ i, ∀ x ∈ P.part i, ((G.star (G.keptEdges P) x).card : ℝ) ≤ d / (100 * μ : ℝ))
    (v : G.PadVertex P N d) (hv : v ∈ inner U univ) :
    (((H).star (univ \ G.virt P J) v).card : ℝ) ≤ d / (100 * μ : ℝ) := by
  rw [G.virt_compl_card]
  obtain ⟨i,x,rfl⟩ := (inner_univ_iff U v).mp hv
  rcases x with x | z
  · rw [G.nonvirtual_long P]
    rcases x with x | p | b
    · exact cap i x.val x.property
    · rw [padDemand, Nat.cast_one, le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast large
    · rw [padDemand, Nat.cast_zero]
      positivity
  · rw [G.nonvirtual_short P, Nat.cast_zero]
    positivity

end
end MultiTotal.Graph
