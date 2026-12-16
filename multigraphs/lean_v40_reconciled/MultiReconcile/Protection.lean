import MultiMain.SharpProtection

/-! Lemma 7.6, Step 2. At a high vertex the edges leading to undersized
cores can occupy several classes. We charge six for each class and then
remove the protected names. The same reserve still pays for replacements. -/

namespace MultiTotal.Graph

open Finset Factor Protect TotalColoring.Host TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N : ℕ} (J : G.PadGraphs P N d) (small : I → Prop)
    {U H : Finset V}

private theorem option_count {Y B : Type} (K : Graph Y B) (R W F : Finset B)
    (T L : Finset Y) (v : ↥T) (f : ℕ) {z a : ℝ} {d : ℕ}
    (charge : (K.star F v.val).card ≤ f) (cap : (f:ℝ) ≤ 2*(Real.log d)^2)
    (room : a + 4*(Real.log d)^2 ≤ z*d/8)
    (raw : z*d/4 - a ≤ ((available K R ∅ T L v).card:ℝ)) :
    z*d/4 - a - f ≤ ((available K R F T L v).card:ℝ) ∧
    z*d/8 + lost K W F v.val ≤ ((available K R F T L v).card:ℝ) := by
  have sub : available K R ∅ T L v ⊆ available K R F T L v ∪ K.star F v.val := by
    intro e he
    obtain ⟨hit,other⟩ := mem_filter.mp he
    obtain ⟨name,inc⟩ := K.mem_star.mp hit
    by_cases h : e ∈ F
    · exact mem_union_right _ (K.mem_star.mpr ⟨h,inc⟩)
    · exact mem_union_left _ (mem_filter.mpr
        ⟨K.mem_star.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp name).1,h⟩,inc⟩,other⟩)
  have size : ((available K R ∅ T L v).card:ℝ) ≤ ((available K R F T L v).card:ℝ) + f := by
    exact_mod_cast (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left charge _))
  have loss : (lost K W F v.val:ℝ) ≤ f := by
    refine Nat.cast_le.mpr ((card_le_card ?_).trans charge)
    intro e he
    obtain ⟨a,b⟩ := K.mem_star.mp he
    exact K.mem_star.mpr ⟨(mem_inter.mp a).2,b⟩
  have keep := sub_le_iff_le_add.mpr (raw.trans size)
  exact ⟨keep,by linarith only [keep,cap,room,loss]⟩

theorem protected_options {τ θ θ₁ η β : ℝ} {p j k h : ℕ}
    {lab : G.PadVertex P N d → (G.padHost P J).EdgeType → PadClasses.Label τ}
    {R W : Finset (G.padHost P J).EdgeType}
    (ref : (G.hostClasses P J small).Refines τ d lab)
    (split : OnOriginal (G.padHost P J) R W lab d (N*d) j k h)
    (r : Protect.Ready d N j p θ θ₁ η β τ)
    (union : ∀ y, y ∈ U ↔ ∃ i, P.opposite i = i ∧ 2 * (P.part i).card < d + 2 ∧ y ∈ P.part i)
    (out : Disjoint H U) (many : ∀ x ∈ H, θ * d ≤ G.edgeTo U x)
    (v : ↥(H.map (Function.Embedding.inl : V ↪ G.PadVertex P N d)))
    (F : Finset (G.padHost P J).EdgeType) (f : ℕ)
    (charge : ((G.padHost P J).star F v.val).card ≤ f)
    (cap : (f:ℝ) ≤ 2*(Real.log d)^2) :
    let z := θ * (4 * share j)
    let choices := available (G.padHost P J) R F (H.map Function.Embedding.inl)
      (U.map Function.Embedding.inl) v
    z*d/4 - 6*(400/τ+4) - f ≤ (choices.card:ℝ) ∧
    z*d/8 + lost (G.padHost P J) W F v.val ≤ (choices.card:ℝ) := by
  exact option_count _ R W F _ _ v f charge cap r.scale.room
    (G.hostMarked_supply P J small ref split r.pos union out many v)

end
end MultiTotal.Graph
