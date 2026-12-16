import MultiCut.Pad

/-! Every virtual edge internal to a test is already internal to
its ordinary padding vertices. Applying sparsity only on those
vertices gives the smaller right-hand side required for the cut. -/

namespace MultiTotal.Stage

open Finset Graph Walk TotalColoring.Host
open scoped Classical
noncomputable section

private theorem inside_ends {V E : Type} [Fintype E] (G : Graph V E)
    {T : Finset V} {e : E} (h : e ∈ G.inside T) : G.a e ∈ T ∧ G.b e ∈ T :=
  (mem_filter.mp h).2

private theorem right_count {V E F : Type} [Fintype E] [Fintype F]
    (B : Graph V E) (J : Graph V F) (L : Finset V) [DecidableEq (↥L)]
    [DecidableEq (↥((B.overlay J).inside L))]
    (Z : Finset (↥((B.overlay J).inside L))) (O T : Finset (↥L))
    (right : ∀ e ∈ Z, e.val.isRight)
    (ends : ∀ e ∈ Z, (induced (B.overlay J) L).a e ∈ O ∧
      (induced (B.overlay J) L).b e ∈ O) :
    Factor.count (induced (B.overlay J) L) Z T ≤
      ((J.inside ((T ∩ O).map (put L))).card : ℝ) := by
  let H := B.overlay J
  let H₀ := induced H L
  let name := Function.Embedding.subtype (fun e => e ∈ H.inside L)
  let W := (T ∩ O).map (put L)
  have sub : (H₀.inside T ∩ Z).map name ⊆ (J.inside W).map Function.Embedding.inr := by
    intro e he
    obtain ⟨z, hz, rfl⟩ := mem_map.mp he
    obtain ⟨inside, hv⟩ := mem_inter.mp hz
    have ht := inside_ends H₀ inside
    have a : H.a z.val ∈ W :=
      mem_map.mpr ⟨H₀.a z, mem_inter.mpr ⟨ht.1, (ends z hv).1⟩, rfl⟩
    have b : H.b z.val ∈ W :=
      mem_map.mpr ⟨H₀.b z, mem_inter.mpr ⟨ht.2, (ends z hv).2⟩, rfl⟩
    have h := right z hv
    change z.val ∈ (J.inside W).map Function.Embedding.inr
    generalize z.val = r at a b h ⊢
    rcases r with r | r
    · cases h
    · exact mem_map.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, a, b⟩, rfl⟩
  have cmp := card_le_card sub
  rw [card_map, card_map] at cmp
  exact Nat.cast_le.mpr cmp

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N : ℕ} (Q : G.PadGraphs P N d)

local notation "X" => active G P N d
local notation "O" => ordinaryZone G P N d
local notation "H" => G.padHost P Q

theorem padding_thin [DecidableEq (↥(X))] [DecidableEq (↥((H).inside (X)))]
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (T : Finset (↥(X))) (sm : T.card ≤ N * d) :
    2 * Factor.count (induced (H) (X)) (virtualNames G P Q) T ≤
      0.05 * (d : ℝ) * (T ∩ (O)).card := by
  let W := (T ∩ (O)).map (put (X))
  let J := TotalColoring.Host.join (G.padEmbed P N d) Q
  have size : W.card ≤ N * d := by
    rw [show W = (T ∩ (O)).map (put (X)) from rfl, card_map]
    exact (card_le_card inter_subset_left).trans sm
  have small := padded_virtual (G.padEmbed P N d) Q (G.padEmbed_sep P N d) pads W size
  have cmp := right_count (G.nonvirtual P N d) (simpleNames J) (X)
    (virtualNames G P Q) (O) T (fun _ => (mem_virtualNames G P Q).mp)
    (fun _ => virtual_in_zone G P Q pads)
  refine ((mul_le_mul_of_nonneg_left cmp (by norm_num : (0 : ℝ) ≤ 2)).trans small).trans ?_
  rw [show (0.05 : ℝ) = 1 / 20 by norm_num]
  have bd := card_le_card (inner_subset (G.padEmbed P N d) W)
  have eq : W.card = (T ∩ (O)).card := card_map _
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (bd.trans_eq eq)) (by positivity)

end
end MultiTotal.Stage
