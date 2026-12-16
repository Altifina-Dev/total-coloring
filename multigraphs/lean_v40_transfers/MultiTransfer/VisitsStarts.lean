import MultiTransfer.Visits
import MultiTransfer.Table
import MultiPath.Joint

/-! On active vertices the starting sets are the misses of the
returned colors in the live region. A paired pad contains no such
vertex. An ordinary pad uses the two side tests of the recoloring. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    {G : Graph V E} {P : Parts I V} {d N r h : ℕ} {Q : G.PadGraphs P N d}
    {γ η u L : ℝ} {F R : Finset (G.padHost P Q).EdgeType}
    {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {e : (↥(active G P N d)) → Option K} {T : Fin r → Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "M" => Walk.misses (induced (H) (X)) (fun j => narrow (H) (X) (T j)) S

set_option maxHeartbeats 1500000 in
theorem Joint.visit_starts (ok : Joint G P Q (X) A B S e F R r h u γ η L T)
    (live_eq : S.map (put (X)) = live G P N d) :
    ∀ c, ∀ Y ∈ visitFamily G P Q, (((M) c ∩ Y).card : ℝ) ≤
      2 * (2 * 10^8 * (d:ℝ)^((1:ℝ)/3)) := by
  obtain ⟨C,J,dec,_,_,_,U,_,_,_,_,_,_,_,a,good,back,_⟩ := ok
  intro c Y hY
  have lift (Z W : Finset (G.PadVertex P N d))
      (cover : ∀ v ∈ Z, v ∈ live G P N d → v ∈ W) :
      (((M) c ∩ visitClip (X) Z).card : ℝ) ≤ ((W.filter fun y => ¬a.hit c y).card : ℝ) := by
    rw [← card_map (put (X)), Nat.cast_le]
    refine card_le_card ?_
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    obtain ⟨start,hit⟩ := mem_inter.mp hx
    obtain ⟨hs,free⟩ := mem_filter.mp start
    have live_x : x.val ∈ live G P N d := by
      rw [← live_eq]
      exact mem_map.mpr ⟨x,hs,rfl⟩
    exact mem_filter.mpr ⟨cover _ (mem_visitClip.mp hit) live_x,fun h =>
      free ((narrow_some (H) (X) (back.inside c) x).mpr ((back.hit c x.val).mpr h))⟩
  have cap := good.spread.size c
  rcases mem_union.mp hY with near | block
  · obtain ⟨y,_,rfl⟩ := mem_image.mp near
    refine (lift _ (regionNeighbors G P Q y) ?_).trans
      ((cap _ (watch_neighbors G P Q y)).trans ?_)
    · exact fun _ hy hl => mem_filter.mpr ⟨hy,(mem_filter.mp hl).2⟩
    · exact le_mul_of_one_le_left (by positivity) (by norm_num)
  obtain ⟨i,_,rfl⟩ := mem_image.mp block
  by_cases fixed : P.opposite i = i
  · rw [visitUnion, fixed, union_idempotent]
    refine (lift _ _ (fun _ hx _ => hx)).trans ?_
    rw [padSet_union (G.padEmbed P N d) i, filter_union, two_mul]
    refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    exact add_le_add (cap _ (watch_side G P Q fixed true)) (cap _ (watch_side G P Q fixed false))
  · refine (lift _ ∅ ?_).trans ?_
    · intro v hv hl
      have out := (mem_live G P).mp hl
      rcases mem_union.mp hv with left | right
      · exact (fixed (out i left)).elim
      exact (P.inv.injective.ne fixed (out _ right)).elim
    · rw [filter_empty, card_empty, Nat.cast_zero]
      positivity

theorem Joint.visits (ok : Joint G P Q (X) A B S e F R r h u γ η L T)
    (live_eq : S.map (put (X)) = live G P N d)
    (host : ∀ x, (H).deg x = d)
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i)) (np : 0 < N) :
    (∀ v, ((visitFamily G P Q).filter fun Y => v ∈ Y).card ≤ d+2) ∧
    (∀ Y ∈ visitFamily G P Q, (Y.card : ℝ) ≤ 4002*(N:ℝ)*d) ∧
    (∀ c, ∀ Y ∈ visitFamily G P Q, (((M) c ∩ Y).card : ℝ) ≤
      2 * (2 * 10^8 * (d:ℝ)^((1:ℝ)/3))) :=
  ⟨visit_incidence G P Q host, visit_size G P Q host pads np, ok.visit_starts live_eq⟩

end
end MultiTotal.Stage
