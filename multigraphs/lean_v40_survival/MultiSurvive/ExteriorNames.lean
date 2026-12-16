import MultiLate.Translate
import MultiOdd.Away

/-!
Every name touching an exterior vertex of the active graph comes from
an original name. Consequently the shore test on the host is exactly
a cut test there, and failing the core test means avoiding both sides.
-/

namespace MultiTotal.Stage

open Finset Graph Walk TotalColoring.Host
open scoped Classical

private theorem cut_other {V E : Type} [Fintype E] {G : Graph V E} {U : Finset V}
    {x : V} {e : E} (hx : x ∉ U) (inc : G.Inc x e) :
    e ∈ G.boundary U ↔ G.other x e ∈ U := by
  rw [boundary,mem_filter,and_iff_right (mem_univ _),other]
  split <;> grind [Inc]

private theorem away_other {V E : Type} [Fintype E] {G : Graph V E} {U : Finset V}
    {x : V} {e : E} (hx : x ∉ U) (inc : G.Inc x e) :
    e ∈ Odd.away G U x ↔ G.other x e ∉ U := by
  rw [Odd.away,G.mem_star,and_iff_left inc,mem_filter,and_iff_right (mem_univ _),other]
  split <;> grind [Inc]

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N : ℕ} (Q : G.PadGraphs P N d)

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)
local notation "f" => original G P N d

theorem exterior_name {x : V} (hx : P.exterior x) {e : (H₀).EdgeType}
    (inc : (H₀).Inc ((f) x) e) : ∃ t, activeName G P Q t = e := by
  have pos : 0 < ((H₀).star {e} ((f) x)).card :=
    card_pos.mpr ⟨e,(H₀).mem_star.mpr ⟨mem_singleton_self _,inc⟩⟩
  rw [← translate_exterior G P Q {e} hx] at pos
  obtain ⟨a,ha⟩ := card_pos.mp pos
  obtain ⟨keep,he⟩ := (mem_translate G P Q).mp (G.mem_star.mp ha).1
  exact ⟨⟨a,keep⟩,mem_singleton.mp he⟩

theorem exterior_shore (small : I → Prop) {x : V} (hx : P.exterior x) (i : I)
    {e : (H₀).EdgeType} (inc : (H₀).Inc ((f) x) e) :
    e.val ∈ (G.hostClasses P Q small).shore (.inl x) i ↔
      e ∈ (H₀).boundary ((P.part i).map (f)) := by
  have off : (f) x ∉ (P.part i).map (f) := by rw [mem_map']; exact hx i
  obtain ⟨t,rfl⟩ := exterior_name G P Q hx inc
  rw [cut_other off inc,activeName_other,mem_map']
  change Sum.inl (Sum.inl t) ∈ (G.hostClasses P Q small).shore (.inl x) i ↔ _
  rw [G.hostShore_mem,and_iff_right ((activeName_inc G P Q x t).mp inc)]

theorem exterior_core (small : I → Prop) {x : V} (hx : P.exterior x) (i : I)
    {e : (H₀).EdgeType} (inc : (H₀).Inc ((f) x) e) :
    e.val ∉ (G.hostClasses P Q small).core (.inl x) i ↔
      e ∈ Odd.away (H₀) ((P.part i ∪ P.part (P.opposite i)).map (f)) ((f) x) := by
  have off : (f) x ∉ (P.part i ∪ P.part (P.opposite i)).map (f) := by
    rw [mem_map',mem_union]
    exact not_or.mpr ⟨hx i,hx (P.opposite i)⟩
  obtain ⟨t,rfl⟩ := exterior_name G P Q hx inc
  rw [away_other off inc,activeName_other,mem_map']
  change Sum.inl (Sum.inl t) ∉ (G.hostClasses P Q small).core (.inl x) i ↔ _
  rw [G.hostCore_mem,and_iff_right ((activeName_inc G P Q x t).mp inc)]

end MultiTotal.Stage
