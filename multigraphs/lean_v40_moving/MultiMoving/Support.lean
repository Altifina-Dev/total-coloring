import MultiMoving.Table
import TotalColoring.FlowLong
import TotalColoring.FlowLoadsPick

/-! No transfer can visit a second start of its own color.
The ordinary column bound applies without a contribution from
exceptional paths at any live terminal. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.StoppedWalk TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V} {e : V → Option I}
    {d h n : ℕ} {u γ L g ε ρ : ℝ}

variable {T : Table (misses G U S) n} (law : Shortcut.Mixed G R U S A B e u ρ T)

include law

theorem Mixed.columns : T.EndCap ρ := by
  intro c y
  have sub : starts G (U c) S e ⊆ misses G U S c := by
    intro x hx
    obtain ⟨hs,hm,_⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hs,hm⟩
  rw [← sum_subset sub (fun x _ hx => sum_eq_zero fun r _ =>
    (law.longRow c).off x hx y r)]
  exact (law.longRow c).col y

theorem Mixed.short_support (j : Index (misses G U S)) (a : Pick V n)
    (pos : 0 < T.law.atom j a) (none : a.2 = Option.none) :
    (∃ i, j.2.val ∈ exceptional G U S e j.1 i ∧ a.1 ∈ A i ∪ B i) ∧
    ¬(G.star (U j.1) a.1).Nonempty ∧
    ∃ b ∈ R, b ∉ (∅ : Finset E) ∧ b ∈ G.bundle j.2.val a.1 := by
  obtain ⟨y,_ | r⟩ := a
  · change 0 < T.direct j.1 j.2.val y at pos
    rw [law.shortRow] at pos
    obtain ⟨live,free,i,ex,core,fy,edge⟩ := direct_support pos
    exact ⟨⟨i,mem_filter.mpr ⟨live,free,ex⟩,core⟩,fy,edge⟩
  cases none

theorem Mixed.off (z : Zones A B S) (j : Index (misses G U S)) (a : Pick V n)
    (pos : 0 < T.law.atom j a) (none : a.2 = Option.none) : a.1 ∉ S := by
  obtain ⟨i,_,core⟩ := (law.short_support j a pos none).1
  exact fun live => z.out _ live i core

theorem Mixed.assigned (z : Zones A B S) (j : Index (misses G U S)) (a : Pick V n)
    (pos : 0 < T.law.atom j a) (none : a.2 = Option.none) (i : I) (hi : a.1 ∈ A i ∪ B i) :
    j.2.val ∈ exceptional G U S e j.1 i := by
  obtain ⟨k,assigned,core⟩ := (law.short_support j a pos none).1
  have eq : k = i := by_contra fun ne => disjoint_left.mp (z.dis k i ne) core hi
  rwa [← eq]

theorem Mixed.clean (z : Zones A B S) (j : Index (misses G U S)) (a : Pick V n)
    (pos : 0 < T.law.atom j a) : ∀ v ∈ Pick.tail a, v ∉ misses G U S j.1 := by
  obtain ⟨y,_ | r⟩ := a
  · intro v hv miss
    have eq : v = y := List.mem_singleton.mp hv
    subst v
    exact law.off z j (y,none) pos rfl (mem_filter.mp miss).1
  intro v hv miss
  obtain ⟨live,free⟩ := mem_filter.mp miss
  exact free ((law.legal j.1 j.2.val y r pos).1.covered v hv live)

end
end MultiTotal.Shortcut
