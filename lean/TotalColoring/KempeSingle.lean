import TotalColoring.KempeCountDef
import TotalColoring.KempeCounts
import TotalColoring.KempePermute
import TotalColoring.KempeBalance

/-! Balance all parts by changing one two-color component at a time.
An unmatched end in the heavier class supplies a strict decrease on
the chosen part. On any other part the paired ends cancel and the
component contains at most two unpaired ends. -/

namespace TotalColoring.Kempe

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V C : Type} {G : SimpleGraph V} (A : Classes G C)

private def toggle (a b : C) (t : V → Prop) (x : V) : Equiv.Perm C :=
  if t x then Equiv.swap a b else Equiv.refl C

private theorem fixed {a b c : C} (t : V → Prop) (x : V) (ha : c ≠ a) (hb : c ≠ b) :
    toggle a b t x c = c := by
  unfold toggle
  split
  · exact Equiv.swap_apply_of_ne_of_ne ha hb
  · rfl

theorem single_recolor (full : A.covers) (a b : C) (t : V → Prop)
    (same : ∀ {x y}, A.edge a x y ∨ A.edge b x y → (t x ↔ t y)) :
    ∃ B : Classes G C, B.covers ∧
      used B a = exchange (used A a) (used A b) t ∧
      used B b = exchange (used A b) (used A a) t ∧
      ∀ c, c ≠ a → c ≠ b → used B c = used A c := by
  have ok : Consistent A (toggle a b t) := by
    intro x y c edge
    by_cases ha : c = a
    · subst c
      simp only [toggle, same (Or.inl edge)]
    by_cases hb : c = b
    · subst c
      simp only [toggle, same (Or.inr edge)]
    rw [fixed t x ha hb, fixed t y ha hb]
  let B := recolor A (toggle a b t) ok
  have moved (c : C) (x : V) : used B c x = used A ((toggle a b t x).symm c) x := rfl
  refine ⟨B, recolor_covers A _ ok full, ?_, ?_, ?_⟩
  · funext x
    rw [moved]
    by_cases hx : t x <;> simp [toggle, exchange, hx]
  · funext x
    rw [moved]
    by_cases hx : t x <;> simp [toggle, exchange, hx]
  · intro c ha hb
    funext x
    rw [moved, show (toggle a b t x).symm c = c from
      (toggle a b t x).symm_apply_eq.mpr (fixed t x ha hb).symm]

private theorem loose_mem {parts : Finset (Finset V)} {P Q t : V → Prop}
    {H : Pairing parts P Q} {S : Finset V} {x : V} (hx : x ∈ H.loose t S) :
    x ∈ S ∧ t x ∧ ((P x ∧ ¬Q x) ∨ (Q x ∧ ¬P x)) ∧ ¬∃ y, H.R x y :=
  mem_filter.mp hx

variable [Fintype V]

theorem component_loose_le {parts : Finset (Finset V)} (a b : C)
    (H : Pairing parts (used A a) (used A b)) (c : (chains A a b H).ConnectedComponent)
    (S : Finset V) :
    (H.loose (fun x => (chains A a b H).connectedComponentMk x = c) S).card ≤ 2 := by
  refine le_trans (card_le_card ?_) (chains_ends_le A a b H c)
  intro x hx
  obtain ⟨_, hit, side, no⟩ := loose_mem hx
  refine mem_filter.mpr ⟨mem_univ _, hit, ?_, no⟩
  rcases side with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact ⟨fun _ => hb, fun _ => ha⟩
  · exact ⟨fun h => (ha h).elim, fun h => (h hb).elim⟩

/-- Decrease the higher count on S and keep all counts between
their previous extremes on each part. -/
theorem single_adjustment (full : A.covers) (parts : Finset (Finset V))
    (sep : ∀ S ∈ parts, ∀ T ∈ parts, S ≠ T → Disjoint S T)
    {S : Finset V} (hs : S ∈ parts) (a b : C) (less : count A S b < count A S a) :
    ∃ B : Classes G C, B.covers ∧
      Adjustment (fun M (i : parts) => count M i.val) A B a b ∧ count B S a < count A S a := by
  obtain ⟨H⟩ := exists_pairing parts sep (used A a) (used A b)
  obtain ⟨x, hx, ax, bx, no⟩ := H.exists_unmatched sep hs less
  let J := chains A a b H
  let c := J.connectedComponentMk x
  let t (y : V) := J.connectedComponentMk y = c
  have same {u v : V} (adj : J.Adj u v) : t u ↔ t v := by
    unfold t
    rw [SimpleGraph.ConnectedComponent.sound adj.reachable]
  have paired {u v : V} (h : H.R u v) : t u ↔ t v := same (Or.inr (Or.inr h))
  obtain ⟨B, covered, left, right, other⟩ := single_recolor A full a b t
    (fun h => same (h.imp_right Or.inl))
  have counts (i : parts) := H.counts sep i.property t paired
  have two (i : parts) : (H.loose t i.val).card ≤ 2 := component_loose_le A a b H c i.val
  refine ⟨B, covered, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i e ea eb
    dsimp only [count]
    rw [other e ea eb]
  · intro i
    dsimp only [count]
    rw [left, right]
    exact (counts i).total
  · intro i
    dsimp only [count]
    rw [left]
    exact (counts i).left
  · intro i
    dsimp only [count]
    rw [left]
    exact ⟨(counts i).loss.trans (Nat.add_le_add_left (two i) _),
      (counts i).gain.trans (Nat.add_le_add_left (two i) _)⟩
  · rw [count, left]
    exact H.decreases sep hs t paired hx ax bx no rfl

theorem exists_balanced [Fintype C] (full : A.covers) (parts : Finset (Finset V))
    (sep : ∀ S ∈ parts, ∀ T ∈ parts, S ≠ T → Disjoint S T) :
    ∃ B : Classes G C, B.covers ∧ Balanced B parts := by
  let Ω := {B : Classes G C // B.covers}
  let _ : Nonempty Ω := ⟨⟨A, full⟩⟩
  let h (z : Ω) (i : parts) := count z.val i.val
  have move (z : Ω) (i : parts) (a b : C) (gap : h z i b + 3 ≤ h z i a) :
      ∃ z', Adjustment h z z' a b ∧ h z' i a < h z i a := by
    have less : h z i b < h z i a := by omega
    obtain ⟨B, covered, step, dec⟩ :=
      single_adjustment z.val z.property parts sep i.property a b less
    exact ⟨⟨B, covered⟩, ⟨step.fixed, step.total, step.between, step.change⟩, dec⟩
  obtain ⟨z, ok⟩ := balance h move
  exact ⟨z.val, z.property, fun S hs => ok ⟨S, hs⟩⟩

end
end TotalColoring.Kempe
