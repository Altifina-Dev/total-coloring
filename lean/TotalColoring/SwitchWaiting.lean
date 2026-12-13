import TotalColoring.SwitchEnds

/-! A physical vertex remains in the waiting set whenever no retained
path has that real endpoint. This comparison also holds after mapping
the original vertex set into the path system. -/

namespace TotalColoring.Oriented.System

open Finset Selection

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)
    (T : (D.menu h).Parameters R) (K : Trial V C n → Run (Trial V C n) R → Prop)
    (z : Run (Trial V C n) R)

theorem covered_iff {x : V} (hx : x ∈ S) :
    (D.processData h T).covered K (.inl x) z ↔ ∃ p, K p z ∧ RealEnd S p x := by
  constructor
  · rintro ⟨p, hp, hk⟩
    refine ⟨p, hk, hx, ?_⟩
    have e : Sum.inl x ∈ ({first p, last S p} : Finset (Site V C n)) :=
      (mem_filter.mp hp).2
    rw [mem_insert, mem_singleton] at e
    rcases e with a | b
    · exact Or.inl (Sum.inl.inj a)
    · unfold last at b
      split at b
      · exact Or.inr (Sum.inl.inj b)
      · exact (Sum.inl_ne_inr b).elim
  · rintro ⟨p, hk, he⟩
    exact ⟨p, mem_filter.mpr ⟨mem_univ _, (D.realEnd_mem h T he).1⟩, hk⟩

theorem covered_embed_iff {x : Z} (hx : j x ∈ S) :
    (D.processData h T).covered K (.inl (j x)) z ↔ ∃ p, K p z ∧ RealEnd S p (j x) :=
  D.covered_iff h T K z hx

theorem le_waiting_map {U : Type} (e : U ↪ V) (Y : Finset U) (hY : ∀ x ∈ Y, e x ∈ S)
    (u : U → Prop) [DecidablePred u]
    (miss : ∀ p x, x ∈ Y → K p z → RealEnd S p (e x) → ¬u x) :
    (Y.filter u).card ≤
      (D.processData h T).waiting K (Y.map (e.trans (embed V C (Route V n)))) z := by
  classical
  rw [VacancyData.waiting, filter_map, card_map]
  apply card_le_card
  intro x hx
  obtain ⟨hy, hu⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hy, ?_⟩
  intro covered
  obtain ⟨p, hp, he⟩ := (D.covered_iff h T K z (hY x hy)).mp covered
  exact miss p x hy hp he hu

theorem le_waiting (Y : Finset V) (hY : Y ⊆ S) (u : V → Prop) [DecidablePred u]
    (miss : ∀ p x, K p z → RealEnd S p x → ¬u x) :
    (Y.filter u).card ≤ (D.processData h T).waiting K (Y.map (embed V C (Route V n))) z :=
  D.le_waiting_map h T K z (Function.Embedding.refl V) Y (fun _ hx => hY hx) u
    (fun p x _ => miss p x)

theorem le_waiting_embed (Y : Finset Z) (hY : ∀ x ∈ Y, j x ∈ S)
    (u : Z → Prop) [DecidablePred u] (miss : ∀ p x, K p z → RealEnd S p (j x) → ¬u x) :
    (Y.filter u).card ≤
      (D.processData h T).waiting K (Y.map (j.trans (embed V C (Route V n)))) z :=
  D.le_waiting_map h T K z j Y hY u (fun p x _ => miss p x)

theorem le_waiting_embed_map (Y : Finset Z) (hY : ∀ x ∈ Y, j x ∈ S)
    (u : Z → Prop) [DecidablePred u] (miss : ∀ p x, K p z → RealEnd S p (j x) → ¬u x) :
    (Y.filter u).card ≤
      (D.processData h T).waiting K ((Y.map j).map (embed V C (Route V n))) z := by
  rw [map_map]
  exact D.le_waiting_embed h T K z Y hY u miss

end TotalColoring.Oriented.System
