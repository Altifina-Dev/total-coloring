import TotalColoring.KempePairs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A toggle constant across each pair exchanges the two cover counts
there. Only toggled unpaired ends contribute to the change in a part,
and all unpaired ends in that part are of the same kind. -/

namespace TotalColoring.Kempe

open Finset
open scoped Classical
noncomputable section

variable {V : Type*}

def exchange (P Q t : V → Prop) (x : V) := if t x then Q x else P x

namespace Pairing

variable {parts : Finset (Finset V)} {P Q : V → Prop} (H : Pairing parts P Q)

def unmatched (S : Finset V) := S.filter fun x => P x ∧ ¬Q x ∧ ¬∃ y, H.R x y

def loose (t : V → Prop) (S : Finset V) :=
  S.filter fun x => t x ∧ ((P x ∧ ¬Q x) ∨ (Q x ∧ ¬P x)) ∧ ¬∃ y, H.R x y

private def paired (t : V → Prop) (S : Finset V) :=
  S.filter fun x => P x ∧ ¬Q x ∧ t x ∧ ∃ y, H.R x y

private theorem indicator (T : Finset V) (p : V → Prop) [DecidablePred p] :
    (T.filter p).card = ∑ x ∈ T, if p x then 1 else 0 := by
  simp only [sum_boole, Nat.cast_id]

private theorem balance (S : Finset V) (t : V → Prop) :
    (S.filter (exchange P Q t)).card + ((H.unmatched S).filter t).card + (H.paired t S).card =
      (S.filter P).card + ((H.swap.unmatched S).filter t).card + (H.swap.paired t S).card := by
  simp only [unmatched, paired, filter_filter, indicator, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases a : P x <;> by_cases b : Q x <;> by_cases c : t x <;> by_cases d : ∃ y, H.R x y <;>
    simp [exchange, swap, a, b, c, d]

private theorem one_side {S : Finset V} (hs : S ∈ parts) :
    (H.unmatched S).card = 0 ∨ (H.swap.unmatched S).card = 0 := by
  rcases H.full S hs with left | right
  · refine Or.inl (card_eq_zero.mpr (eq_empty_of_forall_notMem ?_))
    intro x hx
    obtain ⟨hx, px, qx, no⟩ := mem_filter.mp hx
    exact no (left x hx px qx)
  · refine Or.inr (card_eq_zero.mpr (eq_empty_of_forall_notMem ?_))
    intro x hx
    obtain ⟨hx, qx, px, no⟩ := mem_filter.mp hx
    exact no (right x hx qx px)

variable (sep : ∀ S ∈ parts, ∀ T ∈ parts, S ≠ T → Disjoint S T)
    {S : Finset V} (hs : S ∈ parts)

include sep hs

private theorem paired_le (t : V → Prop) (same : ∀ {x y}, H.R x y → (t x ↔ t y)) :
    (H.paired t S).card ≤ (H.swap.paired t S).card := by
  let f (x : V) := if h : ∃ y, H.R x y then h.choose else x
  have link (x : V) (hx : x ∈ H.paired t S) : H.R x (f x) := by
    have e : ∃ y, H.R x y := (mem_filter.mp hx).2.2.2.2
    simpa [f, e] using e.choose_spec
  apply card_le_card_of_injOn f
  · intro x hx
    have h := link x hx
    obtain ⟨inS, _, qx, tx, _⟩ := mem_filter.mp hx
    have opp := (H.opposite h).resolve_right (fun k => qx k.1.1)
    exact mem_filter.mpr ⟨H.partner_mem sep hs inS h, opp.2.1, opp.2.2,
      (same h).mp tx, x, H.symm h⟩
  · intro x hx y hy eq
    exact H.unique (H.symm (link x hx)) (eq.symm ▸ H.symm (link y hy))

theorem difference (t : V → Prop) (same : ∀ {x y}, H.R x y → (t x ↔ t y)) :
    (S.filter (exchange P Q t)).card + ((H.unmatched S).filter t).card =
      (S.filter P).card + ((H.swap.unmatched S).filter t).card := by
  have eq := H.balance S t
  rw [le_antisymm (H.paired_le sep hs t same) (H.swap.paired_le sep hs t same)] at eq
  exact Nat.add_right_cancel eq

private theorem original :
    (S.filter Q).card + (H.unmatched S).card = (S.filter P).card + (H.swap.unmatched S).card := by
  have eq : exchange P Q (fun _ => True) = Q := by funext x; simp [exchange]
  simpa [eq] using H.difference sep hs (fun _ => True) (fun _ => Iff.rfl)

include H in
theorem exists_unmatched (less : (S.filter Q).card < (S.filter P).card) :
    ∃ x ∈ S, P x ∧ ¬Q x ∧ ¬∃ y, H.R x y := by
  have eq := H.original sep hs
  have pos : 0 < (H.unmatched S).card := by omega
  obtain ⟨x, hx⟩ := card_pos.mp pos
  exact ⟨x, mem_filter.mp hx⟩

theorem decreases (t : V → Prop) (same : ∀ {x y}, H.R x y → (t x ↔ t y))
    {x : V} (hx : x ∈ S) (px : P x) (qx : ¬Q x) (unpaired : ¬∃ y, H.R x y) (tx : t x) :
    (S.filter (exchange P Q t)).card < (S.filter P).card := by
  have pos : 0 < ((H.unmatched S).filter t).card :=
    card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_filter.mpr ⟨hx, px, qx, unpaired⟩, tx⟩⟩
  have eq := H.difference sep hs t same
  have side := H.one_side hs
  have left := card_filter_le (H.unmatched S) t
  have right := card_filter_le (H.swap.unmatched S) t
  omega

structure Counts (S : Finset V) (t : V → Prop) : Prop where
  total : (S.filter (exchange P Q t)).card + (S.filter (exchange Q P t)).card =
    (S.filter P).card + (S.filter Q).card
  left : min (S.filter P).card (S.filter Q).card ≤ (S.filter (exchange P Q t)).card ∧
    (S.filter (exchange P Q t)).card ≤ max (S.filter P).card (S.filter Q).card
  right : min (S.filter P).card (S.filter Q).card ≤ (S.filter (exchange Q P t)).card ∧
    (S.filter (exchange Q P t)).card ≤ max (S.filter P).card (S.filter Q).card
  loss : (S.filter P).card ≤ (S.filter (exchange P Q t)).card + (H.loose t S).card
  gain : (S.filter (exchange P Q t)).card ≤ (S.filter P).card + (H.loose t S).card

theorem counts (t : V → Prop) (same : ∀ {x y}, H.R x y → (t x ↔ t y)) :
    H.Counts S t := by
  have eq := H.original sep hs
  have side := H.one_side hs
  have left := H.difference sep hs t same
  have right : (S.filter (exchange Q P t)).card + ((H.swap.unmatched S).filter t).card =
      (S.filter Q).card + ((H.unmatched S).filter t).card := H.swap.difference sep hs t same
  have ul := card_filter_le (H.unmatched S) t
  have ur := card_filter_le (H.swap.unmatched S) t
  have pl : ((H.unmatched S).filter t).card ≤ (H.loose t S).card := by
    apply card_le_card
    intro x h
    obtain ⟨hit, tx⟩ := mem_filter.mp h
    obtain ⟨hx, px, qx, no⟩ := mem_filter.mp hit
    exact mem_filter.mpr ⟨hx, tx, Or.inl ⟨px, qx⟩, no⟩
  have pr : ((H.swap.unmatched S).filter t).card ≤ (H.loose t S).card := by
    apply card_le_card
    intro x h
    obtain ⟨hit, tx⟩ := mem_filter.mp h
    obtain ⟨hx, qx, px, no⟩ := mem_filter.mp hit
    exact mem_filter.mpr ⟨hx, tx, Or.inr ⟨qx, px⟩, no⟩
  constructor <;> omega

end Pairing
end
end TotalColoring.Kempe
