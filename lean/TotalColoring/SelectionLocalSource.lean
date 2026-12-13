import TotalColoring.SelectionLocal

/-!
# Disjoint families of coordinates

A deterministic set of coordinates is exchanged between two copies
of the product law. This proves independence from any joint condition
on the remaining coordinates, including simultaneous avoidance of
an arbitrary family of events.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {I P A : Type*}

def Depends (U : Finset P) (E : (P → A) → Prop) : Prop :=
  ∀ x y, (∀ p ∈ U, x p = y p) → (E x ↔ E y)

namespace Source

variable [Fintype P] [DecidableEq P] [Fintype A] (D : Source P A)

/-- Use a zero-radius exchange with all coordinates open. -/
private def full : Schedule P A where
  adj _ := ∅
  symm _ _ h := (notMem_empty _ h).elim
  opened _ _ := True
  trial _ _ _ := False
  coin _ _ _ := False
  success _ _ _ _ := trivial
  available _ _ _ := True
  local_rule _ _ _ _ _ _ := Iff.rfl

omit [Fintype P] [DecidableEq P] [Fintype A] in
private theorem full_near (z : Copies P A) (U : Finset P) (p : P) :
    (full : Schedule P A).near (full.either z) 0 U p ↔ p ∈ U := by
  constructor
  · rintro ⟨q, hq, h⟩
    cases h with
    | here _ => exact hq
  · exact fun hp => ⟨p, hp, .here (.inl trivial)⟩

theorem independent {U V : Finset P} {E F : (P → A) → Prop}
    (hE : Depends U E) (hF : Depends V F) (hd : Disjoint U V) :
    D.law.prob (fun x => E x ∧ F x) = D.law.prob E * D.law.prob F := by
  classical
  let G (z : Copies P A) := E z.1 ∧ F z.1
  have he : D.law.prob (fun x => E x ∧ F x) = D.copies.prob G :=
    (D.law.tensor_first D.law _).symm
  rw [he, D.exchange_prob full 0 U G]
  apply Law.tensor_event
  intro x y
  apply and_congr
  · apply hE
    intro p hp
    simp [Schedule.exchange, full_near, hp]
  · apply hF
    intro p hp
    have hu := disjoint_right.mp hd hp
    simp [Schedule.exchange, full_near, hu]

theorem independent_avoids (U : I → Finset P) (E : I → (P → A) → Prop)
    (locality : ∀ i, Depends (U i) (E i)) (i : I) (S : Finset I)
    (hd : ∀ j ∈ S, Disjoint (U i) (U j)) :
    D.law.prob (fun x => E i x ∧ avoids E S x) =
      D.law.prob (E i) * D.law.prob (avoids E S) := by
  refine D.independent (V := S.biUnion U) (locality i) ?_ ?_
  · intro x y h
    exact forall_congr' fun j => forall_congr' fun hj =>
      not_congr (locality j x y (fun p hp => h p (mem_biUnion.mpr ⟨j, hj, hp⟩)))
  · refine disjoint_left.mpr ?_
    intro p hp hv
    obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hv
    exact disjoint_left.mp (hd j hj) hp hpj

variable [DecidableEq I]

def dependencies (all : Finset I) (U : I → Finset P) (i : I) :=
  (all.erase i).filter (fun j => ¬ Disjoint (U i) (U j))

/-- The probability and dependency bounds here are finite inequalities,
with no asymptotic or independence assumptions left implicit. -/
theorem simultaneous (all : Finset I) (U : I → Finset P) (E : I → (P → A) → Prop)
    (locality : ∀ i, Depends (U i) (E i)) (d : ℕ) {w : ℝ} (hw : 0 ≤ w) (hw' : w < 1)
    (degree : ∀ i ∈ all, (dependencies all U i).card ≤ d)
    (tail : ∀ i ∈ all, D.law.prob (E i) ≤ w * (1 - w) ^ d) :
    ∃ x : P → A, 0 < D.law.mass x ∧ ∀ i ∈ all, ¬E i x := by
  suffices ∃ x ∈ D.law.outcomes, 0 < D.law.mass x ∧ avoids E all x by
    obtain ⟨x, _, hpos, hx⟩ := this
    exact ⟨x, hpos, hx⟩
  refine D.law.local_lemma E all (dependencies all U) (fun _ => w)
    (fun _ _ => ⟨hw, hw'⟩) ?_ ?_
  · intro i hi K sub _
    rw [prod_const]
    exact (tail i hi).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (sub_nonneg.mpr hw'.le) (sub_le_self _ hw)
        ((card_le_card sub).trans (degree i hi))) hw)
  · intro i _ S sub out hd
    refine (D.independent_avoids U E locality i S ?_).le
    intro j hj
    by_contra h
    exact disjoint_left.mp hd hj (mem_filter.mpr
      ⟨mem_erase.mpr ⟨fun he => out (he ▸ hj), sub hj⟩, h⟩)

end Source

end

end TotalColoring.Selection
