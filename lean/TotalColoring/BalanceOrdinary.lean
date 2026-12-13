import TotalColoring.BalancePhysical
import TotalColoring.BalanceGrouping

/-! Section 6. A color on the stripped graph may cover an original
vertex in an ordinary core by a virtual edge. Count the original
incidences directly and cancel the two ends of each virtual edge. -/

namespace TotalColoring

open Finset Round
open scoped Classical
noncomputable section

namespace Oriented.System.Classes

variable {V C : Type} {F : SimpleGraph V} (B : Classes F C) (c : C)

def colorGraph : SimpleGraph V where
  Adj := B.edge c
  symm.symm _ _ e := B.symm e
  loopless.irrefl _ e := (B.sub e).ne rfl

theorem colorGraph_thin : Thin (B.colorGraph c) :=
  fun _ _ _ e f => B.unique e f

theorem colorGraph_sub : B.colorGraph c ≤ F := fun _ _ e => B.sub e

end Oriented.System.Classes

namespace Host.Parts

variable {V I C : Type} (P : Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype V] {L γ s : ℝ} {d r : ℕ} {F : SimpleGraph (P.Vertex G L d)}
    (B : Oriented.System.Classes F C)

theorem boundaryCount_eq (c : C) (i : I) :
    P.boundaryCount G (B.colorGraph c) i =
      (((P.part i).filter fun x => ∃ y : V, B.edge c (.inl x) (.inl y)).card : ℝ) := by
  rw [boundaryCount, ← sum_boole]
  apply sum_congr rfl
  intro x _
  by_cases hit : ∃ y : V, B.edge c (.inl x) (.inl y)
  · rw [ite_eq_left hit]
    obtain ⟨y, hy⟩ := hit
    rw [sum_eq_single y]
    · exact ite_eq_left hy
    · intro z _ ne
      exact ite_eq_right fun hz => ne (Sum.inl.inj (B.unique hz hy))
    · exact fun miss => (miss (mem_univ _)).elim
  · rw [ite_eq_right hit]
    exact sum_eq_zero fun y _ => ite_eq_right (not_exists.mp hit y)

theorem count_of_original (c : C) (i : I)
    (faithful : ∀ x ∈ P.part i, ∀ y, B.edge c (.inl x) y → ∃ z : V, y = .inl z) :
    B.count c (P.originalPart G L d i) = P.boundaryCount G (B.colorGraph c) i := by
  rw [P.boundaryCount_eq G B, Oriented.System.Classes.count, originalPart, filter_map, card_map]
  apply congrArg (Nat.cast : ℕ → ℝ)
  apply congrArg Finset.card
  apply filter_congr
  intro x hx
  change ¬ B.free c (.inl x) ↔ _
  constructor
  · intro hit
    obtain ⟨y, e⟩ := not_forall.mp hit
    obtain ⟨z, rfl⟩ := faithful x hx y (not_not.mp e)
    exact ⟨z, not_not.mp e⟩
  · rintro ⟨y, e⟩ free
    exact free (.inl y) e

namespace Classes

variable [Fintype I] {P G} {R : P.Rows G L d}
    {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    {T : Finset (Finset (P.Vertex G L d))} {J : Fin r → SimpleGraph (P.Vertex G L d)}
    (h : P.Classes G R Q T J γ s)
    (B : Oriented.System.Classes (selected (fun c => P.strip G L d (J c))) C)

include h

theorem physical_sub : selected (fun c => P.strip G L d (J c)) ≤ P.host G R := by
  rintro x y ⟨c, e⟩
  exact h.strip_host c e

theorem side_identity (reg : G.IsRegularOfDegree d) (ready : Ready L d) (bounds : P.Bounds G d L)
    (c : C) (i : I) :
    P.boundaryCount G (B.colorGraph c) i + P.portCount G (B.colorGraph c) i =
      (P.offset G d i : ℝ) - ((P.longSet G L d i).filter (B.free c)).card +
      ((P.shortSet G L d i).filter (B.free c)).card := by
  have sub := (B.colorGraph_sub c).trans h.physical_sub
  have pure (z) (hz : z ∈ P.shortSet G L d i) :
      (B.colorGraph c).neighborFinset z ⊆ P.longSet G L d i := by
    intro y hy
    exact P.host_pure G R i z hz (((P.host G R).mem_neighborFinset z y).mpr
      (sub (((B.colorGraph c).mem_neighborFinset z y).mp hy)))
  have eq := Stages.outside_sum (fun _ : Fin 1 => B.colorGraph c)
    (fun _ => B.colorGraph_thin c) _ _ (fun _ => pure)
  rw [requests_eq, requests_eq] at eq
  have sides := (P.size_sides G reg ready bounds i).2.2.2
  have split := P.outside_eq G R (B.colorGraph c) (fun _ _ e => .inl (sub e)) i
  simp only [univ_unique, sum_singleton, Nat.cast_one, one_mul, split, ← sides,
    Nat.cast_add, add_sub_cancel_left] at eq
  exact eq

theorem ordinary_count (reg : G.IsRegularOfDegree d) (ready : Ready L d) (bounds : P.Bounds G d L)
    (c : C) (i : I) :
    P.boundaryCount G (B.colorGraph c) i ≤
      (P.offset G d i : ℝ) + ((P.shortSet G L d i).filter (B.free c)).card := by
  linarith only [h.side_identity B reg ready bounds c i, P.portCount_nonneg G (B.colorGraph c) i,
    Nat.cast_nonneg (α := ℝ) ((P.longSet G L d i).filter (B.free c)).card]

end Classes
end Host.Parts
end
end TotalColoring
