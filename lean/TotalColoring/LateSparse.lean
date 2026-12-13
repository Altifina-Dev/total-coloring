import TotalColoring.LateChoice
import TotalColoring.LateDegree

/-! If the conflicts among the two labeled slots form a matching,
each missing color conflicts with at most one neighboring vertex. -/

namespace TotalColoring.LateChoice

open Finset Oriented.System
open scoped Classical

variable {V Z C : Type} (J : SimpleGraph V) (Y : Finset V)
    {G : SimpleGraph Z} (A : Classes G C) (e : V → Z)

theorem sparse_of_slots (color : ↥Y × Fin 2 → C)
    (slots : ∀ x : Y, ∀ c, A.free c (e x.val) → ∃ i, color (x, i) = c)
    (sparse : ∀ s, (univ.filter (conflict J Y color s)).card ≤ 1) :
    ∀ x ∈ Y, ∀ c, A.free c (e x) →
      (Y.filter fun y => J.Adj x y ∧ A.free c (e y)).card ≤ 1 := by
  intro x hx c hc
  obtain ⟨i, hi⟩ := slots ⟨x, hx⟩ c hc
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨mu, au, fu⟩ := mem_filter.mp hu
  obtain ⟨mv, av, fv⟩ := mem_filter.mp hv
  obtain ⟨a, ha⟩ := slots ⟨u, mu⟩ c fu
  obtain ⟨b, hb⟩ := slots ⟨v, mv⟩ c fv
  have eq := card_le_one.mp (sparse (⟨x, hx⟩, i))
    (⟨u, mu⟩, a) (mem_filter.mpr ⟨mem_univ _, au, hi.trans ha.symm⟩)
    (⟨v, mv⟩, b) (mem_filter.mpr ⟨mem_univ _, av, hi.trans hb.symm⟩)
  exact congrArg (fun t : ↥Y × Fin 2 => t.1.val) eq

end TotalColoring.LateChoice
