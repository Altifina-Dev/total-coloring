import TotalColoring.KempeKeep
import TotalColoring.KempeSlots
import TotalColoring.DivideScheme

/-! A state includes the actual edge coloring and both missing colors
at every waiting vertex. Refinement holds slot by slot, including at a
vertex which was missing both colors of a pair. -/

namespace TotalColoring.Kempe

open Finset Oriented.System
open scoped Classical
noncomputable section

structure Stage {V W : Type} (G : SimpleGraph V) (C : Type)
    (parts : Finset (Finset V)) (e : W → V) where
  A : Classes G C
  full : A.covers
  bal : Balanced A parts
  slots : Slots A e

namespace Stage

variable {V C W I T : Type} {G : SimpleGraph V} {parts : Finset (Finset V)} {e : W → V}
    (z : Stage G C parts e)
    (sep : ∀ S ∈ parts, ∀ T ∈ parts, S ≠ T → Disjoint S T)
    {pair : C ≃ I × Bool} (H : Pairs z.A parts pair) (f : H.Signal → Bool)

def turn (sep : ∀ S ∈ parts, ∀ T ∈ parts, S ≠ T → Disjoint S T)
    (H : Pairs z.A parts pair) (f : H.Signal → Bool) : Stage G C parts e where
  A := H.altered f
  full := recolor_covers z.A _ (H.compatible f) z.full
  bal := H.balanced f sep z.bal
  slots := z.slots.move _ (H.compatible f)

theorem turn_color (x : W × Fin 2) :
    pair ((z.turn sep H f).slots.color x) =
      ((pair (z.slots.color x)).1, flipBy (pair (z.slots.color x)).2
        (f (H.signal (pair (z.slots.color x)).1 (e x.1)))) :=
  action_apply pair (H.choice f) (e x.1) (z.slots.color x)

def address (addr : ℕ → C → T) (state : ℕ × Stage G C parts e) (x : W × Fin 2) :=
  addr state.1 (state.2.slots.color x)

theorem refines (addr : ℕ → C → T) (i : ℕ)
    (keep : ∀ c d, (pair c).1 = (pair d).1 → addr i c = addr i d)
    (step : ∀ c d, addr (i + 1) c = addr (i + 1) d →
      addr i c = addr i d ∧ (pair c).2 = (pair d).2) :
    Divide.Refines (address addr (i,z)) (address addr (i + 1, z.turn sep H f))
      (fun x => flipBy (pair (z.slots.color x)).2
        (f (H.signal (pair (z.slots.color x)).1 (e x.1)))) := by
  intro x y heq
  obtain ⟨eq, bit⟩ := step ((z.turn sep H f).slots.color x)
    ((z.turn sep H f).slots.color y) heq
  have same (u) : addr i ((z.turn sep H f).slots.color u) = addr i (z.slots.color u) :=
    keep _ _ (by rw [z.turn_color])
  rw [z.turn_color, z.turn_color] at bit
  exact ⟨(same x).symm.trans (eq.trans (same y)), bit⟩

end Stage
end
end TotalColoring.Kempe
