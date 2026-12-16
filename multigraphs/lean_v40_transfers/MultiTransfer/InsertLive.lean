import MultiTransfer.Insert
import TotalColoring.FlowFree

/-! Every jump meeting the live set has an actual name. Thus the
only uncovered live vertices of a used track are its long-path
terminals. The separate single-edge transfers cover their starts. -/

namespace MultiTotal.Walk

open Finset TotalColoring.Flow

variable {V E C : Type} [Fintype V] [Fintype C] {M : C → Finset V} {n : ℕ}

theorem ends_used (S : Finset V) (x : Index M → Pick V n) (c : C) :
    ends S x c ⊆ used x c := by
  intro v hv
  obtain ⟨i, hi, rfl, _⟩ := ends_cover S x c v hv
  exact (mem_used x _ _).mpr ⟨i, hi, Pick.end_mem _ _⟩

variable [DecidableEq V] [Fintype E] [DecidableEq E] {S : Finset V}
    {near : V → V → Prop} (G : Graph V E) (R F : Finset E)
    (u : ℝ) (K : Matrix V V ℝ) (x : Index M → Pick V n)
    (simple : ∀ i, (track x i).Nodup)
    (safe : ∀ i j, i ≠ j → ¬conflict S near i (x i) j (x j))
    (actual : ∀ i a b, moves x i a b → a ∈ S → (pick G R F u K a b).isSome)

include simple safe actual

theorem inserted_filled (c : C) (v : V) (hv : v ∈ S) (seen : v ∈ used x c) :
    (G.star (inserted G R F u K x c) v).Nonempty ↔ v ∉ ends S x c := by
  constructor
  · intro nonempty term
    obtain ⟨i, rfl, rfl, long⟩ := ends_cover S x c v term
    exact inserted_end_free G R F u K x simple safe i long nonempty
  · intro off
    obtain ⟨i, rfl, hit⟩ := (mem_used x c v).mp seen
    have away : ¬((x i).2.isSome ∧ v = (x i).1) :=
      fun last => off (reaches (x := x) hv i last.2.symm last.1)
    obtain ⟨w, step⟩ := (Pick.jump_iff (simple i) hit).mpr away
    exact (inserted_move G R F u K x simple safe step).mpr (actual i v w step hv)

theorem inserted_misses {U : C → Finset E}
    (data : SwitchData G U (used x) (inserted G R F u K x))
    (starts : ∀ c, ∀ v ∈ S, ¬(G.star (U c) v).Nonempty → v ∈ M c)
    (c : C) (v : V) (hv : v ∈ S) :
    ¬(G.star (switched G U (used x) (inserted G R F u K x) c) v).Nonempty ↔
      v ∈ ends S x c := by
  apply data.misses S (ends S x) (inserted_filled G R F u K x simple safe actual)
    (ends_used S x) _ c v hv
  intro j w live miss
  exact (mem_used x j w).mpr ⟨⟨j, w, starts j w live miss⟩, rfl, List.mem_cons_self⟩

end MultiTotal.Walk
