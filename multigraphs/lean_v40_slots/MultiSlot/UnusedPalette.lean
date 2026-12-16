import MultiSlot.UnusedSupport
import MultiTotalNext.PadParts

/-! A palette omits the incident boundary colors, the vertex color
and the unused color. At a core vertex its size is exactly the
number of retained edge names there. -/

namespace MultiTotal.Slots

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E C I : Type} [Fintype C] [DecidableEq C] {G : Graph V E}

def palette (A : G.Painting C) (v u : V → C) (x : V) : Finset C :=
  univ.filter fun c => ¬A.hit c x ∧ v x ≠ c ∧ u x ≠ c

@[simp] theorem mem_palette (A : G.Painting C) (v u : V → C) {x : V} {c : C} :
    c ∈ palette A v u x ↔ ¬A.hit c x ∧ v x ≠ c ∧ u x ≠ c :=
  mem_filter.trans (and_iff_right (mem_univ c))

theorem support_palette (A : G.Painting C) (S : Finset V) (v u : V → C)
    (free : ∀ x ∈ S, ¬A.hit (v x) x)
    (valid : ∀ x ∈ S, ¬A.hit (u x) x ∧ v x ≠ u x) (c : C) :
    (S.filter fun x => c ∈ palette A v u x).card =
      S.card - (A.coverage S c + (S.filter fun x => v x = c).card +
        (S.filter fun x => u x = c).card) := by
  rw [← support_eq A S v u free valid c]
  exact congrArg Finset.card (filter_congr fun _ _ => mem_palette A v u)

theorem palette_size [Fintype E] {d : ℕ} (G : Graph V E) (P : Parts I V)
    (A : (G.spanning (G.keptEdges P)).Painting C)
    (reg : ∀ x, G.deg x = d) (card : Fintype.card C = d+2)
    (v u : V → C) (i : I) (x : V) (hx : x ∈ P.part i)
    (free : ¬A.hit (v x) x) (valid : ¬A.hit (u x) x ∧ v x ≠ u x) :
    (palette A v u x).card = (G.star (G.retainedPart P i) x).card ∧
      Fintype.card C - (palette A v u x).card = (G.star (G.keptEdges P) x).card + 2 := by
  let used := univ.filter fun c => A.hit c x
  have off : v x ∉ used := fun h => free (mem_filter.mp h).2
  have spare : u x ∉ insert (v x) used := by
    intro h
    rcases mem_insert.mp h with eq | hit
    · exact valid.2 eq.symm
    · exact valid.1 (mem_filter.mp hit).2
  have eq : (palette A v u x)ᶜ = insert (u x) (insert (v x) used) := by
    ext c
    simp only [mem_compl,mem_palette,mem_insert,used,mem_filter,mem_univ,true_and,ne_eq]
    grind
  have pay := card_compl (palette A v u x)
  rw [eq,card_insert_of_notMem spare,card_insert_of_notMem off] at pay
  unfold used at pay
  rw [A.hit_card,G.spanning_deg] at pay
  have split := (G.kept_degree P hx).trans (reg x)
  omega

end
end MultiTotal.Slots
