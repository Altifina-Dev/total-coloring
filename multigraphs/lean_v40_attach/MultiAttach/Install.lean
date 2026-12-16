import MultiAttach.Join
import MultiAttach.Model
import MultiOdd.Shape

/-! Local degree sums, layers and boundary counts suffice to prove
the group conditions in the single graph with all ends attached. -/

namespace MultiTotal.Attach

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} {C F : I → Type}
    (G : Graph V E) (loc : V → Option (Σ i, C i)) (sep : Separate G loc)
    (H : ∀ i, Graph (C i) (F i))

variable [Fintype V] [Fintype E] [Fintype I] [∀ i, Fintype (C i)] [∀ i, Fintype (F i)]

local notation "A" => assemble G loc sep H
local notation "B" => block V C
local notation "u" => node V C

variable {p b z τ : ℕ} {θ : ℝ} (i : I) {D : Type} [Fintype D]
    {y : C i} {f : D ↪ C i} {g : D → ℕ}

theorem install (h : Base (H i) p (G.boundary (part loc i)).card (load G loc i)
    θ y f g b z τ) :
    Odd.Installed (A) p θ ((B) i) ((u) i y) (f.trans ((u) i)) g b z τ := by
  refine ⟨?_,?_,?_,closed G loc sep H i y h.zero,?_,?_,?_,h.budget,h.total⟩
  · rw [block,h.group,map_insert,map_map]
    ext v
    simp only [mem_insert]
  · intro hx
    obtain ⟨a,ha,eq⟩ := mem_map.mp hx
    exact h.distinct (mem_map.mpr ⟨a,ha,((u) i).injective eq⟩)
  · rw [degree_node,h.zero,zero_add,h.degree]
  · intro x
    change (p:ℝ) - (A).deg ((u) i (f x)) = g x
    rw [degree_node,sub_eq_iff_eq_add',← Nat.cast_add]
    exact congrArg (Nat.cast : ℕ → ℝ) (h.reps x).symm
  · intro x
    exact (Nat.cast_le.mpr (outward G loc sep H i (f x))).trans (h.low x)
  · rw [boundary]
    exact h.enough

theorem shape (h : Model (H i) p (G.boundary (part loc i)).card (load G loc i) θ) :
    Odd.Shape (A) p θ ((B) i) := by
  cases h with
  | point x eq low =>
    refine .point ((u) i x) ?_ ?_
    · rw [block,eq,map_singleton]
    · rw [degree_node]
      exact low
  | ordinary base bins big size cross =>
    exact .ordinary (install G loc sep H i base) bins big size
      (fun a b ne => (cross a b ne).trans (bundle_node G loc sep H i _ _))
  | paired base sides bins bins' bigA bigB size left right cross =>
    exact .paired (install G loc sep H i base) sides bins bins' bigA bigB size left right
      (fun a b => (cross a b).trans (bundle_node G loc sep H i _ _))

theorem degree (pos : 1 ≤ p) (old : ∀ x ∈ stays loc, G.deg x + 1 ≤ p)
    (localData : ∀ j, Model (H j) p (G.boundary (part loc j)).card (load G loc j) θ)
    (v : V ⊕ Σ i, C i) : (A).deg v + 1 ≤ p := by
  rcases v with x | ⟨j,x⟩
  · rw [degree_left]
    split
    · exact old _ ((mem_stays loc).mpr (by assumption))
    · exact pos
  · change (A).deg ((u) j x) + 1 ≤ p
    rw [degree_node]
    exact (localData j).bound pos x

end
end MultiTotal.Attach
