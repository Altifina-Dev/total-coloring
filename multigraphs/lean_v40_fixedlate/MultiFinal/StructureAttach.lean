import MultiFinal.Structure
import MultiAttach.Join
import MultiAttach.Supply

/-! The auxiliary cut parameter in the old local model is immaterial
to the internal estimates. It may be set to p in the two availability
lemmas, regardless of the actual boundary in the assembled graph. -/

namespace MultiTotal.FinalStep

open Finset MultiTotal.Attach
open scoped Classical
noncomputable section

variable {V E I : Type} {C F : I → Type}
    (G : Graph V E) (loc : V → Option (Σ i, C i)) (sep : Separate G loc)
    (H : ∀ i, Graph (C i) (F i))

variable [Fintype V] [Fintype E] [Fintype I] [∀ i, Fintype (C i)] [∀ i, Fintype (F i)]

local notation "A" => assemble G loc sep H
local notation "B" => block V C
local notation "u" => node V C

variable {p b z τ cut : ℕ} {θ : ℝ} (i : I) {D : Type} [Fintype D]
    {y : C i} {f : D ↪ C i} {g : D → ℕ}

theorem install (h : Base (H i) p cut (load G loc i) θ y f g b z τ) :
    Installed (A) p θ ((B) i) ((u) i y) (f.trans ((u) i)) g b z τ := by
  refine ⟨?_,?_,?_,closed G loc sep H i y h.zero,?_,?_,h.budget,h.total⟩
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

theorem shape (big : 2 ≤ Fintype.card (C i))
    (h : Model (H i) p cut (load G loc i) θ) :
    Shape (A) p θ ((B) i) := by
  cases h with
  | point x eq low =>
    have size := congrArg Finset.card eq
    rw [card_univ,card_singleton] at size
    omega
  | ordinary base bins many size cross =>
    exact .ordinary (install G loc sep H i base) bins many size
      (fun a b ne => (cross a b ne).trans (bundle_node G loc sep H i _ _))
  | paired base sides bins bins' bigA bigB size left right cross =>
    exact .paired (install G loc sep H i base) sides bins bins' bigA bigB size left right
      (fun a b => (cross a b).trans (bundle_node G loc sep H i _ _))

theorem assembled_degree (pos : 1 ≤ p) (old : ∀ x ∈ stays loc, G.deg x + 1 ≤ p)
    {cuts : I → ℕ} (localData : ∀ j, Model (H j) p (cuts j) (load G loc j) θ)
    (v : V ⊕ Σ i, C i) : (A).deg v + 1 ≤ p := by
  rcases v with x | ⟨j,x⟩
  · rw [degree_left]
    split
    · exact old _ ((mem_stays loc).mpr (by assumption))
    · exact pos
  · change (A).deg ((u) j x) + 1 ≤ p
    rw [degree_node]
    exact (localData j).bound pos x

theorem shape_available (big : ∀ j, 2 ≤ Fintype.card (C j))
    (localData : ∀ j, Available p p θ (load G loc j)) :
    ∃ (F : I → Type) (_ : ∀ j, Fintype (F j)) (H : ∀ j, Graph (C j) (F j)),
      (∀ j, Model (H j) p p (load G loc j) θ) ∧
      ∀ j, Shape (assemble G loc sep H) p θ (block V C j) := by
  unfold Available at localData
  choose F inst H data using localData
  let : ∀ j, Fintype (F j) := inst
  exact ⟨F,inst,H,data,fun j => shape G loc sep H j (big j) (data j)⟩

end
end MultiTotal.FinalStep
