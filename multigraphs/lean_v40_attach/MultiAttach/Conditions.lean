import MultiAttach.Install
import MultiAttach.Reserve
import MultiAttach.Thin
import MultiAttach.Route
import MultiOdd.Theorem

/-! The numerical and reserve assumptions are imposed on the graph
before identifying vertices. One application of the odd-set estimate
then gives all the colors simultaneously. -/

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

structure Before (S : I → Finset V) (p : ℕ) (θ : ℝ) : Prop where
  positive : 1 ≤ p
  small : θ ≤ 1/200
  scale : 4 ≤ θ*p
  apart : Pairwise fun i j => Disjoint (S i) (S j)
  degree : ∀ x ∈ Odd.untouched S, G.deg x + 1 ≤ p
  thin : Odd.Thin G (Odd.untouched S)
  reserve : ∃ R d₀ loss β, Odd.Outside G p (Odd.untouched S) R d₀ loss β ∧
    0 ≤ (1-β/2)*d₀ ∧ d₀ - loss ≤ p
  room : ∀ i, (p:ℝ)/50 ≤ (G.boundary (S i)).card →
    ∀ x ∈ Odd.untouched S, Odd.free G p θ (S i) x

variable {p : ℕ} {θ : ℝ} {S : I → Finset V}

theorem conditions (h : Before G S p θ)
    (parts : ∀ i, part loc i = S i) (stay : stays loc = Odd.untouched S)
    (data : ∀ i, Model (H i) p (G.boundary (S i)).card (load G loc i) θ) :
    Odd.Conditions (A) p (block V C) θ := by
  have models : ∀ i, Model (H i) p (G.boundary (part loc i)).card (load G loc i) θ := by
    intro i
    rw [parts]
    exact data i
  refine ⟨h.positive,h.small,h.scale,degree G loc sep H h.positive (by rw [stay]; exact h.degree)
    models,?_,block_disjoint V C,?_,fun i => shape G loc sep H i (models i),?_⟩
  · intro a ha b hb
    obtain ⟨x,rfl⟩ := untouched_iff.mp ha
    obtain ⟨y,rfl⟩ := untouched_iff.mp hb
    exact thin_left G loc sep H (by rw [stay]; exact h.thin) x y
  · obtain ⟨R,d₀,loss,β,old,nn,le⟩ := h.reserve
    rw [← stay] at old
    exact ⟨_,_,_,_,reserve G loc sep H R old nn le⟩
  · intro i many
    rw [boundary,parts] at many
    apply room G loc sep H h.small i
    rw [stay,parts]
    exact h.room i many

theorem color (h : Before G S p θ) (locs : ∀ i, part loc i = S i)
    (stay : stays loc = Odd.untouched S)
    (data : ∀ i, Model (H i) p (G.boundary (S i)).card (load G loc i) θ) :
    ∃ c : E ⊕ (Σ i, F i) → Fin p,
      (∀ y, Set.InjOn c ((A).star univ y)) ∧
      ∀ x, Set.InjOn (fun e => c (.inl e)) (G.star univ x) := by
  obtain ⟨c,ok⟩ := (conditions G loc sep H h locs stay data).color
  exact ⟨c,ok,restore G loc sep H ok⟩

end
end MultiTotal.Attach
