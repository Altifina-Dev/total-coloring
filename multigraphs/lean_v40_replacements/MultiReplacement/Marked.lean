import MultiAttach.Reserve
import MultiFinal.Reserve

/-! Regular vertices that stay in the old summand retain their degree
and their marked incidences. A set of these vertices pulls back with
exactly the same size, even if some replacement blocks are empty. -/

namespace MultiTotal.Replacement

open Finset Attach
open scoped Classical
noncomputable section

variable {V E I : Type} {C F : I → Type} [Fintype V] [DecidableEq V]
    (G : Graph V E) (loc : V → Option (Σ i, C i)) (sep : Separate G loc)
    (H : ∀ i, Graph (C i) (F i)) (W : Finset V) (R : Finset E)

local notation "A" => assemble G loc sep H
local notation "U" => (Finset.map Function.Embedding.inl (W ∩ stays loc) : Finset (V ⊕ Σ i, C i))
local notation "S" => (R.map Function.Embedding.inl : Finset (E ⊕ Σ i, F i))

omit [DecidableEq V] in
private theorem mem_inverse {Y : Finset (V ⊕ Σ i, C i)} {x : V} :
    x ∈ inverse loc Y ↔ target loc x ∈ Y := by
  simp only [inverse,mem_filter,mem_univ,true_and]

theorem marked_pullback {Y : Finset (V ⊕ Σ i, C i)} (sub : Y ⊆ U) :
    inverse loc Y ⊆ W ∧ (inverse loc Y).card = Y.card := by
  have back (x : V) (hx : x ∈ inverse loc Y) : x ∈ W ∧ Sum.inl x ∈ Y := by
    have mem := (mem_inverse loc).mp hx
    obtain ⟨y,hy,eq⟩ := mem_map.mp (sub mem)
    obtain ⟨_,rfl⟩ := (target_left loc x y).mp eq.symm
    rw [← eq] at mem
    exact ⟨(mem_inter.mp hy).1,mem⟩
  refine ⟨fun x hx => (back x hx).1,?_⟩
  have eq : (inverse loc Y).map Function.Embedding.inl = Y := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      exact (back x hx).2
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp (sub hy)
      have stay := (mem_stays loc).mp (mem_inter.mp hx).2
      refine mem_map.mpr ⟨x,(mem_inverse loc).mpr ?_,rfl⟩
      rw [(target_left loc x x).mpr ⟨stay,rfl⟩]
      exact hy
  simpa only [card_map] using congrArg Finset.card eq

variable [Fintype E] [Fintype I] [∀ i, Fintype (F i)] {p n μ : ℕ}

theorem marked_compensation {a : ℝ}
    (compensation : ∀ x ∈ W, a ≤ (p:ℝ) - G.deg x + (G.star R x).card) :
    ∀ x ∈ U, a ≤ Odd.slack (A) p x + ((A).star (S) x).card := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  have stay := (mem_stays loc).mp (mem_inter.mp hx).2
  change a ≤ Odd.slack (A) p (.inl x) + ((A).star (S) (.inl x)).card
  rw [Odd.slack,degree_left]
  simp only [stay,ite_true]
  exact (compensation x (mem_inter.mp hx).1).trans
    (add_le_add le_rfl (Nat.cast_le.mpr (marked_left G loc sep H R x stay)))

variable [DecidableEq E]

theorem marked_test {a b : ℝ}
    (compensation : ∀ x ∈ W, a ≤ (p:ℝ) - G.deg x + (G.star R x).card)
    (gap : ∀ Y ⊆ W, Y.card ≤ n → 2*((G.inside Y ∩ R).card:ℝ) ≤ b*Y.card)
    (size : p ≤ n) (scale : (μ:ℝ) ≤ a-b) :
    ∀ Y ⊆ U, Y.card < p → p < μ*Y.card → (p:ℝ) ≤ Odd.phi (A) p Y := by
  refine FinalStep.reserve_test (A) p (U) (S)
    (marked_compensation G loc sep H W R compensation) ?_ scale
  intro Y sub few
  obtain ⟨old,card⟩ := marked_pullback loc W sub
  have bound := gap (inverse loc Y) old (card.le.trans (few.le.trans size))
  rw [card] at bound
  refine le_trans (le_of_eq ?_) bound
  apply congrArg (fun t : ℕ => 2*(t:ℝ))
  have eq := overlay_marked (push G (target loc) sep.ok) (blocks V H) R Y
  refine Eq.trans ?_ (eq.trans ?_)
  · apply congrArg Finset.card
    ext e
    simp only [mem_inter,assemble]
  · rw [push_inside]
    apply congrArg Finset.card
    ext e
    simp only [mem_inter,Graph.inside,mem_filter,mem_univ,true_and,inverse]

theorem marked_estimate {k d : ℕ} {g : ℝ}
    (compensation : ∀ x ∈ W, (k:ℝ)-1-6*(d:ℝ)^((7:ℝ)/8) ≤
      (p:ℝ) - G.deg x + (G.star R x).card)
    (gap : ∀ Y ⊆ W, Y.card ≤ n → 2*((G.inside Y ∩ R).card:ℝ) ≤ (1-g)*k*Y.card)
    (size : p ≤ n) (scale : (μ:ℝ) ≤ g*k-1-6*(d:ℝ)^((7:ℝ)/8)) :
    ∀ Y ⊆ U, Y.card < p → p < μ*Y.card → (p:ℝ) ≤ Odd.phi (A) p Y :=
  marked_test G loc sep H W R compensation gap size (by linarith only [scale])

end
end MultiTotal.Replacement
