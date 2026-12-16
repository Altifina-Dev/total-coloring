import MultiAttach.Reserve
import MultiAttach.Thin
import MultiFinal.Multiplicity

/-! Outside the replacement blocks each original position keeps its
degree or becomes isolated. Only positions that keep their degree
belong to the new regular set. Edges avoiding a part still avoid the
block installed in its place. -/

namespace MultiTotal.Replacement

open Finset Attach
open scoped Classical
noncomputable section

private theorem bundle_inc {V E : Type} [Fintype E] {G : Graph V E} {x y : V}
    {e : E} (he : e ∈ G.bundle x y) : G.Inc x e :=
  (mem_filter.mp he).2.2.1

variable {V E I : Type} {C F : I → Type}
    (G : Graph V E) (loc : V → Option (Σ i, C i)) (sep : Separate G loc)
    (H : ∀ i, Graph (C i) (F i))
    [Fintype V] [Fintype E] [Fintype I] [∀ i, Fintype (C i)] [∀ i, Fintype (F i)]
    {p μ : ℕ} {θ₁ d₀ : ℝ}

local notation "A" => assemble G loc sep H
local notation "B" => block V C

theorem thin (mult : ∀ x y, (G.bundle x y).card ≤ μ) :
    FinalStep.Bounded (A) μ (Odd.untouched (B)) := by
  intro v hv w hw
  obtain ⟨x,rfl⟩ := untouched_iff.mp hv
  obtain ⟨y,rfl⟩ := untouched_iff.mp hw
  have none : (blocks V H).bundle (.inl x) (.inl y) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨i,e⟩ h
    have inc := bundle_inc h
    simp [Graph.Inc,node] at inc
  rw [assemble,Graph.overlay_bundle,none,card_empty,add_zero]
  refine (card_le_card ?_).trans (mult x y)
  exact fun _ h => ((mem_push_bundle_left G loc sep x y).mp h).2.2

theorem exposed (many : ∀ i, 1/(10*(μ:ℝ))*p/8 ≤ (G.boundary (part loc i)).card) :
    ∀ i, 1/(10*(μ:ℝ))*p/8 ≤ ((A).boundary ((B) i)).card := by
  intro i
  rw [Attach.boundary]
  exact many i

theorem away (i : I) (x : V) (hx : x ∈ stays loc) :
    (Odd.away G (part loc i) x).card ≤ (Odd.away (A) ((B) i) (.inl x)).card := by
  rw [assemble,← (target_left loc x x).mpr ⟨(mem_stays loc).mp hx,rfl⟩]
  have moved := push_away G (target loc) sep.ok ((B) i) x
  refine le_trans ?_ (moved.trans (overlay_left_away _ (blocks V H) _ _))
  apply le_of_eq
  apply congrArg Finset.card
  ext e
  simp only [Odd.away,Graph.mem_star,mem_filter,mem_univ,true_and,part]

variable [DecidableEq V] (W : Finset V)

theorem tiny (small : ∀ x ∉ W, (G.deg x : ℝ) ≤ 1/(10*(μ:ℝ))*p/100) :
    ∀ v ∈ Odd.untouched (B), v ∉ (W ∩ stays loc).map Function.Embedding.inl →
      ((A).deg v : ℝ) ≤ 1/(10*(μ:ℝ))*p/100 := by
  intro v hv out
  obtain ⟨x,rfl⟩ := untouched_iff.mp hv
  rw [degree_left]
  split
  · rename_i stay
    exact small x fun hx =>
      out (mem_map.mpr ⟨x,mem_inter.mpr ⟨hx,(mem_stays loc).mpr stay⟩,rfl⟩)
  · rw [Nat.cast_zero]
    positivity

theorem regular (room : ∀ x ∈ W ∩ stays loc, ∀ i,
      (G.deg x : ℝ) ≤ (p:ℝ)-p/10 ∨
      0.8*d₀ ≤ ((Odd.away G (part loc i) x).card:ℝ) ∨
      θ₁*p/20 ≤ ((Odd.away G (part loc i) x).card:ℝ)) :
    ∀ v ∈ Odd.untouched (B), v ∈ (W ∩ stays loc).map Function.Embedding.inl → ∀ i,
      ((A).deg v : ℝ) ≤ (p:ℝ)-p/10 ∨
      0.8*d₀ ≤ ((Odd.away (A) ((B) i) v).card:ℝ) ∨
      θ₁*p/20 ≤ ((Odd.away (A) ((B) i) v).card:ℝ) := by
  intro v _ mem i
  obtain ⟨x,hx,rfl⟩ := mem_map.mp mem
  have stay := (mem_inter.mp hx).2
  have step := Nat.cast_le (α := ℝ) |>.mpr (away G loc sep H i x stay)
  rcases room x hx i with low | pad | ext
  · left
    change ((A).deg (.inl x) : ℝ) ≤ _
    rw [degree_left,ite_eq_left ((mem_stays loc).mp stay)]
    exact low
  · exact .inr (.inl (pad.trans step))
  · exact .inr (.inr (ext.trans step))

end
end MultiTotal.Replacement
