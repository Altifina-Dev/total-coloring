import TotalColoring.SplitParity

/-! Expand one layer. Keep a set of fewer edges than vertices
which carries a short route to every reached vertex. Each new
vertex needs only one new edge. -/

namespace TotalColoring.Split

open Finset
open scoped Classical
noncomputable section

variable {E W : Type} [DecidableEq E] [DecidableEq W] (R : W → E → Prop)
    (A : Finset E) (S : Finset W)

def expand (U : Finset W) :=
  S.filter fun y => y ∈ U ∨ ∃ e ∈ A, ∃ x ∈ U, Ends R e x y

structure Layer (r : W) (n : ℕ) (U : Finset W) (F : Finset E) : Prop where
  inside : U ⊆ S
  edges : F ⊆ A
  small : F.card < U.card
  routes : ∀ x ∈ U, ∃ P ⊆ F, P.card ≤ n ∧ Route R P r x

variable {R A S} {r : W} {n : ℕ} {U : Finset W} {F : Finset E}

omit [DecidableEq E] in
theorem first_layer (R : W → E → Prop) (A : Finset E) (hr : r ∈ S) :
    Layer R A S r 0 {r} ∅ := by
  refine ⟨singleton_subset_iff.mpr hr, empty_subset _, by simp, ?_⟩
  intro x hx
  obtain rfl := mem_singleton.mp hx
  exact ⟨∅, Subset.refl _, le_rfl, route_empty _ _⟩

theorem Layer.next (L : Layer R A S r n U F) :
    ∃ B, F ⊆ B ∧ Layer R A S r (n+1) (expand R A S U) B := by
  let V := expand R A S U
  have sub : U ⊆ V := fun x hx => mem_filter.mpr ⟨L.inside hx, .inl hx⟩
  let T := V \ U
  have step (y : T) : ∃ e ∈ A, ∃ x ∈ U, Ends R e x y.val := by
    obtain ⟨hy, out⟩ := mem_sdiff.mp y.property
    exact (mem_filter.mp hy).2.resolve_left out
  choose edge hit adj using step
  let B := F ∪ T.attach.image edge
  have keep : F ⊆ B := subset_union_left
  refine ⟨B, keep, filter_subset _ _, ?_, ?_, ?_⟩
  · intro e he
    rcases mem_union.mp he with old | new
    · exact L.edges old
    · obtain ⟨y, _, rfl⟩ := mem_image.mp new
      exact hit y
  · have a : T.card + U.card = V.card := card_sdiff_add_card_eq_card sub
    have b : (T.attach.image edge).card ≤ T.card := card_image_le.trans_eq card_attach
    have c := L.small
    change B.card < V.card
    exact lt_of_le_of_lt (card_union_le _ _) (by omega)
  · intro y hy
    by_cases earlier : y ∈ U
    · obtain ⟨P, inc, len, ok⟩ := L.routes y earlier
      exact ⟨P, inc.trans keep, Nat.le_succ_of_le len, ok⟩
    let u : T := ⟨y, mem_sdiff.mpr ⟨hy, earlier⟩⟩
    obtain ⟨x, hx, endpt⟩ := adj u
    obtain ⟨P, inc, len, ok⟩ := L.routes x hx
    have add : edge u ∈ B := mem_union_right _ (mem_image_of_mem edge (mem_attach _ _))
    exact ⟨diff P {edge u}, (diff_sub _ _).trans
      (union_subset (inc.trans keep) (singleton_subset_iff.mpr add)),
      (diff_card _ _).trans (by rw [card_singleton]; omega), ok.extend endpt.route⟩

end
end TotalColoring.Split
