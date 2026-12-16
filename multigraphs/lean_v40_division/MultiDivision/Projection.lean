import MultiAttach.Choose
import MultiTotal.Balance

/-! A subgraph can omit padding names and padding vertices.
No omitted edge may have an end in a block being replaced. -/

namespace MultiTotal.Attach

open Finset Graph
open scoped Classical
noncomputable section

variable {V E W D I : Type} {G : Graph V E} {K : Graph W D}

structure Projection (G : Graph V E) (K : Graph W D) (j : V ↪ W) where
  name : E ↪ D
  a : ∀ e, K.a (name e) = j (G.a e)
  b : ∀ e, K.b (name e) = j (G.b e)

namespace Projection

variable {j : V ↪ W} (h : Projection G K j) {C F : I → Type}
    (loc : W → Option (Σ i, C i))

include h in
theorem separate (sep : Separate K loc) : Separate G (loc ∘ j) := by
  intro e z left right
  exact sep (h.name e) z (by rw [h.a]; exact left) (by rw [h.b]; exact right)

theorem at_target (x : V) :
    target loc (j x) = Sum.map j id (target (loc ∘ j) x) := by
  cases eq : loc (j x) <;> simp [target,eq]

theorem assembled (sep : Separate K loc) (H : ∀ i, Graph (C i) (F i))
    {P : Type} (M : (assemble K loc sep H).Painting P) :
    Nonempty ((assemble G (loc ∘ j) (h.separate loc sep) H).Painting P) := by
  let f : E ⊕ (Σ i, F i) → D ⊕ (Σ i, F i) := Sum.map h.name id
  let v : V ⊕ (Σ i, C i) → W ⊕ (Σ i, C i) := Sum.map j id
  let A := assemble G (loc ∘ j) (h.separate loc sep) H
  let B := assemble K loc sep H
  have inj : Function.Injective f := by
    intro x y eq
    cases x <;> cases y <;> simp [f] at eq ⊢ <;> exact eq
  have ea (e) : B.a (f e) = v (A.a e) := by
    cases e with
    | inr e => rfl
    | inl e =>
      change target loc (K.a (h.name e)) = v (target (loc ∘ j) (G.a e))
      rw [h.a]
      exact at_target loc _
  have eb (e) : B.b (f e) = v (A.b e) := by
    cases e with
    | inr e => rfl
    | inl e =>
      change target loc (K.b (h.name e)) = v (target (loc ∘ j) (G.b e))
      rw [h.b]
      exact at_target loc _
  have inc {x e} (a : A.Inc x e) : B.Inc (v x) (f e) := by
    rcases a with r | r
    · exact .inl ((ea e).trans (congrArg v r))
    · exact .inr ((eb e).trans (congrArg v r))
  exact ⟨M.color ∘ f,fun a b eq => inj (M.proper (inc a) (inc b) eq)⟩

variable [Fintype W] [Fintype V] [Fintype E] [Fintype D]
    (S : I → Finset V)
    (full : ∀ i, ∀ x ∈ S i, ∀ e, K.Inc (j x) e → ∃ t, h.name t = e)

include full

omit [Fintype W] [Fintype V] in
theorem degree (i : I) (x : V) (hx : x ∈ S i) :
    G.deg x = K.deg (j x) := by
  have same (e : E) : h.name e ∈ K.star univ (j x) ↔ e ∈ G.star univ x := by
    simp [Inc,h.a,h.b]
  apply card_bij (fun e _ => h.name e)
  · exact fun e he => (same e).mpr he
  · exact fun _ _ _ _ eq => h.name.injective eq
  · intro e he
    obtain ⟨a,rfl⟩ := full i x hx e (K.mem_star.mp he).2
    exact ⟨a,(same a).mp he,rfl⟩

omit [Fintype W] [Fintype V] in
theorem cut (i : I) :
    (G.boundary (S i)).card = (K.boundary ((S i).map j)).card := by
  have same (e : E) : h.name e ∈ K.boundary ((S i).map j) ↔ e ∈ G.boundary (S i) := by
    simp only [Graph.boundary,mem_filter,h.a,h.b,mem_map',mem_univ]
  apply card_bij (fun e _ => h.name e)
  · exact fun e he => (same e).mpr he
  · exact fun _ _ _ _ eq => h.name.injective eq
  · intro e he
    have one : K.a e ∈ (S i).map j ∨ K.b e ∈ (S i).map j := by
      have := (mem_filter.mp he).2
      tauto
    have ex : ∃ t, h.name t = e := by
      rcases one with a | b
      · obtain ⟨x,hx,eq⟩ := mem_map.mp a
        exact full i x hx e (.inl eq.symm)
      · obtain ⟨x,hx,eq⟩ := mem_map.mp b
        exact full i x hx e (.inr eq.symm)
    obtain ⟨a,rfl⟩ := ex
    exact ⟨a,(same a).mp he,rfl⟩

variable [∀ i, Fintype (C i)]

theorem weights (parts : ∀ i, part loc i = (S i).map j) (i : I) :
    load G (loc ∘ j) i = load K loc i := by
  funext z
  have mem (x : V) : j x ∈ fiber loc ⟨i,z⟩ ↔ x ∈ fiber (loc ∘ j) ⟨i,z⟩ := by
    simp only [mem_fiber,Function.comp_apply]
  have sub {y} (a : y ∈ fiber loc ⟨i,z⟩) : y ∈ (S i).map j :=
    (parts i) ▸ ((part_iff loc).mpr ⟨z,(mem_fiber loc).mp a⟩)
  apply sum_bij (fun x _ => j x)
  · exact fun x hx => (mem x).mpr hx
  · exact fun _ _ _ _ eq => j.injective eq
  · intro y hy
    obtain ⟨x,_,rfl⟩ := mem_map.mp (sub hy)
    exact ⟨x,(mem x).mp hy,rfl⟩
  · exact fun x hx => h.degree S full i x ((mem_map' j).mp (sub ((mem x).mpr hx)))

end Projection
end
end MultiTotal.Attach
