import MultiStages.NeighborhoodProjection

/-!
## Exact high-vertex weights on the padded host

For original vertices, the two extra summands of the host contribute
zero to their bundle. If the second vertex belongs to an ordinary part
and the first lies outside that part, no original name was deleted.
-/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] (G : Graph V E) (P : Parts I V)
    {d N : ℕ} (J : G.PadGraphs P N d)

private theorem mem_bundle {A B : Type} [Fintype B] {K : Graph A B} {u v : A} {e : B} :
    e ∈ K.bundle u v ↔ u ≠ v ∧ K.Inc u e ∧ K.Inc v e :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩

private theorem lift_bundle {i : I} (fix : P.opposite i = i)
    {x y : V} (out : x ∉ P.part i) (hit : y ∈ P.part i) (Y : Type) :
    ((G.liftCopies (G.keptEdges P) Y).bundle (.inl x) (.inl y)).card = (G.bundle x y).card := by
  refine card_bij (fun e _ => e.val) ?_ (fun _ _ _ _ eq => Subtype.ext eq) ?_
  · intro e he
    rw [mem_bundle] at he ⊢
    simpa [Inc, liftCopies] using he
  intro e he
  obtain ⟨_, ne, a, b⟩ := mem_filter.mp he
  have eq : G.other x e = y := by
    unfold other
    split <;> grind [Inc]
  have keep := G.kept_entering P fix out a (eq.symm ▸ hit)
  refine ⟨⟨e, keep⟩, ?_, rfl⟩
  rw [mem_bundle] at he ⊢
  simpa [Inc, liftCopies] using he

private theorem not_virtual (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (J i))
    (x y : V) :
    ¬ (TotalColoring.Host.join (G.padEmbed P N d) J).Adj (.inl x) (.inl y) := by
  rintro ⟨i, u, v, hu, hv, adj⟩
  rcases u with u | z
  · rcases v with v | z
    · have cross := (pads i).bipartite.mem_of_adj adj
      simp at cross
    · exact Sum.inr_ne_inl hv
  · exact Sum.inr_ne_inl hu

variable [Fintype V] [Fintype I]

theorem hostBundle_entering (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (J i))
    {i : I} (fix : P.opposite i = i) {x y : V} (out : x ∉ P.part i) (hit : y ∈ P.part i) :
    ((G.padHost P J).bundle (.inl x) (.inl y)).card = (G.bundle x y).card := by
  rw [padHost, padded, overlay_bundle, simpleNames_bundle, ite_eq_right (G.not_virtual P J pads x y),
    add_zero, nonvirtual, padBase, overlay_bundle, simpleNames_bundle,
    G.lift_bundle P fix out hit]
  simp [portGraph]

theorem hostEdgeTo_entering (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (J i))
    {i : I} (fix : P.opposite i = i) {x : V} (out : x ∉ P.part i) :
    (G.padHost P J).edgeTo ((P.part i).map Function.Embedding.inl) (.inl x) =
      G.edgeTo (P.part i) x := by
  rw [edgeTo, edgeTo, sum_map]
  exact sum_congr rfl fun y hy => congrArg (Nat.cast : ℕ → ℝ)
    (G.hostBundle_entering P J pads fix out hy)

theorem hostWeighted_entering (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (J i))
    {i : I} (fix : P.opposite i = i) {H : Finset V} (out : Disjoint H (P.part i))
    {f : V → ℕ} {g : G.PadVertex P N d → ℕ} (same : ∀ x ∈ H, g (.inl x) = f x) :
    (∑ x ∈ H.map Function.Embedding.inl, (G.padHost P J).edgeTo
      ((P.part i).map Function.Embedding.inl) x / d * g x) =
    ∑ x ∈ H, G.edgeTo (P.part i) x / d * f x := by
  rw [sum_map]
  refine sum_congr rfl fun x hx => ?_
  change (G.padHost P J).edgeTo _ (.inl x) / d * g (.inl x) = _
  rw [G.hostEdgeTo_entering P J pads fix (disjoint_left.mp out hx), same x hx]

end
end MultiTotal.Graph
