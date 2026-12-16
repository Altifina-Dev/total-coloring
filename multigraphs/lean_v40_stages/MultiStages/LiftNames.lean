import MultiTotalNext.PadShore
import MultiStages.FirstData

/-!
# Protected edge names in the padded host

All names crossing ordinary parts survive the deletion of the retained
core edges. Lift each surviving name through the two left injections.
This preserves stars and the number of selected names crossing each
original set, without adding any incidence at a new vertex.
-/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] (G : Graph V E) (P : Parts I V)
    {N d : ℕ} (J : G.PadGraphs P N d) {F : Finset E}

theorem ordinary_boundary_kept {i : I} (ordinary : P.opposite i = i) :
    G.boundary (P.part i) ⊆ G.keptEdges P := by
  intro e he
  have cut : ¬ (G.a e ∈ P.part i ↔ G.b e ∈ P.part i) := (mem_filter.mp he).2
  refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
  have at_i {x : V} (hx : x ∈ P.part i) (inc : G.Inc x e) : e ∈ G.retainedPart P i := by
    rcases G.retained_at P inc hj with a | b
    · rwa [P.unique hx a]
    · rwa [P.unique hx b, G.retained_opposite]
  have hit : e ∈ G.retainedPart P i := by
    by_cases h : G.a e ∈ P.part i
    · exact at_i h (.inl rfl)
    · exact at_i (show G.b e ∈ P.part i by tauto) (.inr rfl)
  rw [G.retained_ordinary P i ordinary] at hit
  obtain ⟨_, a, b⟩ := mem_filter.mp hit
  exact cut (iff_of_true a b)

theorem ordinary_names_kept
    (names : ∀ e ∈ F, ∃ i, P.opposite i = i ∧ e ∈ G.boundary (P.part i)) :
    F ⊆ G.keptEdges P := by
  intro e he
  obtain ⟨_, ordinary, hit⟩ := names e he
  exact G.ordinary_boundary_kept P ordinary hit

def keptName : ↥(G.keptEdges P) ↪ (G.padHost P J).EdgeType :=
  ⟨fun e => .inl (.inl e), fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩

def liftNames (F : Finset E) : Finset (G.padHost P J).EdgeType :=
  (univ.filter fun e : G.keptEdges P => e.val ∈ F).map (G.keptName P J)

theorem mem_liftNames {e : (G.padHost P J).EdgeType} :
    e ∈ G.liftNames P J F ↔ ∃ z : G.keptEdges P, z.val ∈ F ∧ G.keptName P J z = e := by
  simp [liftNames]

theorem keptName_mem (e : G.keptEdges P) :
    G.keptName P J e ∈ G.liftNames P J F ↔ e.val ∈ F := by
  simp [liftNames]

theorem keptName_inc (x : V) (e : G.keptEdges P) :
    (G.padHost P J).Inc (.inl x) (G.keptName P J e) ↔ G.Inc x e.val := by
  change (Sum.inl (G.a e.val) = (Sum.inl x : G.PadVertex P N d) ∨
    Sum.inl (G.b e.val) = (Sum.inl x : G.PadVertex P N d)) ↔ _
  simp [Inc]

theorem liftNames_star (keep : F ⊆ G.keptEdges P) (x : V) :
    ((G.padHost P J).star (G.liftNames P J F) (.inl x)).card = (G.star F x).card := by
  symm
  apply card_bij (fun e he => G.keptName P J ⟨e, keep (G.mem_star.mp he).1⟩)
  · intro e he
    rw [mem_star, keptName_inc, keptName_mem]
    exact G.mem_star.mp he
  · intro e _ f _ eq
    exact congrArg Subtype.val ((G.keptName P J).injective eq)
  · intro e he
    obtain ⟨mem, inc⟩ := (G.padHost P J).mem_star.mp he
    obtain ⟨z, hz, rfl⟩ := (G.mem_liftNames P J).mp mem
    exact ⟨z.val, G.mem_star.mpr ⟨hz, (G.keptName_inc P J x z).mp inc⟩, rfl⟩

theorem liftNames_added (F : Finset E) (x : G.PadEnd P d ⊕ G.PadExtra P N d) :
    (G.padHost P J).star (G.liftNames P J F) (.inr x) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨mem, inc⟩ := (G.padHost P J).mem_star.mp he
  obtain ⟨z, _, rfl⟩ := (G.mem_liftNames P J).mp mem
  change Sum.inl (G.a z.val) = (Sum.inr x : G.PadVertex P N d) ∨
    Sum.inl (G.b z.val) = (Sum.inr x : G.PadVertex P N d) at inc
  simp at inc

theorem liftNames_short (F : Finset E) (i : I) (x : G.PadShort P N d i) :
    (G.padHost P J).star (G.liftNames P J F) (G.padEmbed P N d i (.inr x)) = ∅ :=
  G.liftNames_added P J F (.inr (.inr ⟨i, x⟩))

theorem liftNames_charge (keep : F ⊆ G.keptEdges P) {f : V → ℕ}
    (charge : ∀ x, (G.star F x).card ≤ f x)
    (f' : G.PadVertex P N d → ℕ) (orig : ∀ x, f' (.inl x) = f x) :
    ∀ x, ((G.padHost P J).star (G.liftNames P J F) x).card ≤ f' x := by
  rintro (x | y)
  · rw [G.liftNames_star P J keep, orig]
    exact charge x
  · rw [G.liftNames_added]
    exact Nat.zero_le _

private theorem crosses {X Y : Type} [Fintype Y] (H : Graph X Y) (e : Y) (U : Finset X) :
    e ∈ H.boundary U ↔ ¬ (H.a e ∈ U ↔ H.b e ∈ U) := by
  rw [boundary, mem_filter, and_iff_right (mem_univ _)]

variable [Fintype V] [Fintype I]

theorem keptName_boundary (U : Finset V) (e : G.keptEdges P) :
    G.keptName P J e ∈ (G.padHost P J).boundary (U.map Function.Embedding.inl) ↔
      e.val ∈ G.boundary U := by
  rw [crosses, crosses]
  have a : (G.padHost P J).a (G.keptName P J e) = .inl (G.a e.val) := rfl
  have b : (G.padHost P J).b (G.keptName P J e) = .inl (G.b e.val) := rfl
  rw [a, b]
  simp

theorem liftNames_boundary (keep : F ⊆ G.keptEdges P) (U : Finset V) :
    (G.liftNames P J F ∩ (G.padHost P J).boundary (U.map Function.Embedding.inl)).card =
      (F ∩ G.boundary U).card := by
  symm
  apply card_bij (fun e he => G.keptName P J ⟨e, keep (mem_inter.mp he).1⟩)
  · intro e he
    rw [mem_inter, keptName_mem, keptName_boundary]
    exact mem_inter.mp he
  · intro _ _ _ _ eq
    exact congrArg Subtype.val ((G.keptName P J).injective eq)
  · intro e he
    obtain ⟨mem, cut⟩ := mem_inter.mp he
    obtain ⟨z, hz, rfl⟩ := (G.mem_liftNames P J).mp mem
    exact ⟨z.val, mem_inter.mpr ⟨hz, (G.keptName_boundary P J U z).mp cut⟩, rfl⟩

theorem liftNames_quota (keep : F ⊆ G.keptEdges P) (U : Finset V)
    (enough : quota d U ≤ (F ∩ G.boundary U).card) :
    quota d (U.map (Function.Embedding.inl : V ↪ G.PadVertex P N d)) ≤
      (G.liftNames P J F ∩ (G.padHost P J).boundary (U.map Function.Embedding.inl)).card := by
  rw [G.liftNames_boundary P J keep, quota, card_map]
  exact enough

end
end MultiTotal.Graph
