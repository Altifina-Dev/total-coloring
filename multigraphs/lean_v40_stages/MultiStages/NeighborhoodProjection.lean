import MultiStages.NeighborhoodClasses
import MultiTotalNext.ProtectMove

/-!
## Projecting the marked reserve to original vertices

Every edge entering an undersized ordinary part from outside survives
the extraction. Its name in the padded host is marked. The starting
vertex may lie in another part.
-/

namespace MultiTotal.Graph

open Finset Factor Protect TotalColoring.Host TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N : ℕ} (J : G.PadGraphs P N d) (small : I → Prop)
    {U H : Finset V} {x : V}

theorem hostMarked_mem
    (union : ∀ y, y ∈ U ↔ ∃ i, P.opposite i = i ∧ 2 * (P.part i).card < d + 2 ∧ y ∈ P.part i)
    (x : V) (e : G.keptEdges P) :
    (G.hostClasses P J small).marked (.inl x) (.inl (.inl e)) ↔
      G.Inc x e.val ∧ G.other x e.val ∈ U := by
  constructor
  · rintro ⟨i, fix, short, he⟩
    obtain ⟨inc, hit⟩ := (G.hostShore_mem P J small x i e).mp he
    exact ⟨inc, (union _).mpr ⟨i, fix, short, hit⟩⟩
  · rintro ⟨inc, mem⟩
    obtain ⟨i, fix, short, hit⟩ := (union _).mp mem
    exact ⟨i, fix, short, (G.hostShore_mem P J small x i e).mpr ⟨inc, hit⟩⟩

omit [Fintype V] [Fintype I] in
theorem kept_entering {i : I} (fix : P.opposite i = i) (hx : x ∉ P.part i)
    {e : E} (inc : G.Inc x e) (dest : G.other x e ∈ P.part i) : e ∈ G.keptEdges P := by
  refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
  have eq : i = j := by
    rcases G.retained_at P (G.other_spec inc).2 hj with a | b
    · exact P.unique dest a
    · have h := congrArg P.opposite (P.unique dest b)
      rwa [fix, P.inv] at h
  subst j
  have a := G.retained_at P inc hj
  rw [fix, or_self] at a
  exact hx a

theorem hostMarked_count (hx : x ∉ U)
    (union : ∀ y, y ∈ U ↔ ∃ i, P.opposite i = i ∧ 2 * (P.part i).card < d + 2 ∧ y ∈ P.part i) :
    ((((G.padHost P J).star univ (.inl x)).filter
      ((G.hostClasses P J small).marked (.inl x))).card : ℝ) = G.edgeTo U x := by
  rw [G.edgeTo_star, Nat.cast_inj]
  symm
  let L := (G.star univ x).filter fun e => G.other x e ∈ U
  have keep (e : E) (he : e ∈ L) : e ∈ G.keptEdges P := by
    obtain ⟨mem, hit⟩ := mem_filter.mp he
    obtain ⟨i, fix, short, dest⟩ := (union _).mp hit
    exact G.kept_entering P fix (fun a => hx ((union x).mpr ⟨i, fix, short, a⟩))
      (G.mem_star.mp mem).2 dest
  refine card_bij (fun e he => .inl (.inl (⟨e, keep e he⟩ : G.keptEdges P))) ?_ ?_ ?_
  · intro e he
    obtain ⟨h, p⟩ := mem_filter.mp he
    have hit := (G.hostMarked_mem P J small union x ⟨e, keep e he⟩).mpr
      ⟨(G.mem_star.mp h).2, p⟩
    refine mem_filter.mpr ⟨?_, hit⟩
    obtain ⟨_, _, _, hs⟩ := hit
    exact (G.padHost P J).mem_star.mpr
      ⟨mem_univ _, ((G.hostClasses P J small).mem_shore.mp hs).1⟩
  · intro e _ f _ eq
    exact congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj eq))
  · intro e he
    have hit := (mem_filter.mp he).2
    obtain ⟨_, _, _, hs⟩ := (mem_filter.mp he).2
    obtain ⟨f, rfl⟩ := G.hostShore_orig P J small hs
    obtain ⟨inc, mem⟩ := (G.hostMarked_mem P J small union x f).mp hit
    exact ⟨f.val, mem_filter.mpr ⟨G.mem_star.mpr ⟨mem_univ _, inc⟩, mem⟩, rfl⟩

theorem hostMarked_target
    (union : ∀ y, y ∈ U ↔ ∃ i, P.opposite i = i ∧ 2 * (P.part i).card < d + 2 ∧ y ∈ P.part i)
    {v : G.PadVertex P N d} {e : (G.padHost P J).EdgeType}
    (hit : (G.hostClasses P J small).marked v e) :
    (G.padHost P J).other v e ∈ U.map Function.Embedding.inl := by
  obtain ⟨i, fix, short, shore⟩ := hit
  have mem := ((G.hostClasses P J small).mem_shore.mp shore).2.2
  obtain ⟨y, hy, eq⟩ := mem_map.mp mem
  exact mem_map.mpr ⟨y, (union _).mpr ⟨i, fix, short, hy⟩, eq⟩

private theorem mem_available {A B : Type} {K : Graph A B} {R : Finset B}
    {H L : Finset A} {v : ↥H} {e : B}
    (inc : e ∈ K.star R v.val) (target : K.other v.val e ∈ L) :
    e ∈ available K R ∅ H L v :=
  mem_filter.mpr ⟨by simpa using inc, target⟩

theorem hostMarked_supply {τ θ : ℝ} {n j k h : ℕ}
    {lab : G.PadVertex P N d → (G.padHost P J).EdgeType → PadClasses.Label τ}
    {R W : Finset (G.padHost P J).EdgeType}
    (ref : (G.hostClasses P J small).Refines τ d lab)
    (split : OnOriginal (G.padHost P J) R W lab d n j k h) (hp : 0 < τ)
    (union : ∀ y, y ∈ U ↔ ∃ i, P.opposite i = i ∧ 2 * (P.part i).card < d + 2 ∧ y ∈ P.part i)
    (out : Disjoint H U) (many : ∀ x ∈ H, θ * d ≤ G.edgeTo U x)
    (v : ↥(H.map (Function.Embedding.inl : V ↪ G.PadVertex P N d))) :
    θ * (4 * share j) * d / 4 - 6 * (400 / τ + 4) ≤
      ((available (G.padHost P J) R ∅ (H.map Function.Embedding.inl)
        (U.map Function.Embedding.inl) v).card : ℝ) := by
  let K := G.padHost P J
  let C := G.hostClasses P J small
  have sub : (K.star R v.val).filter (C.marked v.val) ⊆
      available K R ∅ (H.map Function.Embedding.inl) (U.map Function.Embedding.inl) v := by
    intro e he
    obtain ⟨inc, mark⟩ := mem_filter.mp he
    exact mem_available inc (G.hostMarked_target P J small union mark)
  apply le_trans _ (Nat.cast_le.mpr (card_le_card sub))
  have bound := (abs_le.mp (ref.reserve_marked split hp v.val)).1
  obtain ⟨x, hx, eq⟩ := mem_map.mp v.property
  change Sum.inl x = v.val at eq
  rw [← eq, G.hostMarked_count P J small (disjoint_left.mp out hx) union] at bound
  rw [← eq]
  have pos : 0 ≤ share j := by unfold share; positivity
  linarith only [bound, mul_le_mul_of_nonneg_left (many x hx) pos]

end
end MultiTotal.Graph
