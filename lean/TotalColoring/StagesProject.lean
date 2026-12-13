import TotalColoring.StagesData
import TotalColoring.StagesSum

/-! Project the early matchings from the initial copies. Every
additional miss uses an edge of the original host between copies.
Within one copy, all inserted edges avoid the reserved factor. -/

namespace TotalColoring.Stages

open Finset Split Round Restore
open scoped Classical

variable {V K C : Type} {d N n r : ℕ} {γ : ℝ}

private theorem across_parts {Y Z : K → Finset V} {k : C × K} {y z : C × V}
    (h : across (parts C Y k) (parts C Z k) (y, z)) :
    y.1 = z.1 ∧ across (Y k.2) (Z k.2) (y.2, z.2) := by
  simp only [across, parts, mem_layer] at h ⊢
  rcases h with ⟨⟨a, b⟩, ⟨c, e⟩⟩ | ⟨⟨a, b⟩, ⟨c, e⟩⟩
  · exact ⟨a.symm.trans c, .inl ⟨b, e⟩⟩
  · exact ⟨a.symm.trans c, .inr ⟨b, e⟩⟩

variable [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    {P H F : SimpleGraph (C × V)} [DecidableRel H.Adj] {G R : SimpleGraph V}
    [DecidableRel G.Adj] {A : Finset (Finset V)} {Y Z U : K → Finset V} {X : V → Finset V}
    {M : Fin r → SimpleGraph (C × V)} {a : C × V → ℕ}

private theorem project_added (i : C) (sub : restrict i H ≤ G)
    (M : Fin r → SimpleGraph (C × V)) (x : V) :
    added G (restrict i ∘ M) x ≤ added H M (i, x) := by
  unfold added excess
  apply card_le_card_of_injOn (Prod.mk i)
  · intro y hy
    obtain ⟨edge, extra⟩ := mem_sdiff.mp hy
    obtain ⟨j, h⟩ := ((selected (restrict i ∘ M)).mem_neighborFinset x y).mp edge
    refine mem_sdiff.mpr ⟨((selected M).mem_neighborFinset _ _).mpr ⟨j, h⟩, ?_⟩
    exact fun hit => extra ((G.mem_neighborFinset x y).mpr
      (sub ((H.mem_neighborFinset _ _).mp hit)))
  · exact fun _ _ _ _ eq => congrArg Prod.snd eq

theorem project_output [DecidableRel P.Adj] (i : C) (hsub : H ≤ P)
    (inside : restrict i P ≤ G) (old : clone C G ≤ F)
    (avoid : ∀ x y, R.Adj x y → ¬ H.Adj (i, x) (i, y)) (reserved : R ≤ G)
    (later : Output H F (layers C A) (parts C Y) (parts C Z) (parts C U) (parts C X)
      M a d N n γ) :
    (∀ j, Thin ((restrict i ∘ M) j)) ∧
    (Pairwise fun j k => Disjoint ((restrict i ∘ M) j) ((restrict i ∘ M) k)) ∧
    (∀ j, Disjoint R ((restrict i ∘ M) j)) ∧
    (∀ j x y, ((restrict i ∘ M) j).Adj x y → G.Adj x y ∨
      (¬ G.Adj x y ∧ ∃ k, across (Y k) (Z k) (x, y))) ∧
    (∀ x, added G (restrict i ∘ M) x ≤ added H M (i, x)) ∧
    ∃ w : V → ℕ, ∀ x, requests (restrict i ∘ M) x = requests M (i, x) + w x ∧
      w x ≤ ((P.neighborFinset (i, x)).filter fun z => i ≠ z.1).card := by
  have within : restrict i H ≤ G := fun _ _ h => inside (hsub h)
  have old_edge (x y : V) (adj : G.Adj x y) : F.Adj (i, x) (i, y) := old ⟨rfl, adj⟩
  have crossing (j y z) (adj : (M j).Adj y z) (ne : y.1 ≠ z.1) : P.Adj y z := by
    rcases later.allowed j y z adj with h | ⟨_, k, e⟩
    · exact hsub h
    · exact (ne (across_parts e).1).elim
  refine ⟨fun j => restrict_thin i (M j) (later.thin j), restrict_disjoint i M later.sep,
    ?_, ?_, project_added i within M, ?_⟩
  · intro j
    apply SimpleGraph.disjoint_left.mpr
    intro x y h e
    rcases later.allowed j (i, x) (i, y) e with hit | extra
    · exact avoid x y h hit
    · exact extra.1 (old_edge x y (reserved h))
  · intro j x y e
    rcases later.allowed j (i, x) (i, y) e with hit | ⟨out, k, pair⟩
    · exact .inl (within hit)
    · exact .inr ⟨fun h => out (old_edge x y h), k.2, (across_parts pair).2⟩
  · refine ⟨fun x => requests (restrict i ∘ M) x - requests M (i, x), ?_⟩
    intro x
    have low := requests_le_restrict i M x
    have high := restrict_requests_le i M P crossing later.sep x
    exact ⟨(Nat.add_sub_of_le low).symm, by dsimp only; omega⟩

end TotalColoring.Stages
