import TotalColoring.StagesJoinData

/-! A later edge within a copy belongs to the remainder or is an
allowed new edge. In either case it avoids the first matchings.
An edge between different copies can only come from the restored
graph, since every later exchange stays inside a single block. -/

namespace TotalColoring.Stages

open Finset Split Round Restore
open scoped Classical

variable {V K : Type} {d N t r s j n : ℕ}

private theorem project {Y Z : K → Finset V} {k : Copies d × K} {y z : Copies d × V}
    (h : across (parts (Copies d) Y k) (parts (Copies d) Z k) (y, z)) :
    y.1 = z.1 ∧ across (Y k.2) (Z k.2) (y.2, z.2) := by
  simp only [across, parts, mem_layer] at h ⊢
  rcases h with ⟨⟨a, b⟩, ⟨c, e⟩⟩ | ⟨⟨a, b⟩, ⟨c, e⟩⟩
  · exact ⟨a.symm.trans c, .inl ⟨b, e⟩⟩
  · exact ⟨a.symm.trans c, .inr ⟨b, e⟩⟩

private theorem joined_sep (i : Copies d) (J : Fin r → SimpleGraph V)
    (M : Fin s → SimpleGraph (Copies d × V))
    (first : Pairwise fun j k => Disjoint (J j) (J k))
    (last : Pairwise fun j k => Disjoint (M j) (M k))
    (between : ∀ j k, Disjoint (J j) (restrict i (M k))) :
    Pairwise fun j k => Disjoint (joined i J M j) (joined i J M k) := by
  intro j k ne
  obtain ⟨a, rfl⟩ := (@finSumFinEquiv r s).surjective j
  obtain ⟨b, rfl⟩ := (@finSumFinEquiv r s).surjective k
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      rw [joined_left, joined_left]
      exact first (by rintro rfl; exact ne rfl)
    | inr b =>
      rw [joined_left, joined_right]
      exact between a b
  | inr a =>
    cases b with
    | inl b =>
      rw [joined_right, joined_left]
      exact (between b a).symm
    | inr b =>
      rw [joined_right, joined_right]
      have diff : a ≠ b := by rintro rfl; exact ne rfl
      exact restrict_disjoint i M last diff

theorem join_edges [Fintype V] [DecidableEq V] {G F : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph (Copies d × V)} [DecidableRel H.Adj] {A : Finset (Finset V)}
    {Y Z U : K → Finset V} {X : V → Finset V} {J : Fin r → SimpleGraph V}
    {M : Fin s → SimpleGraph (Copies d × V)} {a : Copies d × V → ℕ} {L g β γ : ℝ}
    (h : Picked G A d N j t r L J) (step : Step G F H A Y Z U X J t N g β γ)
    (later : Output H (clone (Copies d) F ⊔ H) (layers (Copies d) A)
      (parts (Copies d) Y) (parts (Copies d) Z) (parts (Copies d) U) (parts (Copies d) X)
      M a d N n γ) (sub : G ≤ F) (i : Copies d) :
    (∀ j, Thin (joined i J M j)) ∧
    (Pairwise fun j k => Disjoint (joined i J M j) (joined i J M k)) ∧
    (∀ j x y, (joined i J M j).Adj x y → G.Adj x y ∨
      (¬ F.Adj x y ∧ ∃ k, across (Y k) (Z k) (x, y))) ∧
    ∀ j y z, (M j).Adj y z → y.1 ≠ z.1 → H.Adj y z := by
  have within (k x y) (e : (restrict i (M k)).Adj x y) :
      (G \ selected J).Adj x y ∨ (¬ F.Adj x y ∧ ∃ l, across (Y l) (Z l) (x, y)) := by
    rcases later.allowed k (i, x) (i, y) e with old | ⟨avoid, l, hit⟩
    · exact step.within i x y old
    · exact .inr ⟨fun adj => avoid (.inl ⟨rfl, adj⟩), l.2, (project hit).2⟩
  have between (k l) : Disjoint (J k) (restrict i (M l)) := by
    apply SimpleGraph.disjoint_left.mpr
    intro x y first last
    rcases within l x y last with old | extra
    · exact old.2 ⟨k, first⟩
    · exact extra.1 (sub ((h.1 k).1 first))
  refine ⟨?_, joined_sep i J M h.2.1 later.sep between, ?_, ?_⟩
  · intro k
    rcases joined_mem i J M k with ⟨l, eq⟩ | ⟨l, eq⟩
    · rw [eq]
      exact (h.1 l).2
    · rw [eq]
      exact restrict_thin i (M l) (later.thin l)
  · intro k x y e
    rcases joined_mem i J M k with ⟨l, eq⟩ | ⟨l, eq⟩
    · rw [eq] at e
      exact .inl ((h.1 l).1 e)
    · rw [eq] at e
      exact (within l x y e).imp_left fun a => a.1
  · intro k y z adj ne
    rcases later.allowed k y z adj with old | ⟨_, l, hit⟩
    · exact old
    · exact (ne (project hit).1).elim

end TotalColoring.Stages
