import MultiTotal.Numbers

/-! Exact targets of v40. The two conjectures share the section counter.
A definition of a proposition is a specification only. -/

namespace MultiTotal

open Finset
open scoped Classical

def Theorem13 : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
    G.mu ≤ 2 → D ≤ G.delta → G.chi ≤ G.delta + 2

def Theorem14 : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
    G.chi ≤ G.delta + max 4 G.mu

def Theorem15 : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (k : ℕ),
    G.index + 3 ≤ k →
    (∀ S : V → Finset ℕ, (∀ v, S v ⊆ range k ∧ (S v).card ≤ 1) →
      G.Paint univ (range k) S) ∧
    (∀ u : V → ℕ, G.Vertices k u →
      ∃ c : E → ℕ, G.Proper univ c ∧
        ∀ e, c e < k ∧ ∀ v, G.Inc v e → c e ≠ u v)

def Theorem16 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ D : ℕ, 0 < D ∧
    ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
      G.mu ≤ m → D ≤ max G.delta (G.index - 1) →
        G.chi ≤ max (G.delta + 2) (G.index + 1)

namespace Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- The vertex step can use any palette larger than the maximum degree.
Each edge at a new vertex rules out at most one color. -/
theorem greedy {k : ℕ} (hk : G.delta < k) : ∃ u, G.Vertices k u := by
  suffices aux : ∀ X : Finset V, ∃ u : V → ℕ, (∀ v ∈ X, u v < k) ∧
      ∀ e, G.a e ∈ X → G.b e ∈ X → u (G.a e) ≠ u (G.b e) by
    obtain ⟨u, hu, ha⟩ := aux univ
    exact ⟨u, fun v => hu v (mem_univ _), fun e => ha e (mem_univ _) (mem_univ _)⟩
  intro X
  induction X using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert x X hx ih =>
    obtain ⟨u, hu, ha⟩ := ih
    let bad := fun e => if G.a e = x then u (G.b e) else u (G.a e)
    have small : ((G.star univ x).image bad).card < (range k).card := by
      rw [card_range]
      exact lt_of_le_of_lt (card_image_le.trans (G.deg_le x)) hk
    obtain ⟨z, hz, free⟩ := exists_mem_notMem_of_card_lt_card small
    have avoids (e : E) (h : G.Inc x e) : z ≠ bad e :=
      fun eq => free (mem_image.mpr ⟨e, G.mem_star.mpr ⟨mem_univ _, h⟩, eq.symm⟩)
    refine ⟨fun v => if v = x then z else u v, ?_, ?_⟩
    · intro v hv
      dsimp only
      split
      · exact mem_range.mp hz
      · exact hu v ((mem_insert.mp hv).resolve_left (by assumption))
    · intro e he hf
      by_cases a : G.a e = x
      · have b : G.b e ≠ x := fun h => G.ne e (a.trans h.symm)
        simpa only [a, ite_true, ite_eq_right b, bad] using avoids e (Or.inl a)
      by_cases b : G.b e = x
      · simpa only [ite_eq_right a, b, ite_true, bad] using (avoids e (Or.inr b)).symm
      simp only [ite_eq_right a, ite_eq_right b]
      exact ha e ((mem_insert.mp he).resolve_left a) ((mem_insert.mp hf).resolve_left b)

/-- A positive maximum degree implies positive multiplicity. In particular a graph above a positive degree threshold
is eligible for the multigraph conjecture with the additive term μ + 1. -/
theorem mu_pos (hd : 0 < G.delta) : 0 < G.mu := by
  by_cases h : Nonempty E
  · let e := h.some
    have he : e ∈ G.bundle (G.a e) (G.b e) :=
      mem_filter.mpr ⟨mem_univ _, G.ne e, Or.inl rfl, Or.inr rfl⟩
    exact lt_of_lt_of_le (card_pos.mpr ⟨e, he⟩) (G.bundle_le _ _)
  · have : IsEmpty E := not_nonempty_iff.mp h
    have z : G.delta ≤ 0 := Finset.sup_le fun v _ => by simp [deg, star]
    exact (not_lt.mpr z hd).elim

end Graph

theorem vizing_range (two : Theorem13) (higher : Theorem14) :
    ∃ D : ℕ, 0 < D ∧ ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
      D ≤ G.delta ∨ 3 ≤ G.mu → G.chi ≤ G.delta + G.mu + 1 := by
  obtain ⟨D, hD, h⟩ := two
  refine ⟨D, hD, ?_⟩
  intro V E _ _ G hr
  by_cases hm : G.mu ≤ 2
  · have hd : D ≤ G.delta := by omega
    have := G.mu_pos (hD.trans_le hd)
    have := h G hm hd
    omega
  · have := higher G
    omega

end MultiTotal
