import TotalColoring.LateNeighbors

/-! A state records the current coloring and its other invariants.
The transition hypothesis is the ability to realize independent
binary choices, each affecting at most two slots. -/

namespace TotalColoring.LateChoice

open Finset
open scoped Classical
noncomputable section

variable {X Ω : Type} [Fintype X] [DecidableEq X]

def Division (N : Ω → X → Finset X) (valid : ℕ → Ω → Prop) (n : ℕ) :=
  ∀ i < n, ∀ s, valid i s →
    ∃ (B : Type) (v : X → B) (label : X → Bool ≃ Bool),
      (∀ b, (univ.filter fun x => v x = b).card ≤ 2) ∧
      ∀ f : B → Bool, ∃ t, valid (i + 1) t ∧
        ∀ x, N t x ⊆ (N s x).filter fun y => label x (f (v x)) = label y (f (v y))

variable {N : Ω → X → Finset X} {valid : ℕ → Ω → Prop} {n : ℕ}

theorem Division.step (D : Division N valid n) (i : ℕ) (hi : i < n)
    (s : Ω) (hs : valid i s) (loopless : ∀ x, x ∉ N s x)
    (Y : Finset X) (sep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y →
      Disjoint (insert x (N s x)) (insert y (N s y))) :
    ∃ t, valid (i + 1) t ∧ (∀ x, N t x ⊆ N s x) ∧
      ∀ x ∈ Y, 2 ≤ (N s x).card → (N t x).card < (N s x).card := by
  obtain ⟨B, v, label, two, realize⟩ := D i hi s hs
  obtain ⟨f, good⟩ := split_neighbors (N s) loopless Y sep v two label
  obtain ⟨t, ht, refine'⟩ := realize f
  have sub (x) : N t x ⊆ N s x := (refine' x).trans (filter_subset _ _)
  refine ⟨t, ht, sub, ?_⟩
  intro x hx big
  obtain ⟨y, hy, ne⟩ := good x hx big
  exact card_lt_card ⟨sub x, fun a => ne (mem_filter.mp (refine' x (a hy))).2⟩

theorem Division.iterate (D : Division N valid n) (s₀ : Ω) (init : valid 0 s₀)
    (loopless : ∀ x, x ∉ N s₀ x) (Y : ℕ → Finset X)
    (sep : ∀ i < n, ∀ x ∈ Y i, ∀ y ∈ Y i, x ≠ y →
      Disjoint (insert x (N s₀ x)) (insert y (N s₀ y)))
    (k : ℕ) (size : ∀ x, (N s₀ x).card ≤ k) (start : X → ℕ)
    (scheduled : ∀ x i, start x ≤ i → i < start x + k → x ∈ Y i)
    (enough : ∀ x, start x + k ≤ n) :
    ∃ t, valid n t ∧ ∀ x, (N t x).card ≤ 1 := by
  have aux (i : ℕ) (hi : i ≤ n) : ∃ t, valid i t ∧ (∀ x, N t x ⊆ N s₀ x) ∧
      ∀ x, 2 ≤ (N t x).card → (N t x).card + i ≤ k + start x := by
    induction i with
    | zero =>
      exact ⟨s₀, init, fun _ => Subset.refl _, fun x _ => by have := size x; omega⟩
    | succ i ih =>
      obtain ⟨s, hs, sub, prev⟩ := ih (by omega)
      obtain ⟨t, ht, mono, shrink⟩ := D.step i hi s hs
        (fun x hx => loopless x (sub x hx)) (Y i) (fun x hx y hy ne =>
          (sep i hi x hx y hy ne).mono (insert_subset_insert _ (sub x))
            (insert_subset_insert _ (sub y)))
      refine ⟨t, ht, fun x => (mono x).trans (sub x), ?_⟩
      intro x big
      have le := card_le_card (mono x)
      have bound := prev x (big.trans le)
      by_cases active : start x ≤ i
      · have := shrink x (scheduled x i active (by omega)) (big.trans le)
        omega
      · have := (card_le_card (sub x)).trans (size x)
        omega
  obtain ⟨t, ht, _, deg⟩ := aux n le_rfl
  refine ⟨t, ht, fun x => ?_⟩
  have := enough x
  by_contra! h
  have := deg x h
  omega

end
end TotalColoring.LateChoice
