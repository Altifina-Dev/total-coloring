import MultiTotal.Counts
import Mathlib.Data.Fintype.Prod

/-!
# Odd set lower bounds and uniform parallel copies of the odd clique

Each color covers at most an even number of vertices of any odd set by
its internal edges. Count the colors separately, retaining edge names.
-/

namespace MultiTotal

open Finset
open scoped Classical
noncomputable section

namespace Graph

variable {V E : Type} [Fintype E] (G : Graph V E)

theorem matching_odd {X : Finset V} (odd : Odd X.card) {M : Finset E}
    (inside : M ⊆ G.inside X) (hm : G.Matching M) : 2 * M.card ≤ X.card - 1 := by
  have count : (∑ v ∈ X, (G.star M v).card) = 2 * M.card := by
    rw [G.sum_inc]
    calc
      _ = ∑ _e ∈ M, 2 := by
        refine sum_congr rfl fun e he => ?_
        obtain ⟨_, a, b⟩ := mem_filter.mp (inside he)
        simp [a, b]
      _ = _ := by simp [mul_comm]
  have bound : 2 * M.card ≤ X.card := by
    rw [← count, card_eq_sum_ones X]
    exact sum_le_sum fun v _ => hm v
  obtain ⟨i, hi⟩ := odd
  omega

theorem sparse_of_edges {k : ℕ} (color : G.Edges k) : G.Sparse k := by
  obtain ⟨c, proper, palette⟩ := color
  intro X odd _
  let M := fun i => (G.inside X).filter fun e => c e = i
  have bound (i : ℕ) : 2 * (M i).card ≤ X.card - 1 := by
    apply G.matching_odd odd (filter_subset _ _)
    intro v
    apply card_le_one.mpr
    intro e he a ha
    obtain ⟨he, ie⟩ := G.mem_star.mp he
    obtain ⟨ha, ia⟩ := G.mem_star.mp ha
    exact proper v (G.mem_star.mpr ⟨mem_univ _, ie⟩) (G.mem_star.mpr ⟨mem_univ _, ia⟩)
      ((mem_filter.mp he).2.trans (mem_filter.mp ha).2.symm)
  have split : (G.inside X).card = ∑ i ∈ range k, (M i).card :=
    card_eq_sum_card_fiberwise (f := c) fun e _ => mem_range.mpr (palette e)
  calc
    _ = ∑ i ∈ range k, 2 * (M i).card := by rw [split, mul_sum]
    _ ≤ ∑ _i ∈ range k, (X.card - 1) := sum_le_sum fun i _ => bound i
    _ = _ := by simp

/-- The odd-set density condition is necessary for any edge coloring. -/
theorem sparse_index : G.Sparse G.index := G.sparse_of_edges G.edges_index

theorem bundle_inc {x y : V} {e : E} :
    e ∈ G.bundle x y ↔ x ≠ y ∧ G.Inc x e ∧ G.Inc y e := by
  simp [bundle]

theorem uniform_degree [Fintype V] {r : ℕ}
    (h : ∀ x y, x ≠ y → (G.bundle x y).card = r) (x : V) :
    G.deg x = (Fintype.card V - 1) * r := by
  have all : G.inside univ = univ := by ext e; simp [inside]
  unfold deg
  rw [← all, G.star_inside (mem_univ x)]
  calc
    _ = ∑ _y ∈ univ.erase x, r :=
      sum_congr rfl fun _ hy => h _ _ (mem_erase.mp hy).1.symm
    _ = _ := by simp [card_erase_of_mem (mem_univ x)]

end Graph

namespace OddClique

abbrev Vertex (s : ℕ) := Fin (2 * s + 1)

abbrev Edge (s r : ℕ) :=
  {p : Vertex s × Vertex s // p.1 < p.2} × Fin r

def graph (s r : ℕ) : Graph (Vertex s) (Edge s r) where
  a e := e.1.val.1
  b e := e.1.val.2
  ne e := ne_of_lt e.1.property

variable {s r : ℕ}

theorem ordered_pair {x y : Vertex s} (h : x < y) {e : Edge s r}
    (a : (graph s r).Inc x e) (b : (graph s r).Inc y e) :
    e.1.val = (x, y) := by
  have lt := e.1.property
  change e.1.val.1 = x ∨ e.1.val.2 = x at a
  change e.1.val.1 = y ∨ e.1.val.2 = y at b
  rcases a with a | a <;> rcases b with b | b
  · exact (ne_of_lt h (a.symm.trans b)).elim
  · exact Prod.ext a b
  · rw [b, a] at lt
    exact (lt_asymm h lt).elim
  · exact (ne_of_lt h (a.symm.trans b)).elim

theorem bundle_lt (r : ℕ) {x y : Vertex s} (h : x < y) :
    ((graph s r).bundle x y).card = r := by
  have count : ((graph s r).bundle x y).card = (univ : Finset (Fin r)).card := by
    refine card_bij (fun e _ => e.2) (fun _ _ => mem_univ _) ?_ ?_
    · intro e he a ha eq
      obtain ⟨_, ex, ey⟩ := (graph s r).bundle_inc.mp he
      obtain ⟨_, ax, ay⟩ := (graph s r).bundle_inc.mp ha
      exact Prod.ext (Subtype.ext ((ordered_pair h ex ey).trans (ordered_pair h ax ay).symm)) eq
    · intro i _
      exact ⟨(⟨(x, y), h⟩, i), (graph s r).bundle_inc.mpr
        ⟨ne_of_lt h, Or.inl rfl, Or.inr rfl⟩, rfl⟩
  simpa using count

theorem bundle (r : ℕ) {x y : Vertex s} (h : x ≠ y) :
    ((graph s r).bundle x y).card = r := by
  rcases lt_or_gt_of_ne h with h | h
  · exact bundle_lt r h
  · have eq : (graph s r).bundle x y = (graph s r).bundle y x := by
      ext e
      simp only [Graph.bundle, mem_filter]
      exact ⟨fun ⟨he, hne, ex, ey⟩ => ⟨he, hne.symm, ey, ex⟩,
        fun ⟨he, hne, ey, ex⟩ => ⟨he, hne.symm, ex, ey⟩⟩
    rw [eq, bundle_lt r h]

theorem mu (hs : 0 < s) (r : ℕ) : (graph s r).mu = r := by
  apply le_antisymm
  · apply Finset.sup_le
    intro x _
    apply Finset.sup_le
    intro y _
    by_cases h : x = y
    · simp [Graph.bundle, h]
    · exact (bundle r h).le
  · let x : Vertex s := ⟨0, by omega⟩
    let y : Vertex s := ⟨1, by omega⟩
    have h : x ≠ y := fun eq => Nat.zero_ne_one (congrArg Fin.val eq)
    exact (bundle r h).symm.le.trans ((graph s r).bundle_le x y)

theorem inside_univ (s r : ℕ) : (graph s r).inside univ = univ := by
  ext e
  simp [Graph.inside]

theorem degree (r : ℕ) (x : Vertex s) : (graph s r).deg x = 2 * r * s := by
  rw [(graph s r).uniform_degree (r := r) (fun _ _ h => bundle r h), Fintype.card_fin,
    Nat.add_sub_cancel]
  ring

theorem delta (s r : ℕ) : (graph s r).delta = 2 * r * s := by
  apply le_antisymm
  · exact Finset.sup_le fun x _ => (degree r x).le
  · let x : Vertex s := ⟨0, by omega⟩
    exact (degree r x).symm.le.trans ((graph s r).deg_le x)

theorem edges (s r : ℕ) : Fintype.card (Edge s r) = r * s * (2 * s + 1) := by
  have eq := (graph s r).inside_twice univ
  rw [inside_univ, card_univ] at eq
  have row (x : Vertex s) : ((graph s r).star univ x).card = 2 * r * s := degree r x
  simp_rw [row] at eq
  rw [sum_const, Nat.nsmul_eq_mul, card_univ, Fintype.card_fin] at eq
  nlinarith only [eq]

theorem index_lower (hs : 0 < s) (r : ℕ) :
    r * (2 * s + 1) ≤ (graph s r).index := by
  have odd : Odd (univ : Finset (Vertex s)).card := by
    rw [card_univ, Fintype.card_fin]
    exact ⟨s, rfl⟩
  have size : 3 ≤ (univ : Finset (Vertex s)).card := by
    rw [card_univ, Fintype.card_fin]
    omega
  have h := (graph s r).sparse_index univ odd size
  rw [inside_univ, card_univ, edges, card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 * s by omega)
  nlinarith only [h]

theorem chi_lower (hs : 0 < s) (r : ℕ) :
    (graph s r).delta + r ≤ (graph s r).chi := by
  rw [delta, show 2 * r * s + r = r * (2 * s + 1) by ring]
  exact (index_lower hs r).trans (graph s r).index_le_chi

end OddClique
end
end MultiTotal
