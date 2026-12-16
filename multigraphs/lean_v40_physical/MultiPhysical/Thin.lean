import MultiPhysical.Union

/-! Retain only the prescribed original names and the private pairs.
Away from both padding shores, a vertex keeping all its incident
names has exactly the same number of misses. -/

namespace MultiTotal.Physical

open Finset Division Iteration
open scoped Classical
noncomputable section

variable {V E I J C : Type} {t : ℕ}

def cut (M : Fin t → Finset E) (K : Finset E) (c : Fin t) :=
  (M c).filter (· ∈ K)

theorem mem_cut {M : Fin t → Finset E} {K : Finset E} {c : Fin t} {e : E} :
    e ∈ cut M K c ↔ e ∈ M c ∧ e ∈ K := mem_filter

def emptyPairs (V : Type) (t : ℕ) : Fin t → Finset (V × V) := fun _ => ∅

theorem empty_ne (V : Type) (t : ℕ) :
    ∀ c x y, (x,y) ∈ emptyPairs V t c → x ≠ y :=
  fun _ _ _ mem => (notMem_empty _ mem).elim

variable {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [Fintype E] {T : Frame P C}
    {L Z : I → Finset V} {A : Finset E}
    {M : Fin t → Finset E} {D F : Fin t → Finset (V × V)}
    (h : Restriction.Family T L Z A M D F) (K : Finset E)

include h

theorem private_ne : ∀ c x y, (x,y) ∈ D c → x ≠ y :=
  fun c x y mem => (h.pairs c x y mem).1

theorem degree (c : Fin t) (x : V) :
    (G.star (cut M K c) x).card + (pairStar (D c) x).card +
      (pairStar (emptyPairs V t c) x).card ≤ 1 := by
  refine le_trans ?_ (h.degree c x)
  refine Nat.add_le_add (Nat.add_le_add_right (card_le_card ?_) _) (card_le_card ?_)
  · intro e he
    obtain ⟨mem,inc⟩ := G.mem_star.mp he
    exact G.mem_star.mpr ⟨(mem_cut.mp mem).1,inc⟩
  · simp [pairStar,emptyPairs]

def coloring (h : Restriction.Family T L Z A M D F) (K : Finset E) :=
  paint G (cut M K) D (emptyPairs V t) (private_ne h) (empty_ne V t) (degree h K)

theorem no_fresh (x : V) (away : ∀ i, x ∉ L i ∪ Z i) (c : Fin t) :
    pairStar (F c) x = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro ⟨a,b⟩ mem
  obtain ⟨pair,endpt⟩ := mem_filter.mp mem
  obtain ⟨i,side⟩ := (h.fresh c a b pair).2
  apply away i
  change a = x ∨ b = x at endpt
  rw [mem_union]
  rcases endpt with rfl | rfl <;> tauto

theorem same_free_sum (S : Finset V)
    (all : ∀ x ∈ S, ∀ e, G.Inc x e → e ∈ K)
    (away : ∀ x ∈ S, ∀ i, x ∉ L i ∪ Z i) :
    (∑ x ∈ S, ((coloring h K).freeCount x : ℝ)) = Restriction.misses G M D F S := by
  rw [coloring,free_sum]
  unfold Restriction.misses
  refine sum_congr rfl fun c _ => sum_congr rfl fun x hx => ?_
  have eq : G.star (cut M K c) x = G.star (M c) x := by
    ext e
    rw [Graph.mem_star,Graph.mem_star,mem_cut]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,all x hx e h.2⟩,h.2⟩⟩
  rw [eq,no_fresh h x (away x hx) c]
  simp [emptyPairs,pairStar]

theorem same_free (x : V) (all : ∀ e, G.Inc x e → e ∈ K)
    (away : ∀ i, x ∉ L i ∪ Z i) :
    ((coloring h K).freeCount x : ℝ) = Restriction.misses G M D F {x} := by
  simpa only [sum_singleton] using same_free_sum h K {x}
    (by simpa only [mem_singleton,forall_eq] using all)
    (by simpa only [mem_singleton,forall_eq] using away)

end
end MultiTotal.Physical
