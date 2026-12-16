import MultiRecolor.Result

/-!
The residual graph contains every name outside the final early matchings.
This includes edges omitted in earlier stages. We count the unused names
in any test set, then specialize to the full degree at a live vertex.
-/

namespace MultiTotal.Walk

open Finset TotalColoring.Oriented TotalColoring.Oriented.System
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype C] [Fintype E] [DecidableEq E]

def uncolored (Y : C → Finset E) : Finset E := univ \ univ.biUnion Y

variable {Y : C → Finset E}

theorem mem_uncolored {e : E} : e ∈ uncolored Y ↔ ∀ c, e ∉ Y c := by
  simp [uncolored]

theorem uncolored_sum (disj : Pairwise fun i j => Disjoint (Y i) (Y j)) (A : Finset E) :
    (uncolored Y ∩ A).card + (∑ c, (Y c ∩ A).card) = A.card := by
  have pair : (↑(univ : Finset C) : Set C).PairwiseDisjoint (fun c => Y c ∩ A) :=
    fun _ _ _ _ ne => (disj ne).mono inter_subset_left inter_subset_left
  have eq : uncolored Y ∩ A = A \ univ.biUnion (fun c => Y c ∩ A) := by
    ext e
    simp only [mem_sdiff, mem_inter, mem_uncolored, mem_biUnion, mem_univ, true_and]
    grind
  rw [eq, ← card_biUnion pair]
  apply card_sdiff_add_card_eq_card
  intro e he
  obtain ⟨_,_,ha⟩ := mem_biUnion.mp he
  exact (mem_inter.mp ha).2

theorem star_uncolored_sum (G : Graph V E) (disj : Pairwise fun i j => Disjoint (Y i) (Y j))
    (A : Finset E) (x : V) :
    (G.star (uncolored Y ∩ A) x).card + (∑ c, (G.star (Y c ∩ A) x).card) =
      (G.star A x).card := by
  have eq (W : Finset E) : G.star (W ∩ A) x = W ∩ G.star A x := by
    ext e
    simp only [Graph.mem_star, mem_inter, and_assoc]
  simp only [eq]
  exact uncolored_sum disj (G.star A x)

theorem uncolored_degree_sum (G : Graph V E) (disj : Pairwise fun i j => Disjoint (Y i) (Y j))
    (thin : ∀ c, G.Matching (Y c)) (x : V) :
    (G.star (uncolored Y) x).card + Fintype.card C = G.deg x + Round.missed G Y x := by
  have split : (G.star (uncolored Y) x).card + (∑ c, (G.star (Y c) x).card) = G.deg x := by
    simpa only [inter_univ, Graph.deg] using star_uncolored_sum G disj univ x
  have count : (∑ c, (G.star (Y c) x).card) + Round.missed G Y x = Fintype.card C := by
    have free : Round.missed G Y x = ∑ c, if G.star (Y c) x = ∅ then 1 else (0 : ℕ) := by
      simp [Round.missed]
      congr!
    rw [free, ← sum_add_distrib]
    calc
      _ = ∑ _c : C, 1 := by
        apply sum_congr rfl
        intro c _
        by_cases emp : G.star (Y c) x = ∅
        · simp [emp]
        have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr emp)
        have le := thin c x
        rw [ite_eq_right emp]
        omega
      _ = _ := by simp
  omega

variable {I Z J : Type} [Fintype I] [Fintype V] [DecidableEq V] [DecidableEq C]
    {G : Graph V E} {R F : Finset E} {U Y' : C → Finset E}
    {A B : I → Finset V} {S : Finset V} {m d : ℕ} {u θ δ ε ν : ℝ}
    {H : SimpleGraph Z} [DecidableRel H.Adj] {O : Finset Z} {L : Finset (Finset Z)}
    {j : Z ↪ V} {part : J → Finset V} {K : Trial V C m → Prop} {paint : V → Option C}
    (h : Painted G R F U Y Y' S A B u H O L j part d θ δ ε ν K paint)

include h

theorem Painted.protected_uncolored : F ⊆ uncolored Y' := by
  intro e he
  exact mem_uncolored.mpr fun c hc => disjoint_left.mp (h.protectedEdges c) hc he

theorem Painted.live_miss (v : V) (hv : v ∈ S) :
    Round.missed G Y' v = if paint v = none then 0 else 1 := by
  have eq : Round.missed G Y' v = (univ.filter fun c => paint v = some c).card := by
    unfold Round.missed
    apply congrArg Finset.card
    ext c
    simp only [mem_filter, h.label v hv c, not_nonempty_iff_eq_empty]
  rw [eq]
  cases paint v with
  | none => simp
  | some c =>
    have sing : (univ.filter fun t => some c = some t) = {c} := by
      ext t
      simp [eq_comm]
    rw [sing]
    simp

theorem Painted.live_degree_sum (v : V) (hv : v ∈ S) (reg : G.deg v = d) :
    (G.star (uncolored Y') v).card + Fintype.card C = d + (if paint v = none then 0 else 1) := by
  rw [uncolored_degree_sum G h.separate h.matchings, reg, h.live_miss v hv]

theorem Painted.live_degree (cap : Fintype.card C ≤ d) (v : V) (hv : v ∈ S)
    (reg : G.deg v = d) :
    (G.star (uncolored Y') v).card = d - Fintype.card C + Round.missed G Y' v := by
  have count := h.live_degree_sum v hv reg
  rw [h.live_miss v hv]
  omega

theorem Painted.live_free (v : V) (hv : v ∈ S) (reg : G.deg v = d) (free : paint v = none) :
    (G.star (uncolored Y') v).card = d - Fintype.card C := by
  have count := h.live_degree_sum v hv reg
  rw [ite_eq_left free] at count
  omega

theorem Painted.exterior_degree (x : Z) (hx : x ∈ O) (reg : G.deg (j x) = d)
    (free : paint (j x) = none) :
    (G.star (uncolored Y') (j x)).card = d - Fintype.card C :=
  h.live_free _ (h.live x hx) reg free

end
end MultiTotal.Walk
