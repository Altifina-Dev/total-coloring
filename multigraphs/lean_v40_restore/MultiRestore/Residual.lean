import MultiFactors.Estimates
import MultiTotalNext.RoundStageResidual

/-! The regular degree after retaining the temporary trim.
Adapt the named-star identity from Picked.degrees to the regular
subset. An auxiliary pair at representatives has no regular end. -/

namespace MultiTotal.Restore

open Finset Stage TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V]

section Star

variable {G : Graph V E} {R : Finset V} {r : ℕ}

def need (G : Graph V E) (R : Finset V) (M : Fin r → Finset E) (x : V) :=
  if x ∈ R then Round.missed G M x else 0

theorem need_le (M : Fin r → Finset E) (x : V) : need G R M x ≤ r := by
  unfold need
  split
  · exact (card_filter_le _ _).trans (by rw [card_univ,Fintype.card_fin])
  · exact Nat.zero_le _

omit [DecidableEq V] in
theorem hit_count [DecidableEq E] {M : Fin r → Finset E}
    (good : ∀ i, G.Matching (M i))
    (sep : Pairwise fun i j => Disjoint (M i) (M j)) (x : V) :
    (G.star (univ.biUnion M) x).card + Round.missed G M x = r := by
  have pair : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      (fun i => G.star (M i) x) :=
    fun _ _ _ _ ne => (sep ne).mono (filter_subset _ _) (filter_subset _ _)
  have hits : (G.star (univ.biUnion M) x).card = ∑ i, (G.star (M i) x).card := by
    unfold Graph.star
    rw [filter_biUnion]
    exact card_biUnion pair
  have eq : (G.star (univ.biUnion M) x).card + Round.missed G M x = r := by
    have adjust : Round.missed G M x =
        ∑ i, if G.star (M i) x = ∅ then 1 else (0 : ℕ) := by
      simp [Round.missed]
      congr!
    rw [hits, adjust, ← sum_add_distrib]
    calc
      _ = ∑ _i : Fin r, 1 := by
        apply sum_congr rfl
        intro i _
        have le := good i x
        by_cases emp : G.star (M i) x = ∅
        · simp [emp]
        have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr emp)
        rw [ite_eq_right emp]
        omega
      _ = _ := by simp
  exact eq

end Star

open Division Division.Frame

variable {J C : Type} {p q k g N : ℕ} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {P : Plan G J p} {Z : Frame P C}
    {A : Finset E} {F : Fin q → Finset E} {H : Finset (Finset V)}
    {W U : Finset (Finset E)} (s : Z.Selection F k N H W U)

theorem residual (h : Z.Supply A F k) (qg : q ≤ g) (x : V) (hx : x ∈ P.X ∪ P.W)
    (reg : (G.star A x).card = g) :
    (G.star (A \ univ.biUnion s.kept) x).card = g - q + need G (P.X ∪ P.W) s.kept x := by
  have sub : univ.biUnion s.kept ⊆ A := by
    intro e he
    obtain ⟨i,_,hit⟩ := mem_biUnion.mp he
    exact h.sub i ((s.good i).1 hit)
  have hits := hit_count (fun i => (s.good i).2) s.separate x
  have balance := Factor.star_sub G sub x
  rw [reg] at balance
  rw [need,ite_eq_left hx]
  omega

theorem need_sum (h : Z.Supply A F k) (B : Finset V) (hb : B ∈ H) (sub : B ⊆ P.X ∪ P.W) :
    |(∑ x ∈ B, (need G (P.X ∪ P.W) s.kept x:ℝ)) - q*((B.card:ℝ)/Z.n)| ≤ 17*err Z.D := by
  refine le_trans (le_of_eq ?_) (s.missed h hb sub)
  rw [← Round.missed_sum]
  have eq : (∑ x ∈ B, (need G (P.X ∪ P.W) s.kept x:ℝ)) =
      ∑ x ∈ B, (Round.missed G s.kept x:ℝ) := by
    exact sum_congr rfl fun x hx => by rw [need,ite_eq_left (sub hx)]
  rw [eq]

end
end MultiTotal.Restore
