import MultiMain.StageExchange
import MultiRestore.Erasure

/-! Activating previously unused names realizes the virtual exchange
within a fixed graph. Only the degree of the inserted set is needed
for the local degree and cost identities. -/

namespace MultiTotal.Switch

open Finset Stage TotalColoring.Split
open scoped Classical

variable {V E F : Type} [DecidableEq E]

theorem activate_disjoint (C S K U : Finset E) (dis : Disjoint C S) (_sub : U ⊆ S) :
    Disjoint ((C \ K) ∪ U) (S \ U) := by
  apply disjoint_left.mpr
  intro e he hs
  obtain ⟨hit,off⟩ := mem_sdiff.mp hs
  rcases mem_union.mp he with old | new
  · exact disjoint_left.mp dis (mem_sdiff.mp old).1 hit
  · exact off new

theorem activate_subset (C S K U : Finset E) (sub : U ⊆ S) :
    ((C \ K) ∪ U) ∪ (S \ U) ⊆ C ∪ S := by
  intro e he
  rcases mem_union.mp he with active | unused
  · rcases mem_union.mp active with old | new
    · exact mem_union_left _ (mem_sdiff.mp old).1
    · exact mem_union_right _ (sub new)
  · exact mem_union_right _ (mem_sdiff.mp unused).1

private theorem star_join (G : Graph V E) {L U : Finset E} (dis : Disjoint L U) (x : V) :
    (G.star (L ∪ U) x).card = (G.star L x).card + (G.star U x).card := by
  unfold Graph.star
  rw [filter_union]
  exact card_union_of_disjoint
    (dis.mono (filter_subset (G.Inc x) L) (filter_subset (G.Inc x) U))

variable [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} {X : Graph V F}
    {C K U A D : Finset E} {Q : V → Finset E} {r m : V → ℕ} {d : ℕ}

theorem activate_degree (ex : Exchange G C Q K X r) (fresh : Disjoint C U)
    (added : ∀ x, (G.star U x).card = X.deg x) (x : V) {t : ℕ}
    (reg : (G.star C x).card + (incoming G Q x \ Q x).card = t) :
    (G.star ((C \ K) ∪ U) x).card + r x = t := by
  have dis : Disjoint (C \ K) U := fresh.mono_left sdiff_subset
  rw [star_join G dis,added,add_assoc,ex.balance]
  have sub := Factor.star_sub G ex.sub x
  omega

theorem activate_cost (ex : Exchange G C Q K X r) (_fresh : Disjoint C U)
    (added : ∀ x, (G.star U x).card = X.deg x) (a : Erasure G A D m d Q)
    (eq : C = A \ univ.biUnion Q) (small : ∀ x, (m x:ℝ) ≤ 18*err d) (x : V) :
    ((G.star (univ.biUnion Q ∪ K) x).card:ℝ) + (G.star U x).card + r x ≤ 22*err d+2 := by
  have dis : Disjoint (univ.biUnion Q) K := by
    refine disjoint_left.mpr fun e he hk => ?_
    have old := ex.sub hk
    rw [eq] at old
    exact (mem_sdiff.mp old).2 he
  have left : ((incoming G Q x \ Q x).card:ℝ) ≤ (incoming G Q x).card :=
    Nat.cast_le.mpr (card_le_card sdiff_subset)
  have one : ((G.star K x).card:ℝ) ≤ 1 := by exact_mod_cast ex.matching x
  rw [star_join G dis,added,add_assoc,← Nat.cast_add,ex.balance,Nat.cast_add,Nat.cast_add]
  linarith only [Restore.erase_bound a x (small x),left,a.bound x,one]

end MultiTotal.Switch
