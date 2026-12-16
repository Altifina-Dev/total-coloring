import MultiInputs.Volume
import MultiRestriction.Hits
import MultiMain.PortTally

/-! Port counts on projections of the matching family. The spanning
set is the full padded host, so the earlier port tally applies with
no added edges. -/

namespace MultiTotal.Accounting

open Finset Graph TotalColoring.Host Stage
open scoped Classical
noncomputable section

variable {V E I J : Type} [Fintype E] {P : Parts I V} {N d t : ℕ}

private def keep (V E : Type) [Fintype E] :
    E ↪ (↥(univ : Finset E) ⊕ ↥(⊥ : SimpleGraph V).edgeSet) where
  toFun e := .inl ⟨e,mem_univ _⟩
  inj' _ _ h := congrArg Subtype.val (Sum.inl.inj h)

private theorem keep_star (H : Graph V E) (M : Finset E) (x : V) :
    (((H.spanning univ).overlay (simpleNames (⊥ : SimpleGraph V))).star
      (M.map (keep V E)) x).card = (H.star M x).card := by
  unfold Graph.star
  rw [filter_map]
  exact card_map (s := _) (keep V E)

private theorem keep_disjoint (M : Fin t → Finset E) [DecidableEq E] (S : Finset E)
    (dis : Pairwise fun i j => Disjoint (M i) (M j)) :
    Pairwise fun i j => Disjoint ((M i \ S).map (keep V E)) ((M j \ S).map (keep V E)) := by
  intro i j ne
  refine disjoint_left.mpr fun e hi hj => ?_
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
  obtain ⟨y,hy,eq⟩ := mem_map.mp hj
  have same := (keep V E).injective eq
  subst y
  exact disjoint_left.mp (dis ne) (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1

variable [Fintype V] (C : Grouping P J) (G : Graph V E) (Q : G.PadGraphs C.pads N d)
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (M : Fin t → Finset (G.padHost C.pads Q).EdgeType)

def portHits (i : C.K) : ℝ :=
  Restriction.hits (G.padHost C.pads Q) (fun c => M c \ G.virt C.pads Q) (ports G C.pads N d i)

theorem port_nonneg (i : C.K) : 0 ≤ portHits C G Q M i := by
  unfold portHits Restriction.hits
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _

private theorem kept_old (c : Fin t) :
    ∀ e ∈ (M c \ G.virt C.pads Q).map (keep (G.PadVertex C.pads N d) _),
      ∃ s : ↥(univ : Finset (G.padHost C.pads Q).EdgeType), e = Sum.inl s ∧ s.val.isLeft := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := mem_map.mp he
  refine ⟨⟨a,mem_univ _⟩,rfl,?_⟩
  rcases a with a | b
  · exact rfl
  · exact ((mem_sdiff.mp ha).2 (G.virt_right C.pads Q b)).elim

theorem port_opposite (i : C.K) :
    portHits C G Q M i = portHits C G Q M (C.pads.opposite i) := by
  unfold portHits Restriction.hits
  refine sum_congr rfl fun c _ => ?_
  have eq := port_tally G C.pads Q ⊥ univ _ (kept_old C G Q M c) i
  simp only [keep_star] at eq
  rw [← Nat.cast_sum,← Nat.cast_sum]
  exact congrArg Nat.cast eq

theorem port_le (dis : Pairwise fun i j => Disjoint (M i) (M j)) (dp : 0 < d) (i : C.K) :
    portHits C G Q M i ≤ 2*(d:ℝ) := by
  have bound := port_total G C.pads Q ⊥ univ _ (keep_disjoint M (G.virt C.pads Q) dis)
    (kept_old C G Q M) dp i
  simp only [keep_star] at bound
  unfold portHits Restriction.hits
  simp only [← Nat.cast_sum]
  exact_mod_cast bound

end
end MultiTotal.Accounting
