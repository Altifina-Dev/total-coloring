import MultiMoving.ParityTracks
import TotalColoring.FlowCoreTerminals

/-! Transfers with no terminal in an ordinary core preserve the parity
of the number of its vertices covered by the matching. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.StoppedWalk TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [DecidableEq V] {G : Graph V E}

private theorem free_mod_two (Y : Finset V) (M : Finset E) :
    (∑ v, if ¬(G.star M v).Nonempty then mark Y v else 0) =
      (Y.card : ZMod 2) - ((Y.filter fun v => (G.star M v).Nonempty).card : ZMod 2) := by
  have eq : (univ.filter fun v => ¬(G.star M v).Nonempty).filter
      (fun x => x ∈ Y) = Y.filter (fun v => ¬(G.star M v).Nonempty) := by
    ext x
    simp [and_comm]
  unfold mark
  rw [← sum_filter, ← sum_filter, eq, sum_const, nsmul_eq_mul, mul_one,
    eq_sub_iff_add_eq, ← Nat.cast_add, add_comm, card_filter_add_card_filter_not]

variable [Fintype C] [DecidableEq E] {U : C → Finset E}
    {n : ℕ} {S : Finset V} {near : V → V → Prop}

private theorem parity_change {M : C → Finset V} {x : Index M → Pick V n}
    {added : C → Finset E} (data : SwitchData G U (used x) added)
    (safe : ∀ i j, i ≠ j → ¬conflict S near i (x i) j (x j))
    (Y : Finset V) (c : C)
    (old : ∀ i : Index M, i.1 = c → (∑ v ∈ (track x i).toFinset,
      if ¬(G.star (U i.1) v).Nonempty then mark Y v else 0) = 0)
    (fresh : ∀ i : Index M, i.1 = c → (∑ v ∈ (track x i).toFinset,
      if ¬(G.star (added i.1) v).Nonempty then mark Y v else 0) = 0) :
    (Y.filter fun v => (G.star (switched G U (used x) added c) v).Nonempty).card % 2 =
      (Y.filter fun v => (G.star (U c) v).Nonempty).card % 2 := by
  let W := switched G U (used x) added c
  let J := univ.filter fun i : Index M => i.1 = c
  let Z (i : Index M) := (track x i).toFinset
  let f (v : V) := (if ¬(G.star W v).Nonempty then mark Y v else 0) -
    (if ¬(G.star (U c) v).Nonempty then mark Y v else 0)
  have dis : (J : Set (Index M)).PairwiseDisjoint Z := by
    intro i hi j hj ne
    have col : i.1 = j.1 := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    exact disjoint_left.mpr fun _ left right => ne
      (same_track safe col (List.mem_toFinset.mp left) (List.mem_toFinset.mp right))
  have zero : ∑ v, f v = 0 := by
    calc
      _ = ∑ v ∈ J.biUnion Z, f v := by
        symm
        refine sum_subset (subset_univ _) ?_
        intro v _ out
        have unseen : v ∉ used x c := by
          intro hv
          obtain ⟨i, col, seen⟩ := (mem_used x c v).mp hv
          exact out (mem_biUnion.mpr
            ⟨i, mem_filter.mpr ⟨mem_univ _, col⟩, List.mem_toFinset.mpr seen⟩)
        simp only [f, W, data.outside unseen, sub_self]
      _ = ∑ i ∈ J, ∑ v ∈ Z i, f v := sum_biUnion dis
      _ = 0 := by
        refine sum_eq_zero fun i hi => ?_
        have col : i.1 = c := (mem_filter.mp hi).2
        have before := old i col
        have after := fresh i col
        rw [col] at before after
        have now : ∑ v ∈ Z i, (if ¬(G.star W v).Nonempty then mark Y v else 0) = 0 := by
          refine Eq.trans (sum_congr rfl ?_) after
          intro v hv
          rw [show G.star W v = _ from data.inside
            ((mem_used x c v).mpr ⟨i,col,List.mem_toFinset.mp hv⟩)]
        unfold f
        rw [sum_sub_distrib, now, before, sub_self]
  unfold f at zero
  rw [sum_sub_distrib, sub_eq_zero, free_mod_two, free_mod_two, sub_right_inj] at zero
  simpa only [ZMod.val_natCast] using congrArg ZMod.val zero

variable [Fintype I] [Fintype E] {R : Finset E}
    {A B : I → Finset V} {e : V → Option I}
    {d μ : ℕ} {u γ L ρ : ℝ} {T : Table (misses G U S) n}

local notation "K" => extra A B (remain (actual G R u))

theorem Mixed.parity (law : Shortcut.Mixed G R U S A B e u ρ T)
    (h : Data G R A B S d γ u L μ)
    (x : Index (misses G U S) → Pick V n)
    (pos : ∀ i, 0 < T.law.atom i (x i)) (simple : ∀ i, (track x i).Nodup)
    (safe : ∀ i j, i ≠ j → ¬conflict S near i (x i) j (x j))
    (data : SwitchData G U (used x) (inserted G R ∅ u (K) x))
    (k : I) (ord : B k = ∅) (c : C) (empty : (terminals x (A k ∪ B k) c).card = 0) :
    ((A k).filter fun v =>
      (G.star (switched G U (used x) (inserted G R ∅ u (K) x) c) v).Nonempty).card % 2 =
      ((A k).filter fun v => (G.star (U c) v).Nonempty).card % 2 := by
  have off (i : Index (misses G U S)) (col : i.1 = c) : (x i).1 ∉ A k := by
    intro hit
    have mem := (mem_terminals x (A k ∪ B k) c i).mpr ⟨col,mem_union_left _ hit⟩
    exact (card_pos.mpr ⟨i,mem⟩).ne' empty
  exact parity_change data safe (A k) c
    (fun i col => law.old_parity h.zones data.old x pos simple k ord i (off i col))
    (fun i col => law.new_parity h x pos simple safe k ord i (off i col))

end
end MultiTotal.Shortcut
