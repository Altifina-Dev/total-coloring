import MultiTransfer.Switch
import MultiPath.Labels
import TotalColoring.FlowMoves

/-!
## Edge names inserted by a simultaneous family of transfers

The same choice of name is used in both directions. Each incident
insertion is therefore determined by its jump on a unique track of
the color. A jump with no name leaves both endpoints uncovered.
-/

namespace MultiTotal.Walk

open Finset TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E C : Type} [DecidableEq V] {M : C → Finset V} {n : ℕ}
    {S : Finset V} {near : V → V → Prop}

theorem same_track {x : Index M → Pick V n}
    (safe : ∀ i j, i ≠ j → ¬conflict S near i (x i) j (x j))
    {i j : Index M} (eq : i.1 = j.1) {v : V} (hi : v ∈ track x i) (hj : v ∈ track x j) :
    i = j := by
  by_contra ne
  exact safe i j ne (.inl ⟨eq, v, hi, hj⟩)

variable [Fintype E] [DecidableEq E] (G : Graph V E) (R F : Finset E)
    (u : ℝ) (K : Matrix V V ℝ) (x : Index M → Pick V n)

def inserted (c : C) : Finset E :=
  univ.filter fun e => (∃ i : Index M, i.1 = c ∧ moves x i (G.a e) (G.b e)) ∧
    pick G R F u K (G.a e) (G.b e) = some e

theorem mem_inserted {c : C} {e : E} :
    e ∈ inserted G R F u K x c ↔
      (∃ i : Index M, i.1 = c ∧ moves x i (G.a e) (G.b e)) ∧
        pick G R F u K (G.a e) (G.b e) = some e := by
  rw [inserted, mem_filter, and_iff_right (mem_univ _)]

theorem inserted_subset (c : C) : inserted G R F u K x c ⊆ R \ F := by
  intro e he
  obtain ⟨hr, hf, _⟩ := pick_some G R F u K ((mem_inserted G R F u K x).mp he).2
  exact mem_sdiff.mpr ⟨hr, hf⟩

theorem inserted_witness {c : C} {a : V} {e : E}
    (h : e ∈ G.star (inserted G R F u K x c) a) :
    ∃ i : Index M, i.1 = c ∧ ∃ b, moves x i a b ∧ pick G R F u K a b = some e := by
  obtain ⟨he, inc⟩ := G.mem_star.mp h
  obtain ⟨⟨i, hi, jump⟩, name⟩ := (mem_inserted G R F u K x).mp he
  refine ⟨i, hi, ?_⟩
  rcases inc with rfl | rfl
  · exact ⟨G.b e, jump, name⟩
  · exact ⟨G.a e, Pick.jump_flip jump, (pick_symm G R F u K _ _).trans name⟩

theorem inserted_of_pick {i : Index M} {a b : V} {e : E}
    (jump : moves x i a b) (name : pick G R F u K a b = some e) :
    e ∈ G.star (inserted G R F u K x i.1) a := by
  rw [Graph.mem_star, mem_inserted]
  rcases pick_edge G R F u K name with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨⟨i, rfl, jump⟩, name⟩, .inl rfl⟩
  · exact ⟨⟨⟨i, rfl, Pick.jump_flip jump⟩, (pick_symm G R F u K _ _).trans name⟩, .inr rfl⟩

variable (simple : ∀ i, (track x i).Nodup)
    (safe : ∀ i j, i ≠ j → ¬conflict S near i (x i) j (x j))

include safe

theorem inserted_on {i : Index M} {a : V} {e : E} (seen : a ∈ track x i) :
    e ∈ G.star (inserted G R F u K x i.1) a ↔
      ∃ b, moves x i a b ∧ pick G R F u K a b = some e := by
  constructor
  · intro h
    obtain ⟨j, hj, b, step, name⟩ := inserted_witness G R F u K x h
    have eq := same_track safe hj (Pick.jump_mem step) seen
    subst j
    exact ⟨b, step, name⟩
  · rintro ⟨b, step, name⟩
    exact inserted_of_pick G R F u K x step name

theorem inserted_disjoint : Pairwise fun i j =>
    Disjoint (inserted G R F u K x i) (inserted G R F u K x j) := by
  intro c d ne
  refine disjoint_left.mpr fun e hc hd => ?_
  obtain ⟨⟨i, hi, left⟩, _⟩ := (mem_inserted G R F u K x).mp hc
  obtain ⟨⟨j, hj, right⟩, _⟩ := (mem_inserted G R F u K x).mp hd
  have eq := jumps_same safe left right
  subst j
  exact ne (hi.symm.trans hj)

include simple

theorem inserted_move {i : Index M} {a b : V} (step : moves x i a b) :
    (G.star (inserted G R F u K x i.1) a).Nonempty ↔ (pick G R F u K a b).isSome := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨v, move, name⟩ := (inserted_on G R F u K x safe (Pick.jump_mem step)).mp he
    rw [← Pick.jump_unique (simple i) move step, name]
    rfl
  · intro some
    cases name : pick G R F u K a b with
    | none => simp [name] at some
    | some e => exact ⟨e, inserted_of_pick G R F u K x step name⟩

theorem inserted_end_free (i : Index M) (long : (x i).2.isSome) :
    ¬(G.star (inserted G R F u K x i.1) (x i).1).Nonempty := by
  rintro ⟨e, he⟩
  have seen : (x i).1 ∈ track x i := Pick.end_mem _ _
  obtain ⟨b, step, _⟩ := (inserted_on G R F u K x safe seen).mp he
  exact (Pick.jump_iff (simple i) seen).mp ⟨b, step⟩ ⟨long, rfl⟩

theorem inserted_matching (c : C) : G.Matching (inserted G R F u K x c) := by
  intro a
  refine card_le_one.mpr fun e he f hf => ?_
  obtain ⟨i, hi, b, step, name⟩ := inserted_witness G R F u K x he
  obtain ⟨j, hj, v, move, other⟩ := inserted_witness G R F u K x hf
  have eq := same_track safe (hi.trans hj.symm) (Pick.jump_mem step) (Pick.jump_mem move)
  subst j
  rw [Pick.jump_unique (simple i) move step] at other
  exact Option.some.inj (name.symm.trans other)

theorem inserted_switch [Fintype V] [Fintype C] (U : C → Finset E)
    (old : ∀ c, G.Matching (U c)) (separate : Pairwise fun i j => Disjoint (U i) (U j))
    (avoid : ∀ c, Disjoint (U c) (R ∪ F))
    (closed : ∀ c, ∀ e ∈ U c, G.a e ∈ used x c ↔ G.b e ∈ used x c) :
    SwitchData G U (used x) (inserted G R F u K x) := by
  refine ⟨old, separate, closed, inserted_matching G R F u K x simple safe,
    inserted_disjoint G R F u K x safe, ?_, ?_⟩
  · intro i j
    refine disjoint_left.mpr fun e he hj => disjoint_left.mp (avoid j) hj ?_
    exact mem_union_left _ (mem_sdiff.mp (inserted_subset G R F u K x i he)).1
  · intro c e he
    obtain ⟨⟨i, hi, step⟩, _⟩ := (mem_inserted G R F u K x).mp he
    exact ⟨(mem_used x _ _).mpr ⟨i, hi, Pick.jump_mem step⟩,
      (mem_used x _ _).mpr ⟨i, hi, Pick.jump_mem (Pick.jump_flip step)⟩⟩

end
end MultiTotal.Walk
