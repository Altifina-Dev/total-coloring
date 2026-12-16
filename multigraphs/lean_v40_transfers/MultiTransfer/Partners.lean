import MultiTransfer.Support
import TotalColoring.FlowMoves
import TotalColoring.SwitchDiscrepancy

/-! Every transfer contains both ends of each old matching name it
visits. A shortcut across a paired core contributes zero signed sum. -/

namespace MultiTotal.Walk

open Finset TotalColoring.StoppedWalk TotalColoring.Flow TotalColoring.Oriented.System
open scoped Classical
noncomputable section

variable {V E I C : Type} [DecidableEq V] {A B : I → Finset V} {S : Finset V}

theorem Zones.sign_cancel (z : Zones A B S) {j : I} {x y : V}
    (cross : (x ∈ A j ∧ y ∈ B j) ∨ (x ∈ B j ∧ y ∈ A j)) (k : I) :
    sign (A k) (B k) x + sign (A k) (B k) y = 0 := by
  by_cases eq : j = k
  · subst k
    rcases cross with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · have a := disjoint_left.mp (z.ab j) hx
      have b := disjoint_right.mp (z.ab j) hy
      simp [sign, hx, hy, a, b]
    · have a := disjoint_right.mp (z.ab j) hx
      have b := disjoint_left.mp (z.ab j) hy
      simp [sign, hx, hy, a, b]
  have out := disjoint_left.mp (z.dis j k eq)
  have hx := out (mem_union.mpr (cross.imp And.left And.left))
  have hy := out (mem_union.mpr (cross.symm.imp And.right And.right))
  rw [sign_outside _ _ _ hx, sign_outside _ _ _ hy, zero_add]

variable [Fintype V] [Fintype I] [Fintype E] [DecidableEq E]
    {G : Graph V E} {R F D : Finset E} {a : E}

omit [DecidableEq V] in
private theorem partner_pair (hm : G.Matching D) (ha : a ∈ D)
    {x y : V} (pos : 0 < matchMatrix G D A B x y) :
    (G.a a = x ∨ G.a a = y) ↔ (G.b a = x ∨ G.b a = y) := by
  have both (hit : G.Inc x a ∨ G.Inc y a) :
      (G.a a = x ∨ G.a a = y) ∧ (G.b a = x ∨ G.b a = y) := by
    rcases match_support G D A B hm x y pos with ⟨f, ⟨hd,hb⟩, _⟩ | ⟨fx,fy,_⟩
    · simp only [Graph.bundle, mem_filter, mem_univ, true_and] at hb
      have eq : a = f := by
        rcases hit with h | h
        · exact card_le_one.mp (hm x) _ (G.mem_star.mpr ⟨ha,h⟩)
            _ (G.mem_star.mpr ⟨hd,hb.2.1⟩)
        · exact card_le_one.mp (hm y) _ (G.mem_star.mpr ⟨ha,h⟩)
            _ (G.mem_star.mpr ⟨hd,hb.2.2⟩)
      subst f
      grind [Graph.Inc]
    · rcases hit with h | h
      · exact (not_nonempty_iff_eq_empty.mpr fx ⟨a,G.mem_star.mpr ⟨ha,h⟩⟩).elim
      exact (not_nonempty_iff_eq_empty.mpr fy ⟨a,G.mem_star.mpr ⟨ha,h⟩⟩).elim
  exact ⟨fun h => (both (h.imp Or.inl Or.inl)).2, fun h => (both (h.imp Or.inr Or.inr)).1⟩

omit [DecidableEq V] in
private theorem partner_tail (hm : G.Matching D) (ha : a ∈ D)
    {Q : Matrix V V ℝ} {x y : V} {s : List V}
    (alt : Alternates (matchMatrix G D A B) Q x y s) :
    G.a a ∈ s ↔ G.b a ∈ s := by
  induction alt with
  | last step => simpa only [List.mem_cons, List.not_mem_nil, or_false] using partner_pair hm ha step
  | step step _ _ ih =>
    simp only [List.mem_cons, ← or_assoc]
    exact or_congr (partner_pair hm ha step) ih

variable {U : C → Finset E} {e : V → Option I} {n : ℕ} {u ρ : ℝ}
    {T : Table (misses G U S) n} (law : Mixed G R F U S A B e u ρ T)

include law

theorem Mixed.pick_closed (hm : ∀ c, G.Matching (U c))
    (i : Index (misses G U S)) (w : Pick V n) (pos : 0 < T.law.atom i w)
    (a : E) (ha : a ∈ U i.1) :
    G.a a ∈ i.2.val :: Pick.tail w ↔ G.b a ∈ i.2.val :: Pick.tail w := by
  have free (v : V) (h : ¬(G.star (U i.1) v).Nonempty) : G.a a ≠ v ∧ G.b a ≠ v :=
    ⟨fun ha' => h ⟨a,G.mem_star.mpr ⟨ha,Or.inl ha'⟩⟩,
      fun hb' => h ⟨a,G.mem_star.mpr ⟨ha,Or.inr hb'⟩⟩⟩
  obtain ⟨nx,ny⟩ := free _ (mem_filter.mp i.2.property).2
  simp only [List.mem_cons, nx, ny, false_or]
  obtain ⟨v,_|r⟩ := w
  · obtain ⟨ax,bx⟩ := free _ (law.short_support i (v,none) pos rfl).2.1
    exact iff_of_false (mt List.mem_singleton.mp ax) (mt List.mem_singleton.mp bx)
  exact partner_tail (hm i.1) ha (law.legal i.1 i.2.val v r pos).1.rest

theorem Mixed.closed [Fintype C] (hm : ∀ c, G.Matching (U c))
    (x : Index (misses G U S) → Pick V n) (pos : ∀ i, 0 < T.law.atom i (x i)) :
    ∀ c, ∀ a ∈ U c, G.a a ∈ used x c ↔ G.b a ∈ used x c := by
  intro c a ha
  rw [mem_used, mem_used]
  constructor
  · rintro ⟨i,rfl,hi⟩
    exact ⟨i,rfl,(law.pick_closed hm i (x i) (pos i) a ha).mp hi⟩
  · rintro ⟨i,rfl,hi⟩
    exact ⟨i,rfl,(law.pick_closed hm i (x i) (pos i) a ha).mpr hi⟩

end
end MultiTotal.Walk
