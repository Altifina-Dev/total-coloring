import MultiMoving.ParitySum
import MultiMoving.Jumps
import MultiTransfer.Insert
import Mathlib.Data.ZMod.Basic

/-! At an ordinary core a shortcut contributes either two free vertices
or none. On a transfer ending elsewhere, both the old and new free
vertices in the core therefore have zero sum modulo two. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.StoppedWalk TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [DecidableEq V]
    {A B : I → Finset V} {S : Finset V}

def mark (Y : Finset V) (x : V) : ZMod 2 := if x ∈ Y then 1 else 0

theorem Link.parity {j : I} {x y : V} (h : Link A B j x y)
    (z : Zones A B S) (k : I) (ord : B k = ∅) :
    mark (A k) x + mark (A k) y = 0 := by
  by_cases eq : j = k
  · subst j
    have left := h.start
    have right := h.reverse.start
    rw [ord,union_empty] at left right
    rw [mark,mark,ite_eq_left left,ite_eq_left right]
    decide
  have out := disjoint_left.mp (z.dis j k eq)
  have left : x ∉ A k := fun hx => out h.start (mem_union_left _ hx)
  have right : y ∉ A k := fun hy => out h.reverse.start (mem_union_left _ hy)
  simp [mark,left,right]

variable [Fintype V] [Fintype I] [Fintype E] [DecidableEq E]
    {G : Graph V E} {R : Finset E} {U : C → Finset E} {e : V → Option I}
    {d n μ : ℕ} {u γ L ρ : ℝ} {T : Table (misses G U S) n}
    {near : V → V → Prop}

theorem Mixed.old_parity (law : Shortcut.Mixed G R U S A B e u ρ T) (z : Zones A B S)
    (hm : ∀ c, G.Matching (U c)) (x : Index (misses G U S) → Pick V n)
    (pos : ∀ i, 0 < T.law.atom i (x i)) (simple : ∀ i, (track x i).Nodup)
    (k : I) (ord : B k = ∅) (i : Index (misses G U S)) (off : (x i).1 ∉ A k) :
    (∑ v ∈ (track x i).toFinset, if ¬(G.star (U i.1) v).Nonempty then
        mark (A k) v else 0) = 0 := by
  have zero : mark (A k) i.2.val = 0 := ite_eq_right fun hit =>
    z.out _ (mem_filter.mp i.2.property).1 k (mem_union_left _ hit)
  obtain ⟨fresh,nd⟩ := List.nodup_cons.mp (simple i)
  rw [track,List.toFinset_cons,sum_insert (mt List.mem_toFinset.mp fresh),zero,ite_self,zero_add]
  have hi := pos i
  generalize x i = w at hi nd off ⊢
  obtain ⟨y,_|r⟩ := w
  · change y ∉ A k at off
    simp [Pick.tail,mark,off]
  have alt := (law.legal i.1 i.2.val y r hi).1.rest
  refine alternating_sum alt nd _ ?_
  intro v w step
  rcases matching_support G (U i.1) A B (hm i.1) v w step with
    ⟨a, ⟨ha,hb⟩, _⟩ | ⟨fv,fw,j,cross⟩
  · simp only [Graph.bundle, mem_filter, mem_univ, true_and] at hb
    have mv : (G.star (U i.1) v).Nonempty := ⟨a,G.mem_star.mpr ⟨ha,hb.2.1⟩⟩
    have mw : (G.star (U i.1) w).Nonempty := ⟨a,G.mem_star.mpr ⟨ha,hb.2.2⟩⟩
    simp [mv,mw]
  rw [ite_eq_left (not_nonempty_iff_eq_empty.mpr fv),
    ite_eq_left (not_nonempty_iff_eq_empty.mpr fw)]
  exact Link.parity (j := j) cross z k ord

local notation "K" => extra A B (remain (actual G R u))

theorem Mixed.new_parity (law : Shortcut.Mixed G R U S A B e u ρ T)
    (h : Data G R A B S d γ u L μ)
    (x : Index (misses G U S) → Pick V n)
    (pos : ∀ i, 0 < T.law.atom i (x i)) (simple : ∀ i, (track x i).Nodup)
    (safe : ∀ i j, i ≠ j → ¬conflict S near i (x i) j (x j))
    (k : I) (ord : B k = ∅) (i : Index (misses G U S)) (off : (x i).1 ∉ A k) :
    (∑ v ∈ (track x i).toFinset, if ¬(G.star (inserted G R ∅ u (K) x i.1) v).Nonempty then
        mark (A k) v else 0) = 0 := by
  let f (v : V) := if ¬(G.star (inserted G R ∅ u (K) x i.1) v).Nonempty then
    mark (A k) v else 0
  have cancel (v w : V) (step : moves x i v w) : f v + f w = 0 := by
    have rev : moves x i w v := Pick.jump_flip step
    unfold f
    have left := inserted_move G R ∅ u (K) x simple safe step
    have right := inserted_move G R ∅ u (K) x simple safe rev
    rw [pick_symm G R ∅ u (K) w v] at right
    simp only [left,right]
    cases he : pick G R ∅ u (K) v w with
    | none =>
      obtain ⟨j,cross⟩ := law.shortcut h i (x i) (pos i) step he
      simpa using cross.parity h.zones k ord
    | some => simp
  refine (jump_sum (simple i) f cancel).trans ?_
  simp [f,mark,off]

end
end MultiTotal.Shortcut
