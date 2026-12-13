import TotalColoring.Encounter
import TotalColoring.RouteEnds
import Mathlib.Data.List.Chain

/-!
# Counting short routes through a prescribed vertex

A list of visited vertices recovers the ordered jumps, both endpoints
and the length index. Split the list at the prescribed vertex and
reverse the initial segment. Each segment now grows from a known
vertex and uses only the choices in a single row at every step.
-/

namespace TotalColoring.Oriented.System

open Finset StoppedWalk
noncomputable section

variable {V C : Type} {n : ℕ}

private theorem vertices_unique (k : ℕ) {x y u v : V} {s t : Jumps V k}
    (eq : vertices k x y s = vertices k u v t) : x = u ∧ y = v ∧ s = t := by
  induction k generalizing x y u v with
  | zero =>
    simp only [vertices, List.cons.injEq] at eq
    exact ⟨eq.1, eq.2.1, Subsingleton.elim _ _⟩
  | succ k ih =>
    rw [vertices, vertices] at eq
    obtain ⟨hx, h⟩ := List.cons.inj eq
    obtain ⟨hz, h⟩ := List.cons.inj h
    obtain ⟨hw, hy, ht⟩ := ih h
    refine ⟨hx, hy, ?_⟩
    funext i
    cases i using Fin.cases with
    | zero => exact Prod.ext hz hw
    | succ i => exact congrFun ht i

def routeList (q : Trial V C n) :=
  vertices (q.2.2.2.1.val + 2) q.2.1 q.2.2.1 q.2.2.2.2

theorem routeList_unique {q r : Trial V C n} (colour : q.1 = r.1)
    (eq : routeList q = routeList r) : q = r := by
  obtain ⟨j, x, y, i, s⟩ := q
  obtain ⟨l, u, v, k, t⟩ := r
  change j = l at colour
  change vertices (i.val + 2) x y s = vertices (k.val + 2) u v t at eq
  have length := congrArg List.length eq
  rw [vertices_length, vertices_length] at length
  have hi : i = k := Fin.ext (by omega)
  subst k
  obtain ⟨rfl, rfl, rfl⟩ := vertices_unique _ eq
  subst l
  rfl

theorem routeList_length (q : Trial V C n) : (routeList q).length ≤ 2 * n + 4 := by
  rw [routeList, vertices_length]
  have := q.2.2.2.1.isLt
  omega

variable [DecidableEq V] (adj : V → Finset V)

/-- Lists of at most k further vertices reachable from x. -/
def continuations : ℕ → V → Finset (List V)
  | 0, _ => {[]}
  | k + 1, x => insert [] ((adj x).biUnion fun y =>
      (continuations k y).image (List.cons y))

theorem mem_continuations {k : ℕ} {x : V} {s : List V} (len : s.length ≤ k)
    (chain : (x :: s).IsChain (fun u v => v ∈ adj u)) : s ∈ continuations adj k x := by
  induction k generalizing x s with
  | zero =>
    have : s = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    simp [this, continuations]
  | succ k ih =>
    rw [continuations]
    cases s with
    | nil => exact mem_insert_self _ _
    | cons y s =>
      obtain ⟨edge, rest⟩ := List.isChain_cons_cons.mp chain
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨y, edge, mem_image.mpr
        ⟨s, ih (Nat.le_of_succ_le_succ len) rest, rfl⟩⟩)

theorem continuations_bound {B : ℕ} (size : ∀ x, (adj x).card ≤ B) (k : ℕ) (x : V) :
    (continuations adj k x).card ≤ (B + 1) ^ k := by
  induction k generalizing x with
  | zero => simp [continuations]
  | succ k ih =>
    rw [continuations, pow_succ', add_mul, one_mul]
    refine (card_insert_le _ _).trans (Nat.add_le_add ?_ (by exact Nat.one_le_pow _ _ (by omega)))
    refine card_biUnion_le.trans (le_trans ?_ (Nat.mul_le_mul_right _ (size x)))
    simpa only [sum_const, smul_eq_mul] using
      sum_le_sum (s := adj x) (fun y _ =>
        (card_image_le (s := continuations adj k y) (f := List.cons y)).trans (ih y))

/-- The two lengths sum to at most L. Group by the length before x. -/
def throughLists (L : ℕ) (x : V) :=
  (range (L + 1)).biUnion fun k =>
    (continuations adj k x ×ˢ continuations adj (L - k) x).image
      (fun z => z.1.reverse ++ x :: z.2)

theorem mem_throughLists (symm : ∀ u v, v ∈ adj u → u ∈ adj v) {L : ℕ} {x : V}
    {s : List V} (hit : x ∈ s) (len : s.length ≤ L + 1)
    (chain : s.IsChain (fun u v => v ∈ adj u)) : s ∈ throughLists adj L x := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hit
  rw [List.length_append, List.length_cons] at len
  obtain ⟨before, after⟩ := List.isChain_split.mp chain
  have backward : (a ++ [x]).reverse.IsChain (fun u v => v ∈ adj u) :=
    List.isChain_reverse.mpr (before.imp symm)
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at backward
  refine mem_biUnion.mpr ⟨a.length, mem_range.mpr (by omega), mem_image.mpr
    ⟨(a.reverse, b), mem_product.mpr ⟨?_, ?_⟩, by simp⟩⟩
  · exact mem_continuations adj (List.length_reverse.le) backward
  · exact mem_continuations adj (by dsimp only; omega) after

theorem throughLists_bound {B : ℕ} (size : ∀ x, (adj x).card ≤ B) (L : ℕ) (x : V) :
    (throughLists adj L x).card ≤ (L + 1) * (B + 1) ^ L := by
  refine card_biUnion_le.trans ?_
  have h : (L + 1) * (B + 1) ^ L = ∑ _k ∈ range (L + 1), (B + 1) ^ L := by
    rw [sum_const, card_range, smul_eq_mul]
  rw [h]
  apply sum_le_sum
  intro k hk
  refine card_image_le.trans ?_
  rw [card_product]
  refine (Nat.mul_le_mul (continuations_bound adj size k x)
    (continuations_bound adj size (L - k) x)).trans ?_
  rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]

end

end TotalColoring.Oriented.System
