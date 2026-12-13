import TotalColoring.SlotsPairedMatching

/-!
# Greedy selection with a cap on each color

Keep a partial coloring of the selected objects, then choose any new
object with sufficiently few conflicts among them. This works both for
the graph of conflicting pairs and for an independent part.
-/

namespace TotalColoring.Paired

open Finset SimpleGraph
open scoped Classical

variable {X C : Type*} [DecidableEq X] [DecidableEq C] [Fintype C] [Nonempty C]

structure Good (S : Finset X) (palette : Finset C) (ban : X → Finset C)
    (rel : X → X → Prop) (v : ℕ) (f : X → C) : Prop where
  allowed : ∀ x ∈ S, f x ∈ palette ∧ f x ∉ ban x
  proper : ∀ x ∈ S, ∀ y ∈ S, rel x y → f x ≠ f y
  cap : ∀ c, (S.filter fun x => f x = c).card ≤ v

theorem greedy (pool : Finset X) (palette : Finset C) (ban : X → Finset C)
    (rel : X → X → Prop) [DecidableRel rel] (symm : ∀ x y, rel x y → rel y x)
    (irrf : ∀ x ∈ pool, ¬rel x x) {k v : ℕ} (two : 0 < v) {b h z : ℝ}
    (few : ∀ x ∈ pool, ((ban x).card : ℝ) ≤ b)
    (can : ∀ S ⊆ pool, S.card < k → ∃ x ∈ pool \ S,
      ((S.filter (rel x)).card : ℝ) ≤ h)
    (room : b + h + z < palette.card) (budget : (pool.card : ℝ) ≤ z * v) :
    ∃ S ⊆ pool, S.card = k ∧ ∃ f : X → C, Good S palette ban rel v f := by
  suffices ∀ t ≤ k, ∃ S ⊆ pool, S.card = t ∧ ∃ f : X → C, Good S palette ban rel v f from
    this k le_rfl
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨∅, empty_subset _, rfl, fun _ => Classical.arbitrary C, by constructor <;> simp⟩
  | succ t ih =>
    intro ht
    obtain ⟨S, sub, count, f, good⟩ := ih (by omega)
    obtain ⟨x, hx, low⟩ := can S sub (by omega)
    obtain ⟨mem, new⟩ := mem_sdiff.mp hx
    let used := (S.filter (rel x)).image f
    let full := univ.filter fun c => v ≤ (S.filter fun y => f y = c).card
    have cap : (full.card : ℝ) ≤ z := by
      have total : ∑ c, (S.filter fun y => f y = c).card = S.card := by
        simpa using sum_card_fiberwise_eq_card_filter S univ f
      have spent : full.card * v ≤ pool.card := calc
        _ = ∑ _c ∈ full, v := by simp
        _ ≤ ∑ c ∈ full, (S.filter fun y => f y = c).card :=
          sum_le_sum fun c hc => (mem_filter.mp hc).2
        _ ≤ ∑ c, (S.filter fun y => f y = c).card :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
        _ ≤ _ := total.trans_le (card_le_card sub)
      apply le_of_mul_le_mul_right _ (by exact_mod_cast two : (0 : ℝ) < v)
      exact le_trans (by exact_mod_cast spent) budget
    have bad : (ban x ∪ used ∪ full).card < palette.card := by
      have le := (card_union_le _ full).trans
        (Nat.add_le_add_right ((card_union_le (ban x) used).trans (Nat.add_le_add_left
          (show used.card ≤ (S.filter (rel x)).card from card_image_le) _)) _)
      apply lt_of_le_of_lt le
      exact_mod_cast (show ((ban x).card : ℝ) + (S.filter (rel x)).card + full.card <
        palette.card by linarith only [room, cap, low, few x mem])
    obtain ⟨c, hc, free⟩ := exists_mem_notMem_of_card_lt_card bad
    have no := not_or.mp (mt mem_union.mpr free)
    have allow := not_or.mp (mt mem_union.mpr no.1)
    have spare : (S.filter fun y => f y = c).card < v := by simpa [full] using no.2
    have avoids (y) (hy : y ∈ S) (edge : rel x y) : c ≠ f y :=
      fun eq => allow.2 (eq ▸ mem_image_of_mem f (mem_filter.mpr ⟨hy, edge⟩))
    let g := Function.update f x c
    have atx : g x = c := Function.update_self ..
    have old {y} (h : y ∈ S) : g y = f y :=
      Function.update_of_ne (show y ≠ x from fun eq => new (eq ▸ h)) ..
    refine ⟨insert x S, insert_subset mem sub, by rw [card_insert_of_notMem new, count],
      g, ?_, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | past
      · exact atx ▸ And.intro hc allow.1
      · rw [old past]
        exact good.allowed y past
    · intro y hy u hu adj
      rcases mem_insert.mp hy with rfl | left <;> rcases mem_insert.mp hu with rfl | right
      · exact (irrf _ mem adj).elim
      · rw [atx, old right]
        exact avoids _ right adj
      · rw [old left, atx]
        exact (avoids _ left (symm _ _ adj)).symm
      · rw [old left, old right]
        exact good.proper _ left _ right adj
    · intro j
      have sameOn : (S.filter fun y => g y = j) = S.filter fun y => f y = j :=
        filter_congr fun y hy => by rw [old hy]
      rw [filter_insert, sameOn, atx]
      by_cases eq : c = j
      · subst j
        rw [ite_eq_left rfl]
        exact (card_insert_le _ _).trans spare
      · simpa [eq] using good.cap j

end TotalColoring.Paired
