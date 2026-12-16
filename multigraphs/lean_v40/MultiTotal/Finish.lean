import MultiTotal.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The last three colors in Section 4

An edge whose endpoints have total degree plus forbidden count at most four
can be colored last. If no such edge exists, every tail has degree at least
two. Distinct tails then exhaust the degree sum and force both ends of every
edge to have degree two and no forbidden color.
-/

namespace MultiTotal.Graph

open Finset
open scoped Classical

variable {V E : Type} (G : Graph V E)

private theorem sum_star [Fintype V] (L : Finset E) :
    (∑ v : V, (G.star L v).card) = L.card * 2 := by
  have row (v : V) :
      (G.star L v).card = ∑ e ∈ L, if G.Inc v e then 1 else 0 := by
    rw [← sum_filter]
    simp [star]
  have col (e : E) : (∑ v : V, if G.Inc v e then 1 else 0) = 2 := by
    have ends : univ.filter (fun v => G.Inc v e) = {G.a e, G.b e} := by
      ext v
      simp [Inc, eq_comm]
    rw [← sum_filter, ends]
    simp [G.ne e]
  simp_rw [row]
  rw [sum_comm]
  simp_rw [col]
  simp

private theorem color_last [Fintype V] {L : Finset E} {P : Finset ℕ} {S : V → Finset ℕ}
    (hL : L.Nonempty)
    (ho : G.Oriented L (univ.filter fun v => Disjoint P (S v)))
    (hd : ∀ v, (G.star L v).card + (P ∩ S v).card ≤ 3) :
    ∃ e ∈ L, (G.star L (G.a e)).card + (P ∩ S (G.a e)).card +
      ((G.star L (G.b e)).card + (P ∩ S (G.b e)).card) ≤ 4 := by
  obtain ⟨f, inj, hf⟩ := ho
  have clear (v : V) (hv : v ∈ L.image f) : (P ∩ S v).card = 0 := by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hv
    rw [disjoint_iff_inter_eq_empty.mp (mem_filter.mp (hf e he).2).2, card_empty]
  by_contra hn
  have lower (v : V) (_ : v ∈ univ) :
      (if v ∈ L.image f then 2 else 0) ≤ (G.star L v).card := by
    split
    · rename_i hv
      have hzero := clear v hv
      obtain ⟨e, he, rfl⟩ := mem_image.mp hv
      by_contra hsmall
      apply hn
      refine ⟨e, he, ?_⟩
      rcases (hf e he).1 with ha | hb
      · rw [← ha] at hzero hsmall
        have := hd (G.b e)
        omega
      · rw [← hb] at hzero hsmall
        have := hd (G.a e)
        omega
    · exact Nat.zero_le _
  have exactDegree : ∀ v ∈ univ,
      (if v ∈ L.image f then 2 else 0) = (G.star L v).card := by
    apply (sum_eq_sum_iff_of_le lower).mp
    have tails : univ.filter (fun v => v ∈ L.image f) = L.image f := by
      ext v
      simp
    rw [G.sum_star, ← sum_filter, tails, sum_const, card_image_of_injOn inj]
    simp
  have atEnd (v : V) {e : E} (he : e ∈ L) (hi : G.Inc v e) :
      (G.star L v).card + (P ∩ S v).card = 2 := by
    have h := exactDegree v (mem_univ _)
    by_cases hv : v ∈ L.image f
    · rw [ite_eq_left hv] at h
      rw [clear v hv, ← h]
    · rw [ite_eq_right hv] at h
      have hp : 0 < (G.star L v).card := card_pos.mpr ⟨e, G.mem_star.mpr ⟨he, hi⟩⟩
      omega
  obtain ⟨e, he⟩ := hL
  apply hn
  refine ⟨e, he, ?_⟩
  rw [atEnd (G.a e) he (Or.inl rfl), atEnd (G.b e) he (Or.inr rfl)]

private theorem reinsert {L : Finset E} {P : Finset ℕ} {S : V → Finset ℕ} {e : E}
    (hP : P.card = 3) (he : e ∈ L)
    (hcost : (G.star L (G.a e)).card + (P ∩ S (G.a e)).card +
      ((G.star L (G.b e)).card + (P ∩ S (G.b e)).card) ≤ 4)
    (paint : G.Paint (L.erase e) P S) : G.Paint L P S := by
  obtain ⟨c, proper, good⟩ := paint
  let blocked (v : V) := (G.star (L.erase e) v).image c ∪ (P ∩ S v)
  have bound (v : V) (hv : G.Inc v e) :
      (blocked v).card + 1 ≤ (G.star L v).card + (P ∩ S v).card := by
    have deg : (G.star (L.erase e) v).card + 1 = (G.star L v).card := by
      rw [star, filter_erase]
      exact card_erase_add_one (G.mem_star.mpr ⟨he, hv⟩)
    have h : (blocked v).card ≤ (G.star (L.erase e) v).card + (P ∩ S v).card :=
      (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
    omega
  have space : (blocked (G.a e) ∪ blocked (G.b e)).card < P.card := by
    have hu := card_union_le (blocked (G.a e)) (blocked (G.b e))
    have ha := bound (G.a e) (Or.inl rfl)
    have hb := bound (G.b e) (Or.inr rfl)
    omega
  obtain ⟨k, hk, hfree⟩ := exists_mem_notMem_of_card_lt_card space
  have free (v : V) (hv : G.Inc v e) : k ∉ blocked v := by
    rcases hv with rfl | rfl
    · exact fun h => hfree (mem_union.mpr (Or.inl h))
    · exact fun h => hfree (mem_union.mpr (Or.inr h))
  have keep {v : V} {x : E} (hx : x ∈ G.star L v) (hne : x ≠ e) :
      x ∈ G.star (L.erase e) v := by
    obtain ⟨h, inc⟩ := G.mem_star.mp hx
    exact G.mem_star.mpr ⟨mem_erase.mpr ⟨hne, h⟩, inc⟩
  have fresh {v : V} {x : E} (hv : G.Inc v e) (hx : x ∈ G.star (L.erase e) v) :
      k ≠ c x := fun eq => free v hv (mem_union.mpr (Or.inl (mem_image.mpr ⟨x, hx, eq.symm⟩)))
  refine ⟨fun x => if x = e then k else c x, ?_, ?_⟩
  · intro v x hx y hy eq
    by_cases hxe : x = e
    · subst x
      by_cases hye : y = e
      · exact hye.symm
      · simp only [ite_eq_right hye] at eq
        exact (fresh (G.mem_star.mp hx).2 (keep hy hye) eq).elim
    · by_cases hye : y = e
      · subst y
        simp only [ite_eq_right hxe] at eq
        exact (fresh (G.mem_star.mp hy).2 (keep hx hxe) eq.symm).elim
      · simp only [ite_eq_right hxe, ite_eq_right hye] at eq
        exact proper v (keep hx hxe) (keep hy hye) eq
  · intro x hx
    by_cases hxe : x = e
    · subst x
      simp only
      exact ⟨hk, fun v hv h => free v hv (mem_union.mpr (Or.inr (mem_inter.mpr ⟨hk, h⟩)))⟩
    · simp only [ite_eq_right hxe]
      exact good x (mem_erase.mpr ⟨hxe, hx⟩)

/-- Finish with three colors when the distinct tails forbid none of them. -/
theorem finish [Fintype V] {L : Finset E} {P : Finset ℕ} {S : V → Finset ℕ}
    (hP : P.card = 3)
    (ho : G.Oriented L (univ.filter fun v => Disjoint P (S v)))
    (hd : ∀ v, (G.star L v).card + (P ∩ S v).card ≤ 3) :
    G.Paint L P S := by
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    rcases L.eq_empty_or_nonempty with rfl | hL
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · simp [Proper, star]
      · simp
    obtain ⟨e, he, hcost⟩ := G.color_last hL ho hd
    apply G.reinsert hP he hcost
    apply ih (L.erase e) (erase_ssubset he)
    · obtain ⟨f, inj, hf⟩ := ho
      exact ⟨f, inj.mono (show ↑(L.erase e) ⊆ (↑L : Set E) from erase_subset _ _),
        fun x hx => hf x (mem_of_mem_erase hx)⟩
    · intro v
      have sub : G.star (L.erase e) v ⊆ G.star L v :=
        filter_subset_filter _ (erase_subset _ _)
      exact (Nat.add_le_add_right (card_le_card sub) _).trans (hd v)

end MultiTotal.Graph
