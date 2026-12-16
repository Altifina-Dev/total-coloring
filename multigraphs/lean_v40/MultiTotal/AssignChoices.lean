import MultiTotal.Density

/-! Section 3, Step 3. Remove a vertex of least boundary degree in the
current subset X and assign its color last. Only when X has two vertices
can the assignment need one of the boundary colors. -/

namespace MultiTotal.Graph.Assignment

open Finset
open scoped Classical

/-- B is the set of all boundary colors. N and I record the colors of the
outside neighbors and of the incident boundary edges. U has already been used. -/
private theorem next_color {k s n h : ℕ} {B U N I : Finset ℕ}
    (hn : 2 ≤ n) (hns : n ≤ s) (hb : B.card < 3 * s) (hk : B.card + s + 5 ≤ k)
    (hmin : n * h ≤ B.card) (hu : U.card ≤ n - 1) (hne : N.card ≤ h)
    (hi : I.card ≤ h) (hib : I ⊆ B) :
    ∃ a < k, a ∉ U ∧ a ∉ N ∧ a ∉ I ∧ (a ∉ B ∨ (n = 2 ∧ 2 * s ≤ B.card)) := by
  have pick (F : Finset ℕ) (hF : n - 1 + h + F.card < k) :
      ∃ a < k, a ∉ U ∧ a ∉ N ∧ a ∉ F := by
    have small : (U ∪ N ∪ F).card < (range k).card := by
      have := card_union_le (U ∪ N) F
      have := card_union_le U N
      rw [card_range]
      omega
    obtain ⟨a, ha, hm⟩ := exists_mem_notMem_of_card_lt_card small
    simp only [mem_union, not_or] at hm
    exact ⟨a, mem_range.mp ha, hm.1.1, hm.1.2, hm.2⟩
  by_cases plenty : n - 1 + h + B.card < k
  · obtain ⟨a, ha, hu', hn', hb'⟩ := pick B plenty
    exact ⟨a, ha, hu', hn', fun h => hb' (hib h), Or.inl hb'⟩
  have two : n = 2 := by
    by_contra h2
    have hn' : 3 ≤ n := by omega
    have big : s + 3 ≤ n + h := by omega
    -- n h ≥ n (s + 3 - n) = 3s + (n - 3)(s - n).
    nlinarith only [hn', hns, big, hmin, hb]
  subst n
  obtain ⟨a, ha, hu', hn', hi'⟩ := pick I (by omega)
  exact ⟨a, ha, hu', hn', hi', Or.inr ⟨rfl, by omega⟩⟩

variable {V : Type}

/-- If an exception occurs, remember that it already used a subset of size
at least two. This rules out a second exception in the induction. -/
private def Plan (s : ℕ) (B : Finset ℕ) (X : Finset V) (w : V → ℕ) : Prop :=
  (∀ v ∈ X, w v ∉ B) ∨ (2 ≤ X.card ∧ 2 * s ≤ B.card ∧
    ∃ x ∈ X, ∀ v ∈ X, v ≠ x → w v ∉ B)

theorem choices {S : Finset V} {k z : ℕ} {B : Finset ℕ} {N I : V → Finset ℕ} {h : V → ℕ}
    (hs : 3 ≤ S.card) (hb : B.card < 3 * S.card) (hk : B.card + S.card + 5 ≤ k)
    (hz : z < k) (hzb : z ∉ B) (hzn : ∀ v ∈ S, z ∉ N v)
    (hN : ∀ v, (N v).card ≤ h v) (hI : ∀ v, (I v).card ≤ h v)
    (hIB : ∀ v, I v ⊆ B) (hbudget : (∑ v ∈ S, h v) ≤ B.card) :
    ∃ w : V → ℕ, Set.InjOn w ↑S ∧ (∀ v ∈ S, w v < k ∧ w v ∉ N v ∧ w v ∉ I v) ∧
      ((∀ v ∈ S, w v ∉ B) ∨ (2 * S.card ≤ B.card ∧
        ∃ x ∈ S, ∀ v ∈ S, v ≠ x → w v ∉ B)) := by
  suffices aux : ∀ X ⊆ S, 0 < X.card → ∃ w : V → ℕ, Set.InjOn w ↑X ∧
      (∀ v ∈ X, w v < k ∧ w v ∉ N v ∧ w v ∉ I v) ∧ Plan S.card B X w by
    obtain ⟨w, hw, hv, hp⟩ := aux S (by exact fun _ h => h) (by omega)
    exact ⟨w, hw, hv, hp.imp_right fun h => h.2⟩
  intro X
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    intro hXS hp
    by_cases one : X.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.mp one
      refine ⟨fun _ => z, by simp, ?_, Or.inl fun _ _ => hzb⟩
      exact fun v hv => ⟨hz, hzn v (hXS hv), fun h => hzb (hIB v h)⟩
    obtain ⟨x, hx, hmin⟩ := exists_min_image X h (card_pos.mp hp)
    let Y := X.erase x
    have hy : Y.card = X.card - 1 := card_erase_of_mem hx
    have hxy : 2 ≤ X.card := by omega
    have small : X.card * h x ≤ B.card := by
      calc
        X.card * h x = ∑ _v ∈ X, h x := by simp
        _ ≤ ∑ v ∈ X, h v := sum_le_sum hmin
        _ ≤ ∑ v ∈ S, h v := sum_le_sum_of_subset_of_nonneg hXS fun _ _ _ => Nat.zero_le _
        _ ≤ B.card := hbudget
    obtain ⟨w, hw, good, plan⟩ := ih Y (erase_ssubset hx)
      (fun _ hv => hXS (mem_of_mem_erase hv)) (by omega)
    have used : (Y.image w).card ≤ X.card - 1 := card_image_le.trans_eq hy
    obtain ⟨a, ha, fresh, hn, hi, status⟩ := next_color hxy (card_le_card hXS)
      hb hk small used (hN x) (hI x) (hIB x)
    let w' (v : V) := if v = x then a else w v
    have old (v : V) (hv : v ∈ X) (h : v ≠ x) : v ∈ Y := mem_erase.mpr ⟨h, hv⟩
    refine ⟨w', ?_, ?_, ?_⟩
    · intro v hv u hu eq
      unfold w' at eq
      split at eq <;> split at eq
      · exact (by assumption : v = x).trans (by assumption : u = x).symm
      · exact (fresh (mem_image.mpr ⟨u, old u hu (by assumption), eq.symm⟩)).elim
      · exact (fresh (mem_image.mpr ⟨v, old v hv (by assumption), eq⟩)).elim
      · exact hw (old v hv (by assumption)) (old u hu (by assumption)) eq
    · intro v hv
      unfold w'
      split
      · subst v
        exact ⟨ha, hn, hi⟩
      · exact good v (old v hv (by assumption))
    · rcases plan with all | ⟨hsize, large, y, hyY, ex⟩
      · rcases status with free | ⟨_, large⟩
        · left
          intro v hv
          unfold w'
          split
          · exact free
          · exact all v (old v hv (by assumption))
        · right
          refine ⟨hxy, large, x, hx, fun v hv h => ?_⟩
          simpa only [w', ite_eq_right h] using all v (old v hv h)
      · have free := status.resolve_right fun h => by omega
        right
        refine ⟨hxy, large, y, mem_of_mem_erase hyY, fun v hv h => ?_⟩
        unfold w'
        split
        · exact free
        · exact ex v (old v hv (by assumption)) h

end MultiTotal.Graph.Assignment
