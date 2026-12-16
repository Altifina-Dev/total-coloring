import MultiAttach.Ready

/-! A bipartite core is represented by a single block. Its two
sets of representatives are disjoint, and the total load counts
an original name twice if both ends belong to the same part. -/

namespace MultiTotal.Attach

open Finset MultiTotal.Group
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    {p : ℕ} {θ : ℝ} {S A B : Finset V}

variable {C D : Type} (A : Finset V) (f : V → C) (g : V → D)

def side (v : V) : C ⊕ D := if v ∈ A then .inl (f v) else .inr (g v)

omit [Fintype V] in
theorem side_load (apart : Disjoint A B) :
    sumAt G (A ∪ B) (side A f g) = Sum.elim (sumAt G A f) (sumAt G B g) := by
  funext i
  cases i with
  | inl a =>
    rw [Sum.elim_inl]
    unfold sumAt
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter,mem_union]
    by_cases h : x ∈ A <;> simp [side,h]
  | inr b =>
    rw [Sum.elim_inr]
    unfold sumAt
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter,mem_union]
    by_cases h : x ∈ A
    · simp [side,h,disjoint_left.mp apart h]
    · simp [side,h]

omit [Fintype V] [Fintype E] in
theorem side_sep (apart : Disjoint A B)
    (left : ∀ e, G.a e ∈ A → G.b e ∈ A → f (G.a e) ≠ f (G.b e))
    (right : ∀ e, G.a e ∈ B → G.b e ∈ B → g (G.a e) ≠ g (G.b e))
    (e : E) (ha : G.a e ∈ A ∪ B) (hb : G.b e ∈ A ∪ B) :
    some (side A f g (G.a e)) ≠ some (side A f g (G.b e)) := by
  rcases mem_union.mp ha with a|a <;> rcases mem_union.mp hb with b|b
  · simp [side,a,b,left e a b]
  · simp [side,a,disjoint_right.mp apart b]
  · simp [side,disjoint_right.mp apart a,b]
  · simp [side,disjoint_right.mp apart a,disjoint_right.mp apart b,right e a b]

variable {A} {s : ℤ}

local notation "aCount" => incidences G univ A
local notation "bCount" => incidences G univ B

theorem ready_paired (apart : Disjoint A B) (even : Even p) (pos : 0 < θ)
    (tiny : θ ≤ 1/100) (size : 100 * count ((aCount)+(bCount)) p s.natAbs ≤ p)
    (cap : ∀ v ∈ A ∪ B, (G.deg v:ℝ) ≤ p/200)
    (enough : (p:ℝ)/50 ≤ (G.boundary (A ∪ B)).card)
    (signed : 100 * |signedLate p (aCount) (bCount) s| ≤ p) :
    Ready G (A ∪ B) p θ := by
  have big := count_lower ((aCount)+(bCount)) p s.natAbs
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨l,r⟩ := side_neighbors ((aCount)+(bCount)) p s
  obtain ⟨_,_,mi⟩ := side_counts ((aCount)+(bCount)) p s
  obtain ⟨f,g,ok,ok'⟩ := paired_classes G univ (A := A) (B := B) pp le_rfl cap s
  refine ⟨_,inferInstance,fun v => some (side A f g v),
    side_sep G A f g apart (fun e => ok.2 e (mem_univ _))
      (fun e => ok'.2 e (mem_univ _)),?_⟩
  rw [sumAt_some,side_load G A f g apart,sumAt_eq,sumAt_eq]
  have h := paired _ _ (weight_total G univ A f) (weight_total G univ B g)
    ok.1 ok'.1 even size signed pos tiny
  exact paired_available h ok.1 ok'.1 enough
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    size (by rw [Fintype.card_fin]; exact l) (by rw [Fintype.card_fin]; exact r)

end
end MultiTotal.Attach
