import TotalColoring.SlotsTightParts

/-!
# Restricting the rare slots

Permit a rare slot only at groups with few exclusions. The total
number of exclusions bounds both the number of such slots and the
number of groups affected. The resulting relation admits a perfect
matching and enough exchanges to use the finite avoidance lemma.
-/

namespace TotalColoring.Tight

open Finset
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] (R : X → X → Prop) (c r : ℕ)

def heavy := univ.filter fun x => c < (omitted R x).card
def rare := univ.filter fun s => (column R s).card < 3 * r

def trimmed (x s : X) := R x s ∧ (s ∈ rare R r → x ∉ heavy R c)

def price (s : X) : ℝ := if s ∈ rare R r then 1 / (c : ℝ) else 2 / (r : ℝ)

structure Dense : Prop where
  pos : 0 < c
  scale : c ≤ r
  two : 2 ≤ r
  size : 4 * r ≤ Fintype.card X
  columns : ∀ s, 4 * c ≤ (column R s).card
  rows : ∀ x, (omitted R x).card ≤ r
  total : ∑ x, (omitted R x).card ≤ c ^ 2

namespace Dense

variable {R c r} (h : Dense R c r)

include h

theorem few_heavy : (heavy R c).card ≤ c := by
  apply Nat.le_of_mul_le_mul_right _ h.pos
  calc
    _ = ∑ _x ∈ heavy R c, c := by simp
    _ ≤ ∑ x ∈ heavy R c, (omitted R x).card := sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
    _ ≤ ∑ x, (omitted R x).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := h.total.trans_eq (pow_two _)

theorem rare_count : (rare R r).card * r ≤ ∑ x, (omitted R x).card := by
  have count : ∑ s, (column R s)ᶜ.card = ∑ x, (omitted R x).card := by
    have eq (s : X) : (column R s)ᶜ = univ.filter fun x => ¬ R x s := by
      ext x
      simp [column]
    simp only [eq, omitted, card_filter]
    rw [sum_comm]
  calc
    _ = ∑ _s ∈ rare R r, r := by simp
    _ ≤ ∑ s ∈ rare R r, (column R s)ᶜ.card := by
      apply sum_le_sum
      intro s hs
      rw [card_compl]
      have := (mem_filter.mp hs).2
      have := h.size
      omega
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans_eq count

theorem few_rare : (rare R r).card ≤ c := by
  apply Nat.le_of_mul_le_mul_right _ h.pos
  exact ((Nat.mul_le_mul_left _ h.scale).trans h.rare_count).trans (h.total.trans_eq (pow_two _))

theorem enough (s : X) : 3 * c ≤ (column (trimmed R c r) s).card := by
  have cover : column R s ⊆ column (trimmed R c r) s ∪ heavy R c := by
    intro x hx
    by_cases exc : x ∈ heavy R c
    · exact mem_union_right _ exc
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2, fun _ => exc⟩)
  have := (h.columns s).trans ((card_le_card cover).trans (card_union_le _ _))
  have := h.few_heavy
  omega

theorem row (x : X) : (omitted (trimmed R c r) x).card ≤ 2 * r := by
  have cover : omitted (trimmed R c r) x ⊆ omitted R x ∪ rare R r := by
    intro s hs
    by_cases ex : s ∈ rare R r
    · exact mem_union_right _ ex
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, fun yes =>
      (mem_filter.mp hs).2 ⟨yes, fun h => (ex h).elim⟩⟩)
  rw [two_mul]
  exact ((card_le_card cover).trans (card_union_le _ _)).trans
    (Nat.add_le_add (h.rows _) (h.few_rare.trans h.scale))

omit h in
theorem unchanged {x : X} (good : x ∉ heavy R c) :
    (omitted (trimmed R c r) x).card ≤ c := by
  have eq : omitted (trimmed R c r) x = omitted R x := by
    ext s
    simp [omitted, trimmed, good]
  rw [eq]
  exact not_lt.mp fun lt => good (mem_filter.mpr ⟨mem_univ _, lt⟩)

theorem room : Room (trimmed R c r) c (2 * r) := by
  refine ⟨fun s => (show c ≤ 3 * c by omega).trans (h.enough s), h.row, ?_⟩
  have sub : heavy (trimmed R c r) c ⊆ heavy R c := by
    intro x hx
    exact Classical.byContradiction fun good => not_lt_of_ge (unchanged (r := r) good)
      (mem_filter.mp hx).2
  have := (card_le_card sub).trans h.few_heavy
  change (heavy (trimmed R c r) c).card + 2 * r ≤ _
  have := h.size
  have := h.scale
  omega

theorem plenty : Plenty (trimmed R c r) (price R c r) := by
  intro x s allow
  have cp : (0 : ℝ) < c := by exact_mod_cast h.pos
  have rp : (0 : ℝ) < r := by exact_mod_cast h.pos.trans_le h.scale
  unfold price
  by_cases rareS : s ∈ rare R r
  · have row : (omitted (trimmed R c r) x).card ≤ c := unchanged (allow.2 rareS)
    have count : c + (omitted (trimmed R c r) x).card + 1 ≤ (column (trimmed R c r) s).card := by
      have := h.enough s
      have := h.pos
      omega
    have cast : (c : ℝ) + (omitted (trimmed R c r) x).card + 1 ≤
        (column (trimmed R c r) s).card := by exact_mod_cast count
    rw [ite_eq_left rareS, div_mul_eq_mul_div, le_div_iff₀ cp]
    linarith only [cast]
  · have eq : column (trimmed R c r) s = column R s := by
      ext y
      simp [column, trimmed, rareS]
    have big : 3 * r ≤ (column R s).card :=
      not_lt.mp fun lt => rareS (mem_filter.mpr ⟨mem_univ _, lt⟩)
    have count : r + 2 * (omitted (trimmed R c r) x).card + 2 ≤ 2 * (column R s).card := by
      have := h.two
      have := h.row x
      omega
    have cast : (r : ℝ) + 2 * (omitted (trimmed R c r) x).card + 2 ≤
        2 * ((column R s).card : ℝ) := by exact_mod_cast count
    rw [ite_eq_right rareS, div_mul_eq_mul_div, le_div_iff₀ rp, eq]
    linarith only [cast]

end Dense
end
end TotalColoring.Tight
