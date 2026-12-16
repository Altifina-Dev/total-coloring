import MultiTotalNext.RoundTrace
import TotalColoring.SplitOrientation

/-!
# Orienting named edges of an even regular spanning multigraph

As in v66 SplitOrientation, allocate half the degree in tokens at each
vertex and match tokens to distinct incident edges. The degree sum forces
all edge names to occur. Parallel names have separate allocations.
-/

namespace MultiTotal.Factor

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} (G : Graph V E) {F : Finset E} {k : ℕ}

def row (l : E → V) (F : Finset E) (x : V) := F.filter fun e => l e = x

theorem partition [DecidableEq E] {l r : E → V} (ends : ∀ e, G.Joins e (l e) (r e))
    (U : Finset E) (x : V) :
    G.star U x = row l U x ∪ row r U x ∧ Disjoint (row l U x) (row r U x) := by
  constructor
  · ext e
    have := ends e
    unfold Graph.Joins at this
    simp only [Graph.mem_star, Graph.Inc, row, mem_union, mem_filter]
    grind
  · rw [disjoint_left]
    intro e he hf
    have := ends e
    have ne := G.ne e
    unfold Graph.Joins at this
    have := (mem_filter.mp he).2
    have := (mem_filter.mp hf).2
    grind

theorem row_add {l r : E → V} (ends : ∀ e, G.Joins e (l e) (r e))
    (U : Finset E) (x : V) :
    (G.star U x).card = (row l U x).card + (row r U x).card := by
  obtain ⟨eq, dis⟩ := partition G ends U x
  rw [eq, card_union_of_disjoint dis]

variable [Fintype V] [DecidableEq E]

theorem orient (reg : ∀ x, (G.star F x).card = k) (even : Even k) :
    ∃ l r : E → V, (∀ e, G.Joins e (l e) (r e)) ∧
      (∀ x, (row l F x).card = k / 2) ∧ ∀ x, (row r F x).card = k / 2 := by
  let I := V × Fin (k / 2)
  let edges (i : I) := G.star F i.1
  have count (U : Finset E) (X : Finset V) :
      ∑ x ∈ X, (G.star U x).card ≤ 2 * U.card := by
    rw [G.sum_inc]
    refine le_trans (sum_le_sum (g := fun _ => 2) ?_) ?_
    · intro e _
      split_ifs <;> decide
    · simp [mul_comm]
  have even' : 2 * (k / 2) = k := Nat.mul_div_cancel' even.two_dvd
  have hall (T : Finset I) : T.card ≤ (T.biUnion edges).card := by
    let X := T.image Prod.fst
    have size : T.card ≤ X.card * (k / 2) := by
      have sub : T ⊆ X ×ˢ (univ : Finset (Fin (k / 2))) :=
        fun i hi => mem_product.mpr ⟨mem_image_of_mem _ hi, mem_univ _⟩
      refine (card_le_card sub).trans ?_
      change (X ×ˢ (univ : Finset (Fin (k / 2)))).card ≤ _
      rw [card_product, card_univ, Fintype.card_fin]
    have cover (x) (hx : x ∈ X) : G.star F x ⊆ G.star (T.biUnion edges) x := by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact fun _ h => G.mem_star.mpr ⟨mem_biUnion.mpr ⟨i, hi, h⟩, (G.mem_star.mp h).2⟩
    have le := (sum_le_sum fun x hx => card_le_card (cover x hx)).trans (count _ X)
    simp only [reg, sum_const, smul_eq_mul] at le
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    exact (Nat.mul_le_mul_left 2 size).trans (by rw [Nat.mul_left_comm, even']; exact le)
  obtain ⟨f, inj, inc⟩ := (all_card_le_biUnion_card_iff_existsInjective' edges).mp hall
  have span : univ.image f = F := by
    apply eq_of_subset_of_card_le
    · intro e he
      obtain ⟨i, _, rfl⟩ := mem_image.mp he
      exact (G.mem_star.mp (inc i)).1
    have total := G.sum_inc F univ
    simp only [reg, sum_const, smul_eq_mul, mem_univ, ite_true, card_univ] at total
    rw [card_image_of_injective _ inj, card_univ]
    change F.card ≤ Fintype.card (V × Fin (k / 2))
    rw [Fintype.card_prod, Fintype.card_fin]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [Nat.mul_left_comm, even']
    omega
  let l (e : E) := if h : ∃ i, f i = e then h.choose.1 else G.a e
  let r (e : E) := if G.a e = l e then G.b e else G.a e
  have at_f (i : I) : l (f i) = i.1 := by
    have hex : ∃ j, f j = f i := ⟨i, rfl⟩
    exact (dite_eq_left hex).trans (congrArg Prod.fst (inj hex.choose_spec))
  have ends (e) : G.Joins e (l e) (r e) := by
    have hit : G.Inc (l e) e := by
      by_cases h : ∃ i, f i = e
      · obtain ⟨i, rfl⟩ := h
        rw [at_f]
        exact (G.mem_star.mp (inc i)).2
      · exact Or.inl (by simp [l,h])
    unfold Graph.Inc at hit
    unfold Graph.Joins r
    grind
  have left (x : V) : (row l F x).card = k / 2 := by
    have eq : row l F x = (univ : Finset (Fin (k / 2))).image (fun i => f (x,i)) := by
      ext e
      constructor
      · intro he
        obtain ⟨h, hx⟩ := mem_filter.mp he
        rw [← span] at h
        obtain ⟨⟨v,i⟩, _, rfl⟩ := mem_image.mp h
        rw [at_f] at hx
        change v = x at hx
        exact mem_image.mpr ⟨i, mem_univ _, by rw [hx]⟩
      · intro he
        obtain ⟨i, _, rfl⟩ := mem_image.mp he
        exact mem_filter.mpr ⟨(G.mem_star.mp (inc _)).1, at_f _⟩
    rw [eq, card_image_of_injective _ (fun a b h => congrArg Prod.snd (inj h)),
      card_univ, Fintype.card_fin]
  refine ⟨l, r, ends, left, fun x => ?_⟩
  have deg := row_add G ends F x
  rw [reg, left] at deg
  omega

end
end MultiTotal.Factor
