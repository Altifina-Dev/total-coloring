import MultiPath.Estimates
import TotalColoring.SelectionLocalGrowth

/-! The two kernels on the active graph branch to a named neighbor
or into one opposite side. Thus the number of positive routes through
a vertex is bounded independently of the order of the multigraph. -/

namespace MultiTotal.Walk

open Finset TotalColoring.StoppedWalk TotalColoring.Oriented TotalColoring.Oriented.System
open scoped Classical
noncomputable section

private theorem opposite_set {V I : Type} [DecidableEq V] {A B : I → Finset V} {S : Finset V}
    (zones : Walk.Zones A B S) {b : ℕ} (size : ∀ i, (A i).card ≤ b ∧ (B i).card ≤ b)
    (x : V) :
    ∃ T : Finset V, T.card ≤ b ∧
      ∀ i y, (x ∈ A i ∧ y ∈ B i) ∨ (x ∈ B i ∧ y ∈ A i) → y ∈ T := by
  by_cases hx : x ∈ S
  · refine ⟨∅, Nat.zero_le _, fun i _ h => ?_⟩
    exact (zones.out x hx i (mem_union.mpr (h.imp And.left And.left))).elim
  obtain ⟨i,hi⟩ := zones.cover x hx
  refine ⟨if x ∈ A i then B i else A i, ?_, ?_⟩
  · split
    · exact (size i).2
    · exact (size i).1
  intro k y h
  have eq : k = i := by
    by_contra ne
    exact disjoint_left.mp (zones.dis k i ne) (mem_union.mpr (h.imp And.left And.left)) hi
  subst k
  rcases h with ⟨a,b⟩ | ⟨b,a⟩
  · rwa [ite_eq_left a]
  · rwa [ite_eq_right (disjoint_right.mp (zones.ab i) b)]

private theorem branch_bound {V E : Type} [Fintype E]
    (G : Graph V E) (L : Finset E) (x : V) {Y T : Finset V} {N d : ℕ}
    (degree : (G.star L x).card ≤ d) (size : T.card ≤ (N+2)*d)
    (sub : ∀ y ∈ Y, (∃ e ∈ L, e ∈ G.bundle x y) ∨ y ∈ T) :
    Y.card ≤ (N+3)*d := by
  let f (e : E) := if G.a e = x then G.b e else G.a e
  have incl : Y ⊆ (G.star L x).image f ∪ T := by
    intro y hy
    rcases sub y hy with ⟨e,he,hb⟩ | hit
    · obtain ⟨ne,hx,hy⟩ := (mem_filter.mp hb).2
      refine mem_union_left _ (mem_image.mpr ⟨e,G.mem_star.mpr ⟨he,hx⟩,?_⟩)
      unfold f
      split <;> grind [Graph.Inc]
    · exact mem_union_right _ hit
  exact ((card_le_card incl).trans (card_union_le _ _)).trans
    ((Nat.add_le_add (card_image_le.trans degree) size).trans_eq (by ring))

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R F : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d N : ℕ} {u z γ η t l T τ : ℝ} {X : System C S m T τ} {D : V → ℝ}
    (spec : PathEstimates G U R F A B S u z γ d X)
    (p : ReserveData G R D A B S d N γ η u t l)

include spec p

theorem PathEstimates.row_support : X.RowSupport ((N+3)*d) := by
  have sizes (i : I) : (A i).card ≤ (N+2)*d ∧ (B i).card ≤ (N+2)*d := by
    constructor
    · exact_mod_cast (p.pairs i).left.size
    · exact_mod_cast (p.pairs i).right.size
  have large : 1 ≤ d := Nat.cast_pos.mp p.scale.dp
  have degree (x : V) : (G.star R x).card ≤ d := by
    have row := p.kbase.row x
    rw [actual_row, div_le_one p.scale.up] at row
    exact Nat.cast_le.mp (row.trans (show u ≤ (d:ℝ) by
      linarith only [(abs_le.mp p.scale.close).2, p.scale.large,
        mul_le_mul_of_nonneg_right p.scale.gl p.scale.dp.le]))
  refine ⟨univ,subset_univ _,fun _ _ _ => subset_univ _,?_,?_⟩
  · intro j x _
    obtain ⟨W,size,sub⟩ := opposite_set p.zones sizes x
    refine branch_bound G (U j) x ((spec.matchings j x).trans large) size ?_
    intro y hy
    rcases spec.names.match_name j (spec.matchings j) x y (mem_filter.mp hy).2 with
      named | ⟨_,_,i,hit⟩
    · exact .inl named.exists
    · exact .inr (sub i y hit)
  · intro j x _
    obtain ⟨W,size,sub⟩ := opposite_set p.zones sizes x
    refine branch_bound G R x (degree x) size ?_
    intro y hy
    have name := spec.names.jump_name j x y (mem_filter.mp hy).2
    cases eq : pick G R F u (X.K j) x y with
    | none =>
      rw [eq] at name
      obtain ⟨i,hit⟩ := name
      exact .inr (sub i y hit)
    | some e =>
      obtain ⟨hr,_,hb⟩ := pick_some G R F u (X.K j) eq
      exact .inl ⟨e,hr,hb⟩

theorem PathEstimates.through_card (j : C) (x : V) :
    (univ.filter fun q => 0 < TotalColoring.Oriented.full S X.weights q ∧
      q.1 = j ∧ x ∈ visits q).card ≤
      routeCap m ((N+3)*d) :=
  X.through_card (spec.row_support p) j x _ fun _ h => (mem_filter.mp h).2

theorem PathEstimates.visit_card (x : V) :
    (univ.filter fun q => 0 < TotalColoring.Oriented.full S X.weights q ∧ x ∈ visits q).card ≤
      Fintype.card C * routeCap m ((N+3)*d) :=
  X.visit_card (spec.row_support p) x _ fun _ h => (mem_filter.mp h).2

theorem PathEstimates.visit_polynomial (rd : Fintype.card C ≤ d) (x : V) :
    (univ.filter fun q => 0 < TotalColoring.Oriented.full S X.weights q ∧ x ∈ visits q).card ≤
      routeCap m (N+3) * d^(2*m+4) := by
  have growth := TotalColoring.Oriented.System.Zones.routeCap_growth m
    (show 1 ≤ d from Nat.cast_pos.mp p.scale.dp) (h := 1) (C₀ := N+3)
    (show (N+3)*d ≤ (N+3)*d^1 by simp)
  refine (spec.visit_card p x).trans ((Nat.mul_le_mul rd growth).trans_eq ?_)
  rw [one_mul, pow_succ d (2*m+3)]
  ring

end
end MultiTotal.Walk
