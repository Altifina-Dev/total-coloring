import MultiShortcut.Estimates
import TotalColoring.SelectionLocalGrowth

/-! A positive step uses a named edge or stays inside the unique
core containing its source. In contrast with the paired case in
MultiTransfer.Branches, the latter alternative can use the same side. -/

namespace MultiTotal.Shortcut

open Finset Walk TotalColoring.StoppedWalk TotalColoring.Oriented
open scoped Classical
noncomputable section

private theorem core_at {V I : Type} [DecidableEq V] {A B : I → Finset V} {S : Finset V}
    (zones : Walk.Zones A B S) {b : ℕ} (size : ∀ i, (A i ∪ B i).card ≤ b) (x : V) :
    ∃ Z : Finset V, Z.card ≤ b ∧ ∀ i y, Link A B i x y → y ∈ Z := by
  by_cases live : x ∈ S
  · exact ⟨∅,Nat.zero_le _,fun i _ h => (zones.out x live i h.start).elim⟩
  obtain ⟨i,hi⟩ := zones.cover x live
  refine ⟨A i ∪ B i,size i,?_⟩
  intro j y link
  have eq : j = i := by
    by_contra ne
    exact disjoint_left.mp (zones.dis j i ne) link.start hi
  subst j
  exact link.reverse.start

private theorem branches {V E : Type} [Fintype E]
    (G : Graph V E) (L : Finset E) (x : V) {Y Z : Finset V} {N d : ℕ}
    (degree : (G.star L x).card ≤ d) (size : Z.card ≤ (N+2)*d)
    (sub : ∀ y ∈ Y, (∃ e ∈ L, e ∈ G.bundle x y) ∨ y ∈ Z) :
    Y.card ≤ (1+(N+2))*d := by
  let f (e : E) := if G.a e = x then G.b e else G.a e
  have incl : Y ⊆ (G.star L x).image f ∪ Z := by
    intro y hy
    rcases sub y hy with ⟨e,he,hb⟩ | hit
    · obtain ⟨ne,hx,hy⟩ := (mem_filter.mp hb).2
      refine mem_union_left _ (mem_image.mpr ⟨e,G.mem_star.mpr ⟨he,hx⟩,?_⟩)
      unfold f
      split <;> grind [Graph.Inc]
    · exact mem_union_right _ hit
  rw [add_mul,one_mul]
  exact ((card_le_card incl).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_image_le.trans degree) size)

theorem core_size {V I : Type} [DecidableEq V] {A B : I → Finset V} {N d : ℕ}
    (np : 1 ≤ N) (upper : ∀ i, ((A i ∪ B i).card:ℝ) ≤ ((N:ℝ)+2)*d) (i : I) :
    ((A i ∪ B i).card:ℝ) ≤ 4002*(N:ℝ)*d := by
  have np' : (1:ℝ) ≤ N := by exact_mod_cast np
  exact (upper i).trans (mul_le_mul_of_nonneg_right (by linarith only [np']) (Nat.cast_nonneg _))

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d N μ : ℕ} {u z γ L T τ : ℝ} {X : System C S m T τ}
    (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (h : Data G R A B S d γ u L μ)
    (upper : ∀ i, ((A i ∪ B i).card:ℝ) ≤ ((N:ℝ)+2)*d)

include spec h upper

theorem PathEstimates.support_of_reserve (degree : ∀ x, (G.star R x).card ≤ d) :
    X.RowSupport ((1+⌈(N:ℝ)+2⌉₊)*d) := by
  rw [show (N:ℝ)+2 = ((N+2:ℕ):ℝ) by push_cast; rfl, Nat.ceil_natCast]
  have sizes (i : I) : (A i ∪ B i).card ≤ (N+2)*d := by exact_mod_cast upper i
  have large : 1 ≤ d := Nat.cast_pos.mp h.dp
  refine ⟨univ,subset_univ _,fun _ _ _ => subset_univ _,?_,?_⟩
  · intro j x _
    obtain ⟨Z,size,sub⟩ := core_at h.zones sizes x
    refine branches G (U j) x ((spec.matchings j x).trans large) size ?_
    intro y hy
    rcases spec.names.match_name j (spec.matchings j) x y (mem_filter.mp hy).2 with
      named | ⟨_,_,i,hit⟩
    · exact .inl named.exists
    · exact .inr (sub i y hit)
  · intro j x _
    obtain ⟨Z,size,sub⟩ := core_at h.zones sizes x
    refine branches G R x (degree x) size ?_
    intro y hy
    have name := spec.names.jump_name j x y (mem_filter.mp hy).2
    cases eq : pick G R ∅ u (X.K j) x y with
    | none =>
      rw [eq] at name
      obtain ⟨i,hit⟩ := name
      exact .inr (sub i y hit)
    | some e =>
      obtain ⟨hr,_,hb⟩ := pick_some G R ∅ u (X.K j) eq
      exact .inl ⟨e,hr,hb⟩

theorem PathEstimates.support (host : ∀ x, G.deg x ≤ d) :
    X.RowSupport ((1+⌈(N:ℝ)+2⌉₊)*d) := by
  apply spec.support_of_reserve h upper
  intro x
  exact (card_le_card (show G.star R x ⊆ G.star univ x from
    fun e he => G.mem_star.mpr ⟨mem_univ _,(G.mem_star.mp he).2⟩)).trans (host x)

end
end MultiTotal.Shortcut
