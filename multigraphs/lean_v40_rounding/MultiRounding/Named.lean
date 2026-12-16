import MultiTotalNext.RoundTrace
import TotalColoring.RoundLayers

/-!
A layer keeps the original edge names even when the alternating
components are computed on the simple support. Both ends of every
available name see the same component bit. In particular two parallel
names from different lists cannot both be chosen at a site.
-/

namespace MultiTotal.Rounding

open TotalColoring TotalColoring.Round Finset
open scoped Classical
noncomputable section

variable {I V E : Type} (G : Graph V E) (M N : I → Finset E)

def tower := stack fun i => G.view (M i)

theorem tower_layered : Layered (tower G M) := stack_layer _

theorem tower_thin (hm : ∀ i, G.Matching (M i)) : Thin (tower G M) :=
  stack_thin _ fun i => G.view_thin (hm i)

section Erasure

variable [DecidableEq I] [DecidableEq V] (U : Finset (I × V))

def eraseSites (i : I) := (M i).filter fun e => (i,G.a e) ∉ U ∧ (i,G.b e) ∉ U

theorem mem_eraseSites (i : I) (e : E) :
    e ∈ eraseSites G M U i ↔ e ∈ M i ∧ (i,G.a e) ∉ U ∧ (i,G.b e) ∉ U := mem_filter

theorem eraseSites_sub (i : I) : eraseSites G M U i ⊆ M i := filter_subset _ _

theorem eraseSites_matching (hm : ∀ i, G.Matching (M i)) (i : I) :
    G.Matching (eraseSites G M U i) := by
  intro x
  exact (card_le_card (filter_subset_filter _ (eraseSites_sub G M U i))).trans (hm i x)

theorem tower_eraseSites : tower G (eraseSites G M U) = dropSites (tower G M) U := by
  ext p q
  obtain ⟨i,x⟩ := p
  obtain ⟨j,y⟩ := q
  change (i = j ∧ ∃ e ∈ eraseSites G M U i, G.Joins e x y) ↔
    (i = j ∧ ∃ e ∈ M i, G.Joins e x y) ∧ (i,x) ∉ U ∧ (j,y) ∉ U
  constructor
  · rintro ⟨ij,e,he,hj⟩
    subst j
    obtain ⟨mem,ha,hb⟩ := (mem_eraseSites G M U i e).mp he
    refine ⟨⟨rfl,e,mem,hj⟩,?_⟩
    rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨ha,hb⟩
    · exact ⟨hb,ha⟩
  · rintro ⟨⟨ij,e,he,hj⟩,hx,hy⟩
    subst j
    refine ⟨rfl,e,(mem_eraseSites G M U i e).mpr ⟨he,?_⟩,hj⟩
    rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hx,hy⟩
    · exact ⟨hy,hx⟩

end Erasure

section Joining

variable [DecidableEq E] (f : (chain (tower G M) (tower G N)).ConnectedComponent → Bool)

def joinNames (i : I) :=
  (M i ∪ N i).filter fun e =>
    if f (mark (tower G M) (tower G N) (i,G.a e)) then e ∈ M i else e ∈ N i

theorem joinNames_sub (i : I) : joinNames G M N f i ⊆ M i ∪ N i := filter_subset _ _

theorem mem_joinNames (i : I) (e : E) :
    e ∈ joinNames G M N f i ↔
      if f (mark (tower G M) (tower G N) (i,G.a e)) then e ∈ M i else e ∈ N i := by
  rw [joinNames,mem_filter,mem_union]
  split <;> tauto

theorem mem_joinNames_at (i : I) (e : E) (x : V) (hx : G.Inc x e) :
    e ∈ joinNames G M N f i ↔
      if f (mark (tower G M) (tower G N) (i,x)) then e ∈ M i else e ∈ N i := by
  rw [mem_joinNames]
  by_cases used : e ∈ M i ∨ e ∈ N i
  · rcases hx with rfl | rfl
    · rfl
    · have eq : mark (tower G M) (tower G N) (i,G.a e) =
          mark (tower G M) (tower G N) (i,G.b e) := by
        apply same_mark
        rcases used with hm | hn
        · exact Or.inl ⟨rfl,e,hm,Or.inl ⟨rfl,rfl⟩⟩
        · exact Or.inr ⟨rfl,e,hn,Or.inl ⟨rfl,rfl⟩⟩
      rw [eq]
  · simp [(not_or.mp used).1,(not_or.mp used).2]

theorem star_joinNames (i : I) (x : V) :
    G.star (joinNames G M N f i) x =
      if f (mark (tower G M) (tower G N) (i,x)) then G.star (M i) x else G.star (N i) x := by
  ext e
  by_cases hx : G.Inc x e
  · rw [G.mem_star,mem_joinNames_at G M N f i e x hx]
    split <;> rw [G.mem_star]
  · split <;> simp [hx]

theorem joinNames_matching (hm : ∀ i, G.Matching (M i)) (hn : ∀ i, G.Matching (N i))
    (i : I) : G.Matching (joinNames G M N f i) := by
  intro x
  rw [star_joinNames]
  split
  · exact hm i x
  · exact hn i x

theorem tower_joinNames : tower G (joinNames G M N f) = merge (tower G M) (tower G N) f := by
  ext p q
  obtain ⟨i,x⟩ := p
  obtain ⟨j,y⟩ := q
  change (i = j ∧ ∃ e ∈ joinNames G M N f i, G.Joins e x y) ↔
    if f (mark (tower G M) (tower G N) (i,x)) then
      (i = j ∧ ∃ e ∈ M i, G.Joins e x y) else (i = j ∧ ∃ e ∈ N i, G.Joins e x y)
  have pick (e : E) (hj : G.Joins e x y) :=
    mem_joinNames_at G M N f i e x (by unfold Graph.Joins at hj; unfold Graph.Inc; tauto)
  split
  next h =>
    constructor <;> rintro ⟨ij,e,he,hj⟩ <;> refine ⟨ij,e,?_,hj⟩ <;>
      simpa only [pick e hj,ite_eq_left h] using he
  next h =>
    constructor <;> rintro ⟨ij,e,he,hj⟩ <;> refine ⟨ij,e,?_,hj⟩ <;>
      simpa only [pick e hj,ite_eq_right h] using he

end Joining
end
end MultiTotal.Rounding
