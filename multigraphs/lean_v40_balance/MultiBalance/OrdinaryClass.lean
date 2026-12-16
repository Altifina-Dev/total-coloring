import MultiMain.Tally
import MultiTotalNext.RoundSpanning
import MultiTotal.BalanceChains

/-!
## Color classes on the original edge names

Recoloring the spanning graph changes the partition of the retained
names. Each new class is a matching and its incidence count on a set
is the number of vertices of that set covered by the color.
-/

namespace MultiTotal.Stage

open Finset Graph
open scoped Classical
noncomputable section

variable {V E K : Type} {G : Graph V E} {Z : Finset E}

def paintClass (A : (G.spanning Z).Painting K) (j : K) : Finset E :=
  Z.filter fun e => ∃ h : e ∈ Z, A.color ⟨e,h⟩ = j

variable (A : (G.spanning Z).Painting K)

theorem mem_paintClass {j : K} {e : E} :
    e ∈ paintClass A j ↔ ∃ h : e ∈ Z, A.color ⟨e,h⟩ = j := by
  refine ⟨fun he => (mem_filter.mp he).2, ?_⟩
  rintro ⟨h, eq⟩
  exact mem_filter.mpr ⟨h, h, eq⟩

theorem paintClass_sub (j : K) : paintClass A j ⊆ Z := filter_subset _ _

theorem paintClass_matching (j : K) : G.Matching (paintClass A j) := by
  intro x
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨ej, ex⟩ := G.mem_star.mp he
  obtain ⟨fj, fx⟩ := G.mem_star.mp hf
  obtain ⟨ez, ec⟩ := (mem_paintClass A).mp ej
  obtain ⟨fz, fc⟩ := (mem_paintClass A).mp fj
  exact congrArg Subtype.val (A.proper (v := x) (e := ⟨e, ez⟩) (f := ⟨f, fz⟩)
    ex fx (ec.trans fc.symm))

theorem paintClass_disjoint : Pairwise fun i j => Disjoint (paintClass A i) (paintClass A j) := by
  intro i j ne
  refine disjoint_left.mpr ?_
  intro e hi hj
  obtain ⟨_, ei⟩ := (mem_paintClass A).mp hi
  obtain ⟨_, ej⟩ := (mem_paintClass A).mp hj
  exact ne (ei.symm.trans ej)

theorem paintClass_union [Fintype K] [DecidableEq E] :
    univ.biUnion (paintClass A) = Z := by
  ext e
  constructor
  · intro he
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp he
    exact paintClass_sub A j hj
  · intro he
    exact mem_biUnion.mpr ⟨A.color ⟨e,he⟩, mem_univ _, (mem_paintClass A).mpr ⟨he,rfl⟩⟩

theorem paintClass_hit (j : K) (x : V) :
    A.hit j x ↔ (G.star (paintClass A j) x).Nonempty := by
  constructor
  · rintro ⟨⟨e,h⟩, ex, ec⟩
    exact ⟨e, G.mem_star.mpr ⟨(mem_paintClass A).mpr ⟨h,ec⟩,ex⟩⟩
  · rintro ⟨e,he⟩
    obtain ⟨ej,ex⟩ := G.mem_star.mp he
    obtain ⟨ez,ec⟩ := (mem_paintClass A).mp ej
    exact ⟨⟨e,ez⟩,ex,ec⟩

theorem paintClass_hits (S : Finset V) (j : K) :
    hits G S (paintClass A j) = A.coverage S j := by
  rw [hits, Painting.coverage, card_filter]
  refine sum_congr rfl fun x _ => ?_
  have one := paintClass_matching A j x
  rw [paintClass_hit, ← card_pos]
  split <;> omega

theorem paintClass_misses (S : Finset V) (j : K) :
    hits G S (paintClass A j) + (S.filter fun x => ¬ A.hit j x).card = S.card := by
  rw [paintClass_hits, Painting.coverage]
  exact card_filter_add_card_filter_not (s := S) (A.hit j)

end
end MultiTotal.Stage
