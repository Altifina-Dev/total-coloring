import TotalColoring.BalancePhysical
import TotalColoring.BalanceGrouping

/-! Section 6. Only vertices outside the paired blocks supply elements.
An element belongs to at most one ordinary side, in addition to the
neighbourhood tests indexed by its neighbours. -/

namespace TotalColoring.Host.Parts

open Finset Round
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℝ) (d : ℕ)

def liveZone : Finset (P.Vertex G L d) :=
  univ.filter fun x => ∀ i, P.opposite i ≠ i → x ∉ univ.map (P.embed G L d i)

theorem mem_liveZone (x : P.Vertex G L d) :
    x ∈ P.liveZone G L d ↔ ∀ i, P.opposite i ≠ i → x ∉ univ.map (P.embed G L d i) := by
  rw [liveZone, mem_filter, and_iff_right (mem_univ _)]

private theorem block_live (i : I) (ordinary : P.opposite i = i) :
    P.longSet G L d i ∪ P.shortSet G L d i ⊆ P.liveZone G L d := by
  rw [P.both_sides]
  intro x hx
  obtain ⟨u, _, rfl⟩ := mem_map.mp hx
  apply (P.mem_liveZone G L d _).mpr
  intro j paired hj
  obtain ⟨v, _, eq⟩ := mem_map.mp hj
  have same := P.separate G L d _ _ _ _ eq
  subst j
  exact paired ordinary

theorem long_live (i : I) (ordinary : P.opposite i = i) :
    P.longSet G L d i ⊆ P.liveZone G L d :=
  subset_trans subset_union_left (P.block_live G L d i ordinary)

theorem short_live (i : I) (ordinary : P.opposite i = i) :
    P.shortSet G L d i ⊆ P.liveZone G L d :=
  subset_trans subset_union_right (P.block_live G L d i ordinary)

variable [DecidableEq (P.Vertex G L d)]

theorem liveZone_outside (x : P.Vertex G L d) (hx : x ∈ P.liveZone G L d)
    (S : Finset (P.Vertex G L d)) (hs : S ∈ P.pairedCores G L d) : x ∉ S := by
  have out (i : I) (ne : P.opposite i ≠ i) : x ∉ P.originalPart G L d i := by
    intro mem
    obtain ⟨y, hy, rfl⟩ := mem_map.mp mem
    exact (P.mem_liveZone G L d _).mp hx i ne
      (mem_map.mpr ⟨.inl (.inl ⟨y, hy⟩), mem_univ _, rfl⟩)
  obtain ⟨i, _, rfl⟩ := mem_image.mp hs
  exact fun mem => (mem_union.mp mem).elim (out i.val i.property)
    (out (P.opposite i.val) (P.inv.injective.ne i.property))

private def sideTests : Finset (Finset (P.Vertex G L d)) :=
  univ.filter fun S => ∃ i, P.opposite i = i ∧
    (S = P.longSet G L d i ∨ S = P.shortSet G L d i)

variable {L d} (R : P.Rows G L d)

def watch : Finset (Finset (P.Vertex G L d)) :=
  (univ.image fun y => (P.host G R).neighborFinset y ∩ P.liveZone G L d) ∪
    P.sideTests G L d

theorem mem_watch (S : Finset (P.Vertex G L d)) :
    S ∈ P.watch G R ↔ (∃ y, S = (P.host G R).neighborFinset y ∩ P.liveZone G L d) ∨
      ∃ i, P.opposite i = i ∧ (S = P.longSet G L d i ∨ S = P.shortSet G L d i) := by
  rw [watch, mem_union, sideTests, mem_filter, and_iff_right (mem_univ _), mem_image]
  simp only [mem_univ, true_and, eq_comm (a := S)]

theorem watch_neighbor (y : P.Vertex G L d) :
    (P.host G R).neighborFinset y ∩ P.liveZone G L d ∈ P.watch G R :=
  (P.mem_watch G R _).mpr (.inl ⟨y, rfl⟩)

theorem watch_long (i : I) (ordinary : P.opposite i = i) :
    P.longSet G L d i ∈ P.watch G R :=
  (P.mem_watch G R _).mpr (.inr ⟨i, ordinary, .inl rfl⟩)

theorem watch_short (i : I) (ordinary : P.opposite i = i) :
    P.shortSet G L d i ∈ P.watch G R :=
  (P.mem_watch G R _).mpr (.inr ⟨i, ordinary, .inr rfl⟩)

theorem watch_subset (S : Finset (P.Vertex G L d)) (hs : S ∈ P.watch G R) :
    S ⊆ P.liveZone G L d := by
  rcases (P.mem_watch G R S).mp hs with ⟨_, rfl⟩ | ⟨i, fixed, rfl | rfl⟩
  · exact inter_subset_right
  · exact P.long_live G L d i fixed
  · exact P.short_live G L d i fixed

theorem watch_few (reg : (P.host G R).IsRegularOfDegree d) (x : P.Vertex G L d) :
    ((P.watch G R).filter fun S => x ∈ S).card ≤ d + 1 := by
  rw [watch, filter_union]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · let row (y) := (P.host G R).neighborFinset y ∩ P.liveZone G L d
    have sub : ((univ.image row).filter fun S => x ∈ S) ⊆
        ((P.host G R).neighborFinset x).image row := by
      intro S hs
      obtain ⟨mem, hit⟩ := mem_filter.mp hs
      obtain ⟨y, _, rfl⟩ := mem_image.mp mem
      have adj := ((P.host G R).mem_neighborFinset y x).mp (mem_inter.mp hit).1
      exact mem_image.mpr ⟨y, ((P.host G R).mem_neighborFinset x y).mpr adj.symm, rfl⟩
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    rw [SimpleGraph.card_neighborFinset_eq_degree, reg x]
  · apply card_le_one.mpr
    intro S hs T ht
    obtain ⟨a, ax⟩ := mem_filter.mp hs
    obtain ⟨b, bx⟩ := mem_filter.mp ht
    obtain ⟨i, _, left⟩ := (mem_filter.mp a).2
    obtain ⟨j, _, right⟩ := (mem_filter.mp b).2
    have apart := P.apart G L d
    rcases left with rfl | rfl <;> rcases right with rfl | rfl
    · exact congrArg (P.longSet G L d) (by_contra fun ne =>
        disjoint_left.mp (apart.left ne) ax bx)
    · exact (disjoint_left.mp (apart.sep i j) ax bx).elim
    · exact (disjoint_left.mp (apart.sep j i) bx ax).elim
    · exact congrArg (P.shortSet G L d) (by_contra fun ne =>
        disjoint_left.mp (apart.right ne) ax bx)

namespace Classes

variable {P G R} {γ s : ℝ} {r : ℕ}
    {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    {T : Finset (Finset (P.Vertex G L d))} {J : Fin r → SimpleGraph (P.Vertex G L d)}
    (out : P.Classes G R Q T J γ s)

omit [DecidableEq (P.Vertex G L d)] in
theorem physical_requests (x : P.Vertex G L d) (hx : x ∈ P.liveZone G L d) :
    (univ.filter fun c => out.physical.free c x).card = requests J x := by
  unfold requests
  exact congrArg Finset.card (filter_congr fun c _ =>
    out.physical_free c x ((P.mem_liveZone G L d x).mp hx))

theorem watch_total (lp : 1 ≤ L) (gp : 0 < γ) (gl : γ ≤ 1)
    (S : Finset (P.Vertex G L d)) (hs : S ∈ P.watch G R) :
    (∑ x ∈ S, ((univ.filter fun c => out.physical.free c x).card : ℝ)) ≤ 7008 * d / γ := by
  have eq : (∑ x ∈ S, ((univ.filter fun c => out.physical.free c x).card : ℝ)) =
      ∑ x ∈ S, (requests J x : ℝ) := by
    refine sum_congr rfl fun x hx => ?_
    rw [out.physical_requests x (P.watch_subset G R S hs hx)]
  rw [eq]
  rcases (P.mem_watch G R S).mp hs with ⟨y, rfl⟩ | ⟨i, _, rfl | rfl⟩
  · have slope : 3 + 6 / γ ≤ 7008 / γ := by
      field_simp
      linarith only [gl]
    calc
      _ ≤ ∑ x ∈ (P.host G R).neighborFinset y, (requests J x : ℝ) :=
        sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ => Nat.cast_nonneg _
      _ ≤ (3 + 6 / γ) * d / L := out.neighbors y
      _ ≤ (3 + 6 / γ) * d := div_le_self (by positivity) lp
      _ ≤ 7008 / γ * d := mul_le_mul_of_nonneg_right slope (Nat.cast_nonneg _)
      _ = 7008 * d / γ := div_mul_eq_mul_div _ _ _
  · exact out.long i
  · exact out.short i

end Classes
end
end TotalColoring.Host.Parts
