import MultiTotal.OwnerRestriction
import TotalColoring.SlotsTightIncidence

/-!
# From forbidden colors to forbidden slots in Lemma 12.1

Each forbidden color excludes at most three times the slot parameter.
Sum this bound over the vertices of a class, then over the disjoint
classes. In one column, charge each excluded class to one of its
vertices. This counts paired classes as well as singletons.
-/

namespace MultiTotal.Owners

open Finset TotalColoring.Tight
open scoped Classical
open private count_hits from TotalColoring.SlotsTightIncidence

variable {X V C : Type}

def allowed (U : X → Finset V) (b : V → Finset C) (slots : X → C) (x y : X) :=
  ∀ v ∈ U x, slots y ∉ b v

private theorem excluded {U : X → Finset V} {b : V → Finset C} {slots : X → C}
    {x y : X} (h : ¬allowed U b slots x y) : ∃ v ∈ U x, slots y ∈ b v := by
  by_contra no
  exact h fun v hv mem => no ⟨v,hv,mem⟩

variable [Fintype X] [DecidableEq C] (S : Finset V)
    (U : X → Finset V) (b : V → Finset C) (slots : X → C)
    {α g z d : ℝ}

theorem allowed_charge (cap : ∀ c, ((univ.filter fun y => slots y = c).card : ℝ) ≤ 3*g)
    (x : X) :
    ((omitted (allowed U b slots) x).card : ℝ) ≤ 3*g * ∑ v ∈ U x, ((b v).card : ℝ) := by
  let fiber (c : C) := univ.filter fun y => slots y = c
  let lost (v : V) := (b v).biUnion fiber
  have sub : omitted (allowed U b slots) x ⊆ (U x).biUnion lost := by
    intro y hy
    obtain ⟨v,hv,mem⟩ := excluded (mem_filter.mp hy).2
    exact mem_biUnion.mpr ⟨v,hv,mem_biUnion.mpr ⟨_,mem,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum,mul_sum]
  refine sum_le_sum fun v _ => ?_
  unfold lost
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (s := b v) fun c _ => cap c).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem allowed_rows (inside : ∀ x, U x ⊆ S) (small : ∀ x, (U x).card ≤ 2)
    (gn : 0 ≤ g) (ad : 0 ≤ α*d)
    (cap : ∀ c, ((univ.filter fun y => slots y = c).card : ℝ) ≤ 3*g)
    (few : ∀ v ∈ S, ((b v).card : ℝ) ≤ 2*α*d) (x : X) :
    ((omitted (allowed U b slots) x).card : ℝ) ≤ 12*α*g*d := by
  have n : ((U x).card : ℝ) ≤ 2 := by exact_mod_cast small x
  have nn : 0 ≤ 2*α*d := by rw [mul_assoc]; exact mul_nonneg (by norm_num) ad
  have count := sum_le_sum (s := U x) fun v hv => few v (inside x hv)
  rw [sum_const,nsmul_eq_mul] at count
  refine (allowed_charge U b slots cap x).trans ?_
  refine (mul_le_mul_of_nonneg_left (count.trans (mul_le_mul_of_nonneg_right n nn))
    (show 0 ≤ 3*g by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem allowed_total (inside : ∀ x, U x ⊆ S)
    (apart : Pairwise fun i j => Disjoint (U i) (U j)) (gn : 0 ≤ g)
    (cap : ∀ c, ((univ.filter fun y => slots y = c).card : ℝ) ≤ 3*g)
    (total : (∑ v ∈ S, ((b v).card : ℝ)) ≤ 200*z*d^2) :
    (∑ x, ((omitted (allowed U b slots) x).card : ℝ)) ≤ 600*g*z*d^2 := by
  have dis : (↑(univ : Finset X) : Set X).PairwiseDisjoint U :=
    fun _ _ _ _ ne => apart ne
  have sub : univ.biUnion U ⊆ S := by
    intro v hv
    obtain ⟨x,_,mem⟩ := mem_biUnion.mp hv
    exact inside x mem
  have le : (∑ v ∈ univ.biUnion U, ((b v).card : ℝ)) ≤ 200*z*d^2 :=
    (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.cast_nonneg _).trans total
  refine (sum_le_sum (s := univ) fun x _ => allowed_charge U b slots cap x).trans ?_
  rw [← mul_sum,← sum_biUnion dis]
  refine (mul_le_mul_of_nonneg_left le (show 0 ≤ 3*g by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem allowed_column (inside : ∀ x, U x ⊆ S)
    (apart : Pairwise fun i j => Disjoint (U i) (U j)) (y : X) :
    Fintype.card X ≤ (column (allowed U b slots) y).card +
      (S.filter fun v => slots y ∈ b v).card := by
  let A (x : X) := allowed U b slots x y
  have lost : (univ.filter fun x => ¬A x).card ≤ (S.filter fun v => slots y ∈ b v).card := by
    apply count_hits U
    · exact fun _ _ _ hx hy => by_contra fun ne => disjoint_left.mp (apart ne) hx hy
    · intro x hx
      obtain ⟨v,hv,mem⟩ := excluded (mem_filter.mp hx).2
      exact ⟨v,hv,mem_filter.mpr ⟨inside x hv,mem⟩⟩
  have split : (column (allowed U b slots) y).card + (univ.filter fun x => ¬A x).card =
      Fintype.card X := (card_filter_add_card_filter_not (s := univ) A).trans card_univ
  omega

end MultiTotal.Owners
