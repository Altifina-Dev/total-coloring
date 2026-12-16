import MultiTransition.LocalTests
import MultiRounding.Usage

/-! A reader can see a local test only through the first endpoint of
a name it contains. The two endpoints of this name give the only
possible centers of the test. -/

namespace MultiTotal.Transition

open Finset Division Rounding

variable {V E J : Type} {G : Graph V E} {p d : ℕ}
    [Fintype V] [DecidableEq V] [DecidableEq E] (P : Plan G J p) (A : Finset E)

theorem local_readers (cap : ∀ x, (G.star A x).card ≤ d) (hd : 2 ≤ d) (pd : p ≤ d)
    (x : V) : ((localTests P A).filter fun D => x ∈ scope G D).card ≤ d^6 := by
  let rows := fun e => localRow P A (G.a e) ∪ localRow P A (G.b e)
  have size (y : V) : (localRow P A y).card ≤ 5*d := by
    have := cap y
    have := localRow_card P A y
    omega
  have two (e : E) : (rows e).card ≤ 10*d := by
    exact (card_union_le _ _).trans ((Nat.add_le_add (size _) (size _)).trans_eq (by omega))
  have sub : ((localTests P A).filter fun D => x ∈ scope G D) ⊆ (G.star A x).biUnion rows := by
    intro D hD
    obtain ⟨hit,read⟩ := mem_filter.mp hD
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp hit
    obtain ⟨e,he,eq⟩ := mem_image.mp read
    obtain ⟨ha,inc⟩ := G.mem_star.mp (localRow_sub P A y hy he)
    refine mem_biUnion.mpr ⟨e,G.mem_star.mpr ⟨ha,Or.inl eq⟩,?_⟩
    rcases inc with rfl | rfl
    · exact mem_union_left _ hy
    · exact mem_union_right _ hy
  have power : 10 ≤ d^4 := (show 10 ≤ 2^4 by decide).trans (Nat.pow_le_pow_left hd 4)
  calc
    _ ≤ ∑ e ∈ G.star A x, (rows e).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _e ∈ G.star A x, 10*d := sum_le_sum fun e _ => two e
    _ ≤ d*(10*d) := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (cap x)
    _ ≤ d*(d^4*d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ power)
    _ = d^6 := by ring

theorem local_tests (cap : ∀ x, (G.star A x).card ≤ d) (hd : 2 ≤ d) (pd : p ≤ d) :
    Stars P A (localTests P A) ∧
    (∀ D ∈ localTests P A, ∃ x, ∀ e ∈ D, G.Inc x e) ∧
    (∀ D ∈ localTests P A, D.card ≤ d) ∧
    ∀ x, ((localTests P A).filter fun D => x ∈ scope G D).card ≤ d^6 := by
  refine ⟨local_stars P A,?_,?_,local_readers P A cap hd pd⟩
  · intro D hD
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hD
    exact ⟨x,fun _ he => (G.mem_star.mp (localRow_sub P A x hx he)).2⟩
  · intro D hD
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hD
    exact (card_le_card (localRow_sub P A x hx)).trans (cap x)

end MultiTotal.Transition
