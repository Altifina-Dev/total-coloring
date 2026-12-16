import MultiTransfer.Discrepancy
import MultiTotalNext.RoundReserve
import MultiGroup.Names
import MultiGroup.Signed

/-! Removing disjoint early classes subtracts their full incidence
counts. The signed difference on a pair therefore depends on the
sum of the early discrepancies and on two copies of the size gap. -/

namespace MultiTotal.Contacts

open Finset MultiTotal.Group Walk
open scoped Classical
noncomputable section

variable {V E : Type} (G : Graph V E) {M : Finset E}

theorem hits_eq (S : Finset V) (matchings : G.Matching M) :
    hits G M S = (incidences G M S : ℝ) := by
  rw [hits,Nat.cast_inj,card_filter,incidences]
  refine sum_congr rfl fun x _ => ?_
  have one := matchings x
  simp only [← card_pos]
  split <;> omega

variable [DecidableEq E] {r d p : ℕ} {Y : Fin r → Finset E} {D : Finset E}

theorem incidence_split (sub : ∀ c, Y c ⊆ D)
    (sep : Pairwise fun i j => Disjoint (Y i) (Y j)) (S : Finset V) :
    incidences G (D \ univ.biUnion Y) S + (∑ c, incidences G (Y c) S) =
      incidences G D S := by
  have all : univ.biUnion Y ⊆ D := by
    intro e he
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp he
    exact sub c hc
  unfold incidences
  rw [sum_comm (s := univ),← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have dis : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      (fun i => G.star (Y i) x) :=
    fun _ _ _ _ ne => (sep ne).mono (filter_subset _ _) (filter_subset _ _)
  have union : G.star (univ.biUnion Y) x = univ.biUnion fun i => G.star (Y i) x :=
    filter_biUnion _ _ _
  rw [← card_biUnion dis,← union]
  exact Factor.star_sub G all x

theorem signed_identity (sub : ∀ c, Y c ⊆ D) (matchings : ∀ c, G.Matching (Y c))
    (sep : Pairwise fun i j => Disjoint (Y i) (Y j)) (pal : r+p = d+2)
    (A B : Finset V) (total : (incidences G D A:ℝ) - incidences G D B =
      (d:ℝ)*((A.card:ℝ)-B.card)) :
    (signedLate p (incidences G (D \ univ.biUnion Y) A) (incidences G (D \ univ.biUnion Y) B)
      ((A.card:ℤ)-B.card) : ℝ) =
      -2*((A.card:ℝ)-B.card) - ∑ c, discrepancy G (Y c) A B := by
  have eq : (incidences G D A:ℤ) - incidences G D B = (d:ℤ)*((A.card:ℤ)-B.card) := by
    apply Int.cast_injective (α := ℝ)
    simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul]
    exact total
  have id := Group.signed_identity _ _ (fun c => discrepancy G (Y c) A B) eq
    (incidence_split G sub sep A) (incidence_split G sub sep B)
    (p := p) (by rw [Fintype.card_fin,Nat.add_comm]; exact pal)
    (fun c => by rw [discrepancy,hits_eq G A (matchings c),hits_eq G B (matchings c),
      Int.cast_sub,Int.cast_natCast,Int.cast_natCast])
  simpa only [Int.cast_sub,Int.cast_natCast] using id

variable {m a e κ δ η b γ : ℝ} {s : ℤ}

theorem signed_estimate (id : (s:ℝ) = -2*a-e)
    (balance : |e| ≤ 5*b*d + (κ+4*δ)*m) (gap : |a| ≤ 2*η*d) (mass : 4*η ≤ b) :
    |(s:ℝ)| ≤ (κ+4*δ)*m + 6*b*d := by
  obtain ⟨lo,hi⟩ := abs_le.mp balance
  obtain ⟨left,right⟩ := abs_le.mp gap
  have paid := mul_le_mul_of_nonneg_right mass (Nat.cast_nonneg (α := ℝ) d)
  rw [id,abs_le]
  constructor <;> linarith only [lo,hi,left,right,paid]

theorem signed_payment (bound : |(s:ℝ)| ≤ (κ+4*δ)*m + 6*b*d)
    (mn : 0 ≤ m) (wide : m ≤ 1.06*d) (cost : κ+4*δ ≤ γ/10000)
    (tiny : b ≤ γ/10000) (gp : 0 < γ) (low : γ*d ≤ p) :
    100 * |s| ≤ p := by
  have first := mul_le_mul_of_nonneg_right cost mn
  have second := mul_le_mul_of_nonneg_left wide gp.le
  have third := mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg (α := ℝ) d)
  have le : 100 * |(s:ℝ)| ≤ p := by
    linarith only [bound,first,second,third,low,Nat.cast_nonneg (α := ℝ) p]
  exact_mod_cast le

end
end MultiTotal.Contacts
