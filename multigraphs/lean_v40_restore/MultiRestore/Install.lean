import MultiRestore.Data
import MultiFactors.Round

/-! Add the level tests before selecting the matchings. The new
incidence exponent exceeds the prior common exponent by two. -/

namespace MultiTotal.Restore

open Finset Stage TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V]

open Division Division.Frame

variable {J C : Type} {p q k g N : ℕ} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {P : Plan G J p} {Z : Frame P C}
    {A : Finset E} {F : Fin q → Finset E} {H : Finset (Finset V)}
    {W U : Finset (Finset E)}

variable {T : Finset (Request V E)} {j : ℕ} {D : Finset E}

private theorem power_room {d : ℕ} (big : 2 ≤ d) (i : ℕ) :
    d^i + d^i*d ≤ d^(i+2) := by
  rw [pow_succ,pow_succ,mul_assoc]
  have pay : 1 + d ≤ d*d := by nlinarith
  simpa only [mul_add,mul_one] using Nat.mul_le_mul_left (d^i) pay

theorem install (big : 2 ≤ Z.D) (np : 0 < N) (sz : Z.n = N*Z.D)
    (fam : Family G D (P.X ∪ P.W) T Z.D N Z.μ g j)
    (base : Z.Tests j N H W U) :
    Z.Tests (j+2) N (H ∪ tests G (P.X ∪ P.W) T Z.D) W U := by
  have dp : 0 < Z.D := by omega
  have cap := power_room big j
  have more := (Nat.le_add_right _ _).trans cap
  have len : Z.D ≤ 1001*(N*Z.D) := (Nat.le_mul_of_pos_left _ np).trans
    (Nat.le_mul_of_pos_left _ (by decide))
  refine ⟨base.mult,?_,?_,?_,base.stars,base.size,fun x => (base.readers x).trans more,
    fun x => (base.more x).trans more,fun B hb => (base.limit B hb).trans more⟩
  · intro B hb
    rcases mem_union.mp hb with h | h
    · exact base.small B h
    · exact (tests_sets G _ T dp _ h).2.trans len
  · intro B hb
    rcases mem_union.mp hb with h | h
    · exact base.kind B h
    · obtain ⟨sub,size⟩ := tests_sets G _ T dp _ h
      exact Or.inl ⟨sub,by rw [sz]; exact size.trans len⟩
  · intro x
    have load (y : V) : (T.filter fun J => y ∈ J.Y).card ≤ Z.D^j/(Z.D+1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (fam.load y)
    have pay := tests_load G (P.X ∪ P.W) T dp fam.deg fam.names load x
    rw [filter_union]
    apply (card_union_le _ _).trans
    exact (Nat.add_le_add (base.few x)
      (pay.trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)))).trans cap

end
end MultiTotal.Restore
