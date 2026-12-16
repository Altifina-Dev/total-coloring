import MultiDistribution.Copies
import MultiDistribution.Law
import MultiDistribution.Copy
import MultiDistribution.Pad

/-! Reduction to an odd obstruction in a single copy. -/

namespace MultiTotal.Distribution.Layer

open Finset
open scoped Classical

variable {V E I C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [Fintype C] [DecidableEq C] {G : Graph V E} {P : Layer G I}
  {Q : Copies P C}

theorem Copies.Valid.law (h : Q.Valid) (base : P.Base)
    (test : ∀ m : V → ℝ, P.LawMiss m → (∀ x, 0 ≤ m x) →
      ∀ S : Finset V, Obstruction Q m S → False) : Nonempty P.Law := by
  apply base.law
  intro m hm mn S odd all hit
  by_contra! cheap
  have large (i) : 2*P.δ ≤ ∑ x ∈ P.B i, m x := (base.amt i).trans_eq (hm.mass i).symm
  have below : (∑ x ∈ S, m x) < 1 := by
    exact lt_of_le_of_lt (le_add_of_nonneg_left
      (mul_nonneg base.rate_nn (Nat.cast_nonneg _))) cheap
  have few : (S ∩ Q.pad).card ≤ P.n := by
    have le := sum_le_sum_of_subset_of_nonneg (show S ∩ Q.pad ⊆ S from inter_subset_left)
      (f := m) (fun x _ _ => mn x)
    rw [regular_miss (P := P) hm (inter_subset_right.trans h.regular)] at le
    have np : 0 < (P.n:ℝ) := by exact_mod_cast base.np
    exact Nat.le_of_lt (Nat.cast_lt.mp ((div_lt_one np).mp (le.trans_lt below)))
  have ds : P.δ ≤ 0.1 := by
    have mp : (1:ℝ) ≤ P.μ := by exact_mod_cast base.mp
    have pos : 0 < 20 * (P.μ:ℝ) := by linarith only [mp]
    rw [δ,div_le_iff₀ pos]
    linarith only [mp]
  have pay : 2*P.δ ≤ ∑ x ∈ S, m x := by
    obtain ⟨i,hi⟩ := hit
    exact (large i).trans (sum_le_sum_of_subset_of_nonneg hi (fun x _ _ => mn x))
  have outside := no_padding G P.F Q.virt Q.pad P.r P.δ m h.virtual h.ends h.degree
    h.sparse base.rate_nn ds pay (sum_nonneg (fun x _ => mn x)) cheap few
  have regular (T) (sub : T ⊆ P.M) (ne : T.Nonempty) :
      1-P.δ ≤ P.r * (G.boundary T ∩ Q.H).card + ∑ x ∈ T, m x := by
    rw [regular_miss (P := P) hm sub]
    exact (sub_le_sub_left h.loss _).trans
      (regular_deleted G P.F P.M base.rate base.reg base.mult base.gap base.kp base.np
        base.gp h.sub h.en h.small h.removed sub ne)
  obtain ⟨j,od,whole,group,low⟩ := copy_reduce G P.F Q.H P.r m P.M P.B Q.tag h.sub
    base.rate_nn mn base.delta_pos base.groups h.same h.internal large regular odd all hit cheap
  exact test m hm mn _ ⟨od,whole,group,(fun _ hx _ hy =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm),
    outside.mono_left (filter_subset _ _),low⟩

end MultiTotal.Distribution.Layer
