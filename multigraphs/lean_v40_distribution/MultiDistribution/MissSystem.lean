import MultiDistribution.MissFamily
import MultiDistribution.Ordinary
import MultiDistribution.Bipartite

/-! Fill each representative's residual degree. In bipartite groups,
all positive auxiliary weight stays between opposite shores. -/

namespace MultiTotal.Distribution

open Finset
open scoped Classical

variable {V I : Type} [Fintype V] [DecidableEq V]
    {L R : I → Finset V} {w m : V → ℝ} {t : I → ℝ} {δ ρ : ℝ} {M : Finset V}

theorem Assigned.system [Fintype I] (h : Assigned L R w t δ ρ M m)
    (groups : Groups M (fun i => L i ∪ R i))
    (small : δ ≤ 1/2) (regular : 0 ≤ ρ) (amt : ∀ i, 2*δ ≤ t i)
    (dis : ∀ i, Disjoint (L i) (R i))
    (ls : ∀ i, 10000 ≤ (L i).card) (rs : ∀ i, (R i).Nonempty → 10000 ≤ (R i).card)
    (ratio : ∀ i, (R i).Nonempty →
      (0.999:ℝ) * (max (L i).card (R i).card:ℕ) ≤ (min (L i).card (R i).card:ℕ))
    (low : ∀ i, ∀ x ∈ L i ∪ R i, 0 ≤ w x) :
    ∃ a : I → V → V → ℝ,
      System M (fun i => L i ∪ R i) (fun x => 1 - w x - m x) a m δ ∧
      (∀ i, (R i).Nonempty → ∀ x y, a i x y ≠ 0 →
        (x ∈ L i ∧ y ∈ R i) ∨ (x ∈ R i ∧ y ∈ L i)) := by
  let b (x) := 1 - w x - m x
  have one (i) : ∃ a : V → V → ℝ, Pairs (L i ∪ R i) b a ∧
      ((R i).Nonempty → ∀ x y, a x y ≠ 0 →
        (x ∈ L i ∧ y ∈ R i) ∨ (x ∈ R i ∧ y ∈ L i)) := by
    have lo (x) (hx : x ∈ L i ∪ R i) : 0.99 ≤ b x := (h.bounds i x hx).2.2.1
    have hi (x) (hx : x ∈ L i ∪ R i) : b x ≤ 1 :=
      (sub_le_self _ (h.bounds i x hx).1).trans (sub_le_self _ (low i x hx))
    by_cases nonempty : (R i).Nonempty
    · obtain ⟨a,nn,sym,diag,across,total,cut⟩ := bipartite (L i) (R i) b
        (dis i) (le_min (ls i) (rs i nonempty)) (ratio i nonempty) lo hi
        (h.balance i nonempty)
      refine ⟨a,⟨nn,sym,diag,?_,total,cut⟩,fun _ => across⟩
      intro x y nz
      rcases across x y nz with ⟨l,r⟩ | ⟨r,l⟩
      · exact ⟨mem_union_left _ l,mem_union_right _ r⟩
      · exact ⟨mem_union_right _ r,mem_union_left _ l⟩
    · have large := (ls i).trans (card_le_card (show L i ⊆ L i ∪ R i from subset_union_left))
      obtain ⟨a,nn,sym,diag,support,total,cut⟩ := ordinary (L i ∪ R i) b large lo hi
      exact ⟨a,⟨nn,sym,diag,support,total,cut⟩,fun hr => (nonempty hr).elim⟩
  choose a parts across using one
  refine ⟨a,⟨groups,parts,small,?_,fun i x hx => (h.bounds i x hx).2.1,
    fun i => (amt i).trans_eq (h.mass i).symm,fun i x hx => (h.bounds i x hx).2.2.2⟩,across⟩
  intro x
  by_cases hx : x ∈ M
  · exact regular.trans_eq (h.regular x hx).symm
  have inside := mt (groups.regular x).mpr hx
  obtain ⟨i,hi⟩ := not_forall.mp inside
  exact (h.bounds i x (not_not.mp hi)).1

end MultiTotal.Distribution
