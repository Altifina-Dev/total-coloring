import MultiTotal.Statements
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! Sharpness after Theorem 1.6. For the balanced complete bipartite graph
on two nonempty parts of size s the edge index is s and the total chromatic
number is s + 2. -/

namespace MultiTotal

open Finset
open scoped Classical

/-- K_{s,s}, with edges named by pairs from the two parts. -/
def bipartite (s : ℕ) : Graph (Fin s ⊕ Fin s) (Fin s × Fin s) where
  a e := Sum.inl e.1
  b e := Sum.inr e.2
  ne _ := by simp

namespace bipartite

variable {s : ℕ}

private theorem simple (s : ℕ) : (bipartite s).mu ≤ 1 := by
  refine Finset.sup_le fun v _ => Finset.sup_le fun w _ => card_le_one.mpr ?_
  rintro ⟨x, y⟩ h ⟨x', y'⟩ h'
  cases v <;> cases w <;> simp [Graph.bundle, Graph.Inc, bipartite] at h h' ⊢ <;> grind

private theorem right_star (y : Fin s) :
    ((bipartite s).star univ (.inr y)).card = s := by
  have eq : (bipartite s).star univ (.inr y) = univ.image (fun x => (x, y)) := by
    ext ⟨x, z⟩
    simp [Graph.Inc, bipartite, eq_comm]
  rw [eq, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    card_univ, Fintype.card_fin]

/-- Row and column shifts of the cyclic group yield a proper s-coloring. -/
private theorem latin (s : ℕ) :
    (bipartite s).Proper univ (fun e => (e.1 + e.2).val) := by
  rintro v ⟨x, y⟩ he ⟨x', y'⟩ he' eq
  have h : x + y = x' + y' := Fin.ext eq
  cases v with
  | inl a =>
    simp [Graph.Inc, bipartite] at he he'
    subst x
    subst x'
    exact Prod.ext rfl (add_left_cancel h)
  | inr b =>
    simp [Graph.Inc, bipartite] at he he'
    subst y
    subst y'
    exact Prod.ext (add_right_cancel h) rfl

private theorem upper (s : ℕ) : (bipartite s).Total (s + 2) := by
  let u : Fin s ⊕ Fin s → ℕ := Sum.elim (fun _ => s) (fun _ => s + 1)
  refine ⟨u, fun e => (e.1 + e.2).val, ⟨?_, ?_⟩, latin s, ?_⟩
  · intro v
    cases v <;> simp [u]
  · intro e
    simp [bipartite, u]
  · intro e
    have hc := (e.1 + e.2).isLt
    refine ⟨lt_of_lt_of_le hc (Nat.le_add_right _ _), ?_⟩
    intro v hv
    rcases hv with rfl | rfl <;> simp only [u, bipartite, Sum.elim_inl, Sum.elim_inr] <;> omega

/-- The color of any left vertex must occur at each right vertex on an edge.
Those edges have distinct left endpoints, so they also cover the chosen vertex. -/
private theorem lower (hs : 0 < s) : ¬ (bipartite s).Total (s + 1) := by
  rintro ⟨u, c, ⟨hu, ha⟩, hc, hr⟩
  let a : Fin s := ⟨0, hs⟩
  have hit (y : Fin s) : ∃ x : Fin s, c (x, y) = u (.inl a) := by
    let L := (bipartite s).star univ (.inr y)
    have fresh : u (.inr y) ∉ L.image c := by
      intro h
      obtain ⟨e, he, eq⟩ := mem_image.mp h
      exact (hr e).2 _ (((bipartite s).mem_star.mp he).2) eq
    have full : insert (u (.inr y)) (L.image c) = range (s + 1) := by
      apply eq_of_subset_of_card_le
      · exact insert_subset (mem_range.mpr (hu _))
          (image_subset_iff.mpr fun e _ => mem_range.mpr (hr e).1)
      · rw [card_range, card_insert_of_notMem fresh, card_image_iff.mpr (hc (.inr y)), right_star]
    have h : u (.inl a) ∈ insert (u (.inr y)) (L.image c) := by
      rw [full]
      exact mem_range.mpr (hu _)
    obtain ⟨⟨x, z⟩, he, eq⟩ := mem_image.mp ((mem_insert.mp h).resolve_left (ha (a, y)))
    have hzy : z = y := by simpa [L, Graph.Inc, bipartite] using he
    exact ⟨x, hzy ▸ eq⟩
  choose f hf using hit
  have inj : Function.Injective f := by
    intro y z eq
    have hz : (f z, z) ∈ (bipartite s).star univ (.inl (f y)) :=
      (bipartite s).mem_star.mpr ⟨mem_univ _, Or.inl (congrArg Sum.inl eq.symm)⟩
    have hy : (f y, y) ∈ (bipartite s).star univ (.inl (f y)) :=
      (bipartite s).mem_star.mpr ⟨mem_univ _, Or.inl rfl⟩
    exact congrArg Prod.snd (hc _ hy hz ((hf y).trans (hf z).symm))
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective inj a
  exact (hr (f y, y)).2 (.inl a) (Or.inl (congrArg Sum.inl hy)) (hf y)

end bipartite

theorem bipartite_sharp {s : ℕ} (hs : 0 < s) :
    (bipartite s).mu = 1 ∧ (bipartite s).delta = s ∧
    (bipartite s).index = s ∧ (bipartite s).chi = s + 2 := by
  have hd : s ≤ (bipartite s).delta :=
    (bipartite.right_star (⟨0, hs⟩ : Fin s)).symm.le.trans ((bipartite s).deg_le _)
  have he : (bipartite s).Edges s :=
    ⟨fun e => (e.1 + e.2).val, bipartite.latin s, fun e => (e.1 + e.2).isLt⟩
  have hdi := (bipartite s).delta_le_index
  have hm := (bipartite s).mu_pos (hs.trans_le hd)
  have ht : s + 1 < (bipartite s).chi :=
    lt_of_not_ge fun h => bipartite.lower hs ((bipartite s).total_chi.mono h)
  exact ⟨le_antisymm (bipartite.simple s) hm, le_antisymm (hdi.trans he.index_le) hd,
    le_antisymm he.index_le (hd.trans hdi), le_antisymm (bipartite.upper s).chi_le ht⟩

end MultiTotal
