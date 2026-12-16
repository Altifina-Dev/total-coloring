import MultiGrouped.Site
import MultiGrouped.Support

/-! Padding vertices are singleton fibers. This transfers virtual
sparsity on every small set and bounds the other incidences at a
padding vertex, without any restriction on the grouped degrees. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}

structure Padding (C : Grouping P J) (H : Graph (V ⊕ U) F) [Fintype F]
    [DecidableEq F] (W : Finset F) (N d μ : ℕ) : Prop where
  ends : ∀ e ∈ W, ∀ x, H.Inc x e → ¬ C.inside x ∧ ¬ Packing.outer P x
  sparse : ∀ T : Finset (V ⊕ U), T.card ≤ N*d →
    2*((H.inside T ∩ W).card:ℝ) ≤ 0.05*d*T.card
  other : ∀ x, ¬ C.inside x → ¬ Packing.outer P x →
    ((H.star (univ \ W) x).card:ℝ) ≤ d/(100*μ:ℝ)

namespace Padding

variable [Fintype F] [DecidableEq F] {N : ℕ} {W : Finset F}
    (h : Padding C H W N d μ) (S : Support C G H A d) (B : Packing C G μ d θ)
    [Fintype V] [Fintype U] [Fintype J]

def virtual (A W : Finset F) : Finset ↥A := univ.filter fun e => e.val ∈ W

include h in
theorem ends_pad (e : ↥A) (he : e ∈ virtual A W) :
    (S.graph B).a e ∈ B.pad U ∧ (S.graph B).b e ∈ B.pad U := by
  have old := h.ends _ (mem_filter.mp he).2
  have mem (x : V ⊕ U) (hx : H.Inc x e.val) : B.project x ∈ B.pad U := by
    obtain ⟨off,out⟩ := old x hx
    rw [B.outside off]
    exact (B.pad_iff _).mpr out
  exact ⟨mem _ (Or.inl rfl),mem _ (Or.inr rfl)⟩

include h in
theorem sparse_pad (T : Finset (B.Point U)) (sub : T ⊆ B.pad U) (small : T.card ≤ N*d) :
    2*(((S.graph B).inside T ∩ (univ ∩ virtual A W)).card:ℝ) ≤ 0.05*d*T.card := by
  let L := univ.filter fun x : V ⊕ U => B.project x ∈ T
  have sz : L.card ≤ T.card := by
    refine card_le_card_of_injOn B.project (fun x hx => (mem_filter.mp hx).2) ?_
    intro x hx y _ eq
    have off : ¬ C.inside x := by
      intro hx'
      have ix := ((B.mem_pad _).mp (sub (mem_filter.mp hx).2)).1
      obtain ⟨i,z,hz,rfl⟩ := hx'
      rw [B.group hz] at ix
      contradiction
    exact (B.isolated off _ eq.symm).symm
  have le : ((S.graph B).inside T ∩ (univ ∩ virtual A W)).card ≤
      (H.inside L ∩ W).card := by
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro e he
    obtain ⟨a,b⟩ := mem_inter.mp he
    refine mem_inter.mpr ⟨?_,(mem_filter.mp (mem_inter.mp b).2).2⟩
    simp only [inside,mem_filter,mem_univ,true_and,L] at a ⊢
    exact a
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by norm_num : (0:ℝ) ≤ 2)).trans
    ((h.sparse L (sz.trans small)).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr sz) (by positivity)))

include h in
theorem other_pad (z : B.Point U) (hz : z ∈ B.pad U) :
    (((S.graph B).star (univ \ virtual A W) z).card:ℝ) ≤ d/(100*μ:ℝ) := by
  rcases z with x | y
  · have out := (B.pad_iff _).mp hz
    refine le_trans (Nat.cast_le.mpr ?_) (h.other _ x.property out)
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro e he
    obtain ⟨t,inc⟩ := (S.graph B).mem_star.mp he
    rw [← B.outside x.property] at inc
    exact H.mem_star.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun hw =>
      (mem_sdiff.mp t).2 (mem_filter.mpr ⟨mem_univ _,hw⟩)⟩,
      (H.push_inc_iff A _ (S.no_loop B) (B.isolated x.property) e).mp inc⟩
  · have := ((B.mem_pad _).mp hz).1
    contradiction

end Padding
end
end MultiTotal.Graph
