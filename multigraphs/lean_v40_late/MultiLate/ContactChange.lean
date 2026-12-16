import MultiLate.SiteCount
import MultiMain.Tally
import MultiCut.Origin

/-! A changed star alters the number of incident names in any fixed
mask by at most one. Sum first by vertex for a single color, and first
by color for all colors together. -/

namespace MultiTotal.Walk

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq E] {G : Graph V E}

private theorem masked_change {U Y : Finset E} (old : G.Matching U) (new : G.Matching Y)
    (x : V) (D : Finset E) :
    |((G.star (Y ∩ D) x).card : ℝ) - (G.star (U ∩ D) x).card| ≤
      if G.star Y x ≠ G.star U x then 1 else 0 := by
  have mask (W : Finset E) : G.star (W ∩ D) x = G.star W x ∩ D := by
    ext e
    simp only [Graph.mem_star, mem_inter, and_right_comm]
  rw [mask,mask]
  split
  · have bound (W : Finset E) (thin : G.Matching W) :
        ((G.star W x ∩ D).card : ℝ) ≤ 1 := by
      exact_mod_cast (card_le_card inter_subset_left).trans (thin x)
    exact abs_le.mpr ⟨by linarith [bound U old, Nat.cast_nonneg (α := ℝ) (G.star Y x ∩ D).card],
      by linarith [bound Y new, Nat.cast_nonneg (α := ℝ) (G.star U x ∩ D).card]⟩
  · next eq => rw [not_ne_iff.mp eq, sub_self, abs_zero]

variable {C J : Type} [Fintype C] {U Y' : C → Finset E}
    {part : J → Finset V} {m d : ℕ}

namespace SiteCounts

variable (h : SiteCounts G U Y' part m d) (old : ∀ c, G.Matching (U c))
    (new : ∀ c, G.Matching (Y' c))

include h old new

theorem contact {i : J} {P : Finset V} (hp : P ⊆ part i) (D : Finset E) (c : C) :
    |(Stage.hits G P (Y' c ∩ D) : ℝ) - Stage.hits G P (U c ∩ D)| ≤
      (d:ℝ)^((7:ℝ)/8) + (2*(m:ℝ)+4)*(Real.log d)^2 := by
  simp only [Stage.hits, Nat.cast_sum]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v _ =>
    masked_change (old c) (new c) v D).trans ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hp))).trans (h.sites i c)

theorem color_total (v : V) (D : Finset E) :
    |(∑ c, ((G.star (Y' c ∩ D) v).card : ℝ)) - ∑ c, ((G.star (U c ∩ D) v).card : ℝ)| ≤
      (d:ℝ)^((7:ℝ)/8) + (Real.log d)^2 := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ =>
    masked_change (old c) (new c) v D).trans ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact h.colors v

theorem contact_total (P : Finset V) (D : Finset E) :
    |(∑ c, (Stage.hits G P (Y' c ∩ D) : ℝ)) - ∑ c, (Stage.hits G P (U c ∩ D) : ℝ)| ≤
      (P.card : ℝ) * ((d:ℝ)^((7:ℝ)/8) + (Real.log d)^2) := by
  simp only [Stage.hits, Nat.cast_sum]
  rw [sum_comm, sum_comm (s := univ) (t := P), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const, nsmul_eq_mul] using
    sum_le_sum (s := P) (fun v _ => h.color_total old new v D)

end SiteCounts
end
end MultiTotal.Walk

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk
open scoped Classical

theorem narrow_contact {V E : Type} [Fintype E] [DecidableEq E] (G : Graph V E)
    (X : Finset V) {T : Finset E} (sub : T ⊆ G.inside X) (D : Finset E)
    (P : Finset (↥X)) :
    hits (induced G X) P (narrow G X T ∩ narrow G X D) =
      hits G (P.map (put X)) (T ∩ D) := by
  rw [← narrow_inter, hits, hits, sum_map]
  exact sum_congr rfl fun x _ => narrow_star G X (inter_subset_left.trans sub) x

theorem original_testPart {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    (G : Graph V E) (P : Parts I V) (N d : ℕ) (i : I) :
    (P.part i).map (original G P N d) ⊆ testPart G P N d i := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  exact mem_visitClip.mpr ((block_pad G P _ _).mpr (block_original G P N d hx))

theorem map_original_part {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    (G : Graph V E) (P : Parts I V) (N d : ℕ) (i : I) :
    ((P.part i).map (original G P N d)).map (put (active G P N d)) =
      (P.part i).map Function.Embedding.inl := by
  rw [map_map]
  rfl

end MultiTotal.Stage
