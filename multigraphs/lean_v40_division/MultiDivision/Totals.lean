import MultiDivision.Averages

/-! Total incidences and missed representatives for a balanced painting. -/

namespace MultiTotal.Graph

open Finset
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype E] [Fintype C] {G : Graph V E}

namespace Painting

theorem total_real (A : G.Painting C) (S : Finset V) :
    (∑ i, (A.coverage S i : ℝ)) = ((∑ x ∈ S, G.deg x : ℕ) : ℝ) := by
  rw [← Nat.cast_sum,A.coverage_total]

theorem coverage_misses (A : G.Painting C) (S : Finset V) :
    (∑ c, (S.filter fun x => ¬ A.hit c x).card) =
      ∑ x ∈ S, (Fintype.card C - G.deg x) := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have eq := card_filter_add_card_filter_not (s := univ) (fun c => A.hit c x)
  rw [A.hit_card,card_univ] at eq
  rw [← card_filter]
  omega

end Painting

namespace PairedParts.Balanced

variable {A : G.Painting C} {F : PairedParts V} {S : Finset V}

/-- Total slack below the number of colors forces a completely
covered color. The range bound then transfers to all other colors. -/
theorem representatives (h : F.Balanced A) (hs : S ∈ F.parts)
    (small : (∑ x ∈ S, (Fintype.card C - G.deg x)) < Fintype.card C) :
    (∃ i, A.coverage S i = S.card) ∧
      ∀ i, (S.filter fun x => ¬ A.hit i x).card ≤ 2 := by
  rw [← A.coverage_misses] at small
  have perfect : ∃ c, (S.filter fun x => ¬ A.hit c x).card = 0 := by
    by_contra! no
    apply small.not_ge
    have le := sum_le_sum (s := univ) (fun c _ => Nat.one_le_iff_ne_zero.mpr (no c))
    simpa using le
  obtain ⟨c,hc⟩ := perfect
  have count (i : C) : A.coverage S i + (S.filter fun x => ¬ A.hit i x).card = S.card :=
    card_filter_add_card_filter_not (s := S) (A.hit i)
  have full := count c
  rw [hc,add_zero] at full
  refine ⟨⟨c,full⟩,fun i => ?_⟩
  have := h.1 S hs c i
  have := count i
  omega

theorem coverage_mean (h : F.Balanced A) (hs : S ∈ F.parts) (i : C) :
    |(A.coverage S i : ℝ) - ((∑ x ∈ S, G.deg x : ℕ) : ℝ) / Fintype.card C| ≤ 2 := by
  rw [← A.total_real]
  exact range_average (fun j => (A.coverage S j : ℝ))
    (fun j k => by exact_mod_cast h.1 S hs j k) i

/-- At an unreplaced part all late incidences are counted on the
part itself. The early sum can be measured in any color indexing. -/
theorem unreplaced (h : F.Balanced A) (hs : S ∈ F.parts)
    {r d : ℕ} {β γ b : ℝ} (gp : 0 < γ) (bn : 0 ≤ β)
    (pal : Fintype.card C + r = d + 2) (low : γ*d ≤ Fintype.card C)
    (total : ((∑ x ∈ S, G.deg x : ℕ) : ℝ) + b = β * d^2)
    (early : |b - r*β*d| ≤ (d:ℝ)^((19:ℝ)/10)) (i : C) :
    (A.coverage S i : ℝ) ≤ β*d + 2 + (d:ℝ)^((9:ℝ)/10) / γ := by
  have pos : (0:ℝ) < Fintype.card C := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  exact (sub_le_iff_le_add.mp (abs_le.mp (h.coverage_mean hs i)).2).trans
    (late_average pos gp bn pal low total early)

end PairedParts.Balanced
end
end MultiTotal.Graph
