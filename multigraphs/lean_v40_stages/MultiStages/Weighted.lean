import MultiStages.Tests

/-! The weighted tests of Lemma 7.6, Step 1. Each nonzero weight at
a high vertex witnesses a boundary edge of the tested part. We count
these witnesses from the outside of that part, retaining parallel names. -/

namespace MultiTotal.Protect

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] {G : Graph V E}
    {d : ℕ} {η C : ℝ} {S : I → Finset V}

private theorem outside_support (P U : Finset V) (out : ∀ x ∈ U, x ∉ P)
    (inc : ∀ x ∈ U, (G.star (G.boundary P) x).Nonempty) :
    U.card ≤ (G.boundary P).card := by
  have eq : G.boundary Pᶜ = G.boundary P := by
    ext e
    simp [Graph.boundary]
    tauto
  have sub : U ⊆ Pᶜ := fun x hx => mem_compl.mpr (out x hx)
  calc
    _ = ∑ _x ∈ U, 1 := by simp
    _ ≤ ∑ x ∈ U, (G.star (G.boundary P) x).card :=
      sum_le_sum fun x hx => card_pos.mpr (inc x hx)
    _ ≤ ∑ x ∈ Pᶜ, (G.star (G.boundary P) x).card :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _
    _ = _ := by simpa only [eq] using sum_boundary G Pᶜ

variable [Fintype I]

theorem testable_weighted (H : Finset V) (reg : ∀ x, G.deg x = d)
    (sep : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (hd : 2 ≤ d)
    (size : ∀ i, (S i).card ≤ d) (out : ∀ x ∈ H, ∀ i, x ∉ S i)
    (budget : ∀ i, ((G.boundary (S i)).card : ℝ) ≤ η * d ^ 2)
    (cap : 3 * η ≤ C) :
    Testable G S d 2 C (fun f => ∀ i,
      ∑ x ∈ H, G.edgeTo (S i) x / d * f x ≤ 3 * η * d + TotalColoring.Split.err d) := by
  let w (i : I) (x : V) := if x ∈ H then G.edgeTo (S i) x / d else 0
  have dp : 0 < d := by omega
  have pos : (0 : ℝ) < d := by positivity
  have hit (i : I) (x : V) (hx : w i x ≠ 0) :
      x ∈ H ∧ (G.star (G.boundary (S i)) x).Nonempty := by
    have hh : x ∈ H := by
      by_contra ne
      exact hx (by simp [w, ne])
    refine ⟨hh, ?_⟩
    by_contra none
    have empty := not_nonempty_iff_eq_empty.mp none
    exact hx (by simp [w, hh, boundary_outside G (out x hh i), empty])
  have total (i : I) (f : V → ℕ) :
      ∑ x, w i x * f x = ∑ x ∈ H, G.edgeTo (S i) x / d * f x := by
    rw [← sum_subset (subset_univ H) (f := fun x => w i x * (f x : ℝ))
      (fun x _ hx => by simp [w, hx])]
    exact sum_congr rfl fun x hx => by simp [w, hx]
  obtain ⟨count, load⟩ := boundary_trials G S hd reg (fun {i j} ne => sep i j ne) size
  refine ⟨I, inferInstance, w, fun _ => False, fun _ => 3 * η * d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    apply le_trans _ (count i)
    exact outside_support (S i) _ (fun x hx => out x (hit i x (mem_filter.mp hx).2).1 i)
      (fun x hx => (hit i x (mem_filter.mp hx).2).2)
  · intro x
    refine le_trans (card_le_card ?_) (load x)
    exact fun i hi => mem_filter.mpr ⟨mem_univ _, (hit i x (mem_filter.mp hi).2).2⟩
  · intro i x
    unfold w
    split
    · refine ⟨?_, (div_le_one pos).mpr ((G.edgeTo_le_deg _ x).trans_eq (by rw [reg]))⟩
      rw [G.edgeTo_star]
      positivity
    · norm_num
  · intro i
    rw [total]
    exact fees_weighted sep reg dp H out i (budget i)
  · intro i
    simpa using mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg d)
  · intro f h i
    simpa only [total, error, ite_false] using h i

end
end MultiTotal.Protect
