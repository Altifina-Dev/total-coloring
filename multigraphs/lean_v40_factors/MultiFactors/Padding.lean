import MultiFactors.Track
import MultiFactors.Load

/-!
Verification of the copy and padding conditions in the matching
distribution. The artificial class bounds the loss in one copy.
The virtual class supplies the lower degree bound in the padding
graph. Its internal edges are included in the induced count on X.
-/

namespace MultiTotal.Division.Frame

open Finset Factor Distribution Distribution.Layer
open scoped Classical

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : Frame P C} {F : Finset E} {k j : ℕ} {b : ℝ}

theorem Track.copies (h : T.Track F k j b T.ε)
    (kp : 0 < k) (dp : 0 < T.D) (en : 0 ≤ T.ε) (small : T.ε ≤ T.g/2)
    (loss : 2*T.ε/T.g ≤ (T.layer F k).δ) (np : 1 ≤ T.n)
    (same : ∀ i, ∀ x ∈ (T.layer F k).B i, ∀ y ∈ (T.layer F k).B i, T.tag x = T.tag y)
    (internal : ∀ e ∈ F, P.realEdge e → T.tag (G.a e) = T.tag (G.b e))
    (pad : T.pad ⊆ P.X)
    (ends : ∀ e ∈ T.virtual, G.a e ∈ T.pad ∧ G.b e ∈ T.pad)
    (large : ∀ x ∈ T.pad, 1-(T.layer F k).δ/2+1/(T.n:ℝ)+T.ε ≤
      ((G.star (T.A ∩ T.virtual) x).card:ℝ)/T.D)
    (sparse : ∀ S ⊆ T.pad, S.card ≤ T.n →
      2*((G.inside S ∩ T.A).card:ℝ) ≤ (0.1-2*T.ε)*T.D*S.card)
    (virt : ∀ x ∈ T.pad, ∃ i, P.cl T.A x i = (G.star (T.A ∩ T.virtual) x).card ∧
      P.cl F x i = (G.star (F ∩ T.virtual) x).card)
    (art : ∀ x, x ∈ P.X ∨ x ∈ P.W → ∃ i, P.cl T.A x i = 0 ∧
      P.cl F x i = (G.star (F \ F.filter P.realEdge) x).card) :
    (T.copies F k).Valid := by
  have pos : 0 < (k:ℝ) := Nat.cast_pos.mpr kp
  have one : 1 ≤ (T.n:ℝ) := by exact_mod_cast np
  refine ⟨filter_subset _ _,same,?_,en,small,loss,?_,?_,inter_subset_left,?_,?_,?_⟩
  · intro e he
    exact internal e (mem_filter.mp he).1 (mem_filter.mp he).2
  · intro x hx
    have reg : x ∈ P.X ∨ x ∈ P.W := mem_union.mp hx
    obtain ⟨i,old,now⟩ := art x reg
    have le := (abs_le.mp (h.classes x reg i)).2
    rw [old,now,Nat.cast_zero,zero_div,sub_zero] at le
    exact (div_le_iff₀ pos).mp le
  · intro x hx
    exact mem_union_left _ (pad hx)
  · intro e he
    exact ends e (mem_inter.mp he).2
  · intro x hx
    obtain ⟨i,old,now⟩ := virt x hx
    have le := (abs_le.mp (h.classes x (.inl (pad hx)) i)).1
    rw [old,now] at le
    have cap : ((G.star (F ∩ T.virtual) x).card:ℝ) ≤ k := by
      exact Nat.cast_le.mpr ((card_le_card (filter_subset_filter _ inter_subset_left)).trans_eq
        (h.regular x (.inl (pad hx))))
    have lower : 1-(T.layer F k).δ/2+1/(T.n:ℝ) ≤
        ((G.star (F ∩ T.virtual) x).card:ℝ)/k := by
      linarith only [le,large x hx]
    exact load_virtual pos one (Nat.cast_nonneg _) cap lower
  · intro S sub size
    have le := (abs_le.mp (h.induced S (sub.trans pad) size)).2
    rw [mass_card,mass_card] at le
    have old : 2*(((G.inside S ∩ T.A).card:ℝ)/T.D) ≤ (0.1-2*T.ε)*S.card := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith only [sparse S sub size]
    have now : 2*(((G.inside S ∩ F).card:ℝ)/k) ≤ 0.1*S.card := by
      linarith only [old,le]
    rw [← mul_div_assoc,div_le_iff₀ pos,mul_right_comm] at now
    have few : ((G.inside S ∩ (F ∩ T.virtual)).card:ℝ) ≤ (G.inside S ∩ F).card :=
      Nat.cast_le.mpr (card_le_card (inter_subset_inter (Subset.refl _) inter_subset_left))
    exact load_sparse pos one (Nat.cast_nonneg _)
      ((mul_le_mul_of_nonneg_left few (by norm_num : (0:ℝ) ≤ 2)).trans now)

end MultiTotal.Division.Frame
