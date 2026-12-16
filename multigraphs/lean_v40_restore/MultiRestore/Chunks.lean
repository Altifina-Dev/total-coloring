import MultiMain.StageMeans

/-!
Partition a finite test into disjoint pieces of bounded size. Each
full piece accounts for exactly d vertices. At most one smaller
piece is needed, so the additive error is paid at most |A|/d + 1
times.
-/

namespace MultiTotal.Restore

open Finset

variable {V : Type} [DecidableEq V]

private structure Pieces (A : Finset V) (d : ℕ) (T : Finset (Finset V)) : Prop where
  size : ∀ B ∈ T, B.card ≤ d
  sub : ∀ B ∈ T, B ⊆ A
  disjoint : (T : Set (Finset V)).PairwiseDisjoint id
  cover : T.biUnion id = A
  count : T.card * d ≤ A.card + d

private theorem pieces_exist (A : Finset V) (d : ℕ) :
    ∃ T : Finset (Finset V), 0 < d → Pieces A d T := by
  by_cases dp : 0 < d
  · induction A using Finset.strongInductionOn with
    | _ A ih =>
      rcases A.eq_empty_or_nonempty with h | _
      · subst A
        exact ⟨∅,fun _ => ⟨by simp,by simp,by simp,by simp,by simp⟩⟩
      by_cases short : A.card ≤ d
      · refine ⟨{A},fun _ => ⟨by simpa using short,by simp,?_,by simp,by simp⟩⟩
        intro X hx Y hy ne
        change X ∈ ({A} : Finset (Finset V)) at hx
        change Y ∈ ({A} : Finset (Finset V)) at hy
        exact (ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim
      obtain ⟨B,sub,card⟩ := exists_subset_card_eq (show d ≤ A.card by omega)
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
      have smaller : A \ B ⊂ A := (Finset.ssubset_iff_of_subset sdiff_subset).mpr
        ⟨x,sub hx,fun h => (mem_sdiff.mp h).2 hx⟩
      obtain ⟨T,ht⟩ := ih (A \ B) smaller
      have h := ht dp
      have sep : ∀ X ∈ T, Disjoint B X := fun X hX =>
        Finset.disjoint_left.mpr fun _ hb hy => (mem_sdiff.mp (h.sub X hX hy)).2 hb
      refine ⟨insert B T,fun _ => ⟨?_,?_,?_,?_,?_⟩⟩
      · intro X hX
        rcases mem_insert.mp hX with rfl | live
        · exact card.le
        · exact h.size X live
      · intro X hX
        rcases mem_insert.mp hX with rfl | live
        · exact sub
        · exact (h.sub X live).trans sdiff_subset
      · intro X hX Y hY ne
        rcases mem_insert.mp hX with rfl | hx'
        · exact sep Y ((mem_insert.mp hY).resolve_left (Ne.symm ne))
        rcases mem_insert.mp hY with rfl | hy'
        · exact (sep X hx').symm
        · exact h.disjoint hx' hy' ne
      · rw [biUnion_insert,h.cover,id_eq,union_sdiff_of_subset sub]
      · refine (Nat.mul_le_mul_right d (card_insert_le B T)).trans ?_
        have count := h.count
        rw [card_sdiff_of_subset sub,card] at count
        rw [Nat.add_mul,one_mul]
        omega
  · exact ⟨∅,fun h => (dp h).elim⟩

noncomputable def chunks (A : Finset V) (d : ℕ) : Finset (Finset V) :=
  (pieces_exist A d).choose

variable (A : Finset V) {d : ℕ} (dp : 0 < d)
include dp

private theorem chunks_spec : Pieces A d (chunks A d) :=
  (pieces_exist A d).choose_spec dp

theorem chunks_size : ∀ B ∈ chunks A d, B.card ≤ d :=
  (chunks_spec A dp).size

theorem chunks_sub : ∀ B ∈ chunks A d, B ⊆ A :=
  (chunks_spec A dp).sub

theorem chunks_disjoint : (↑(chunks A d) : Set (Finset V)).PairwiseDisjoint id :=
  (chunks_spec A dp).disjoint

theorem chunks_cover : (chunks A d).biUnion id = A :=
  (chunks_spec A dp).cover

theorem chunks_count : (chunks A d).card * d ≤ A.card + d :=
  (chunks_spec A dp).count

theorem chunks_bound {m : V → ℕ} {r e : ℝ} (en : 0 ≤ e)
    (test : ∀ B ∈ chunks A d, (∑ x ∈ B,(m x:ℝ)) ≤ r*B.card + e) :
    (∑ x ∈ A,(m x:ℝ)) ≤ r*A.card + ((A.card:ℝ)/d + 1)*e := by
  have count : ((chunks A d).card:ℝ) ≤ (A.card:ℝ)/d + 1 := by
    have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr dp
    rw [← sub_le_iff_le_add,le_div_iff₀ pos,sub_mul,one_mul,sub_le_iff_le_add]
    exact_mod_cast chunks_count A dp
  have cover := chunks_cover A dp
  have sep := chunks_disjoint A dp
  have total : ∑ B ∈ chunks A d, (B.card:ℝ) = A.card := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast ((card_biUnion sep).symm.trans (congrArg Finset.card cover))
  calc
    _ = ∑ B ∈ chunks A d, ∑ x ∈ B, (m x:ℝ) := by
      conv_lhs => rw [← cover,sum_biUnion sep]
      rfl
    _ ≤ ∑ B ∈ chunks A d, (r*B.card + e) := sum_le_sum test
    _ = r*A.card + ((chunks A d).card:ℝ)*e := by
      rw [sum_add_distrib,← mul_sum,total,sum_const,nsmul_eq_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right count en)

end MultiTotal.Restore
