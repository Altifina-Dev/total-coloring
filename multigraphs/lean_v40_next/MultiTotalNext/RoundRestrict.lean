import MultiTotalNext.RoundReserve

/-!
# Restriction of the two regular factors to an original copy

Use one common set of names for the original, deleted, and artificial
edges. A is the regular auxiliary graph and B the original edges of one
copy on W. This representation permits arbitrary other copies.
-/

namespace MultiTotal.Factor

open Finset TotalColoring.Split TotalColoring.Reserve
open scoped Classical

variable {V E I : Type} [Fintype E] [DecidableEq E] (G : Graph V E)
    {A B R H : Finset E} {W : Finset V} {d N j k h : ℕ} {β σ : ℝ}

structure Copy (A B : Finset E) (W : Finset V) : Prop where
  extra : ∀ x ∈ W, (G.star (A \ B) x).card ≤ 1
  deleted : ∀ x ∈ W, (G.star (B \ A) x).card ≤ 2
  inside : ∀ e ∈ A, G.a e ∈ W → G.b e ∈ W → e ∈ B

omit [Fintype E] in
theorem retained (T U : Finset E) (x : V) :
    (G.star (T \ U) x).card + (G.star (T ∩ U) x).card = (G.star T x).card := by
  have eq : T \ (T ∩ U) = T \ U := by ext; simp
  simpa only [eq] using star_sub G (show T ∩ U ⊆ T from inter_subset_left) x

omit [Fintype E] in
theorem Copy.degree (copy : Copy G A B W) (sub : H ⊆ A)
    (reg : ∀ x, (G.star H x).card = h) (x) (hx : x ∈ W) :
    (G.star (H ∩ B) x).card = h ∨ (G.star (H ∩ B) x).card + 1 = h := by
  have inc : G.star (H \ B) x ⊆ G.star (A \ B) x := by
    refine filter_subset_filter _ ?_
    intro e he
    exact mem_sdiff.mpr ⟨sub (mem_sdiff.mp he).1, (mem_sdiff.mp he).2⟩
  have le := (card_le_card inc).trans (copy.extra x hx)
  have eq := retained G H B x
  rw [reg] at eq
  omega

theorem Copy.internal (copy : Copy G A B W) (sub : H ⊆ A) (S : Finset V) (hs : S ⊆ W) :
    count G (H ∩ B) S = count G H S := by
  suffices eq : G.inside S ∩ (H ∩ B) = G.inside S ∩ H by rw [count, count, eq]
  ext e
  constructor
  · intro he
    exact mem_inter.mpr ⟨(mem_inter.mp he).1, (mem_inter.mp (mem_inter.mp he).2).1⟩
  · intro he
    obtain ⟨hi, inH⟩ := mem_inter.mp he
    obtain ⟨_, a, b⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨hi, mem_inter.mpr ⟨inH, copy.inside e (sub inH) (hs a) (hs b)⟩⟩

theorem Copy.approx (copy : Copy G A B W) (sub : H ⊆ A)
    (dp : 1 ≤ d) (nn : 0 ≤ σ) (one : σ ≤ 1)
    (approx : ∀ S : Finset V, S.card ≤ N →
      |count G H S - σ * count G A S| ≤ 22 * err d * S.card)
    (S : Finset V) (hs : S ⊆ W) (sm : S.card ≤ N) :
    |count G (H ∩ B) S - σ * count G B S| ≤ 23 * err d * S.card := by
  rw [copy.internal G sub S hs]
  have near := abs_le.mp (approx S sm)
  have eq := count_sub G (show A ∩ B ⊆ B from inter_subset_right) S
  have diff : B \ (A ∩ B) = B \ A := by ext; simp
  rw [diff, copy.internal G Subset.rfl S hs] at eq
  have cost := count_cap G (B \ A) S (fun x hx => copy.deleted x (hs hx))
  have pos : 0 ≤ count G (B \ A) S := Nat.cast_nonneg _
  have low := mul_nonneg nn (show 0 ≤ count G B S - count G A S by linarith only [pos, eq])
  have high := mul_le_mul one (show count G B S - count G A S ≤ S.card by
      push_cast at cost
      linarith only [cost, eq])
    (show 0 ≤ count G B S - count G A S by linarith only [pos, eq]) zero_le_one
  have unit : 1 ≤ err d := by simpa [err] using err_mono dp
  have slack := mul_le_mul_of_nonneg_right unit (Nat.cast_nonneg (α := ℝ) S.card)
  rw [abs_le]
  constructor <;> linarith only [low, high, slack, near.1, near.2]

variable [DecidableEq I] {lab : V → E → I}

omit [Fintype E] in
private theorem class_loss {x : V} {q : ℕ} (limit : (G.star (A \ B) x).card ≤ q)
    (lab : V → E → I) (i : I) :
    (classCount G lab (A ∩ B) x i : ℝ) ≤ classCount G lab A x i ∧
    (classCount G lab A x i : ℝ) ≤ classCount G lab (A ∩ B) x i + q := by
  obtain ⟨lo, hi⟩ := class_sub G (show A ∩ B ⊆ A from inter_subset_left) lab x i
  have eq := retained G A B x
  have step : classCount G lab A x i ≤ classCount G lab (A ∩ B) x i + q := by omega
  exact ⟨Nat.cast_le.mpr lo, by exact_mod_cast step⟩

omit [Fintype E] in
theorem Copy.classes (copy : Copy G A B W) (sub : R ⊆ A)
    (nn : 0 ≤ σ) (small : σ ≤ 1 / 4)
    (approx : ∀ x i, |(classCount G lab R x i : ℝ) - σ * classCount G lab A x i| ≤ 4)
    (x) (hx : x ∈ W) (i : I) :
    |(classCount G lab (R ∩ B) x i : ℝ) - σ * classCount G lab B x i| ≤ 6 := by
  have inc : G.star (R \ B) x ⊆ G.star (A \ B) x := by
    refine filter_subset_filter _ ?_
    intro e he
    exact mem_sdiff.mpr ⟨sub (mem_sdiff.mp he).1, (mem_sdiff.mp he).2⟩
  have r := class_loss G ((card_le_card inc).trans (copy.extra x hx)) lab i
  have b := class_loss G (copy.deleted x hx) lab i
  have a := class_loss G (copy.extra x hx) lab i
  rw [inter_comm B A] at b
  push_cast at r b a
  have near := abs_le.mp (approx x i)
  have lo : (classCount G lab B x i : ℝ) ≤ classCount G lab A x i + 2 :=
    by linarith only [a.1, b.2]
  have hi : (classCount G lab A x i : ℝ) ≤ classCount G lab B x i + 1 :=
    by linarith only [b.1, a.2]
  have lower := mul_le_mul_of_nonneg_left lo nn
  have upper := mul_le_mul_of_nonneg_left hi nn
  rw [abs_le]
  constructor <;> linarith only [r.1, r.2, near.1, near.2, small, lower, upper]

theorem Factors.restrict (data : Factors G A R H lab d N j k h β)
    (copy : Copy G A B W) (dp : 1 ≤ d) (hj : 2 ≤ j) :
    (∀ x ∈ W, (G.star (R ∩ B) x).card = k ∨ (G.star (R ∩ B) x).card + 1 = k) ∧
    (∀ x ∈ W, (G.star (H ∩ B) x).card = h ∨ (G.star (H ∩ B) x).card + 1 = h) ∧
    (∀ x ∈ W, ∀ i, |(classCount G lab (R ∩ B) x i : ℝ) -
        share j * classCount G lab B x i| ≤ 6) ∧
    (∀ S ⊆ W, S.card ≤ N →
        |count G (R ∩ B) S - share j * count G B S| ≤ 23 * err d * S.card) ∧
    (∀ S ⊆ W, S.card ≤ N →
        |count G (H ∩ B) S - (1 - share j) * count G B S| ≤ 23 * err d * S.card) := by
  obtain ⟨pos, small⟩ := share_small hj
  exact ⟨copy.degree G data.jump data.regR, copy.degree G data.start data.regH,
    copy.classes G data.jump pos.le small data.classes,
    copy.approx G data.jump dp pos.le (by linarith only [small]) data.closeR,
    copy.approx G data.start dp (by linarith only [small]) (by linarith only [pos]) data.closeH⟩

end MultiTotal.Factor
