import MultiShortcut.Occupied
import MultiShortcut.Home
import MultiShortcut.Round
import MultiWalk.Rounded

/-! Rounding a cut twice. First choose whole cores. Next put
the designated high exterior vertices with their home cores.
Only occupied vertices of included cores can now count as
targets without belonging to the live set. -/

namespace MultiTotal.Shortcut

open Finset TotalColoring.StoppedWalk
open scoped symmDiff

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {Q : Matrix V V ℝ}
    {d N n k μ l β b : ℝ} {S W H : Finset V} {home : V → Option I}

structure Window (C : I → Finset V) (Q : Matrix V V ℝ) (S W H : Finset V)
    (home : V → Option I) (d N n k μ l β b : ℝ) : Prop where
  dp : 0 < d
  mp : 1 ≤ μ
  lp : 0 < l
  bn : 0 ≤ b
  first : n+67*μ*β ≤ N
  second : n+67*μ*β ≤ 8*n
  third : 67*μ*β ≤ k/4
  fourth : 2*b*(n/l) ≤ k/4
  large : ∀ i, 8*l*d ≤ (C i).card
  cover : ∀ x ∈ W, x ∈ S ∨ ∃ i, x ∈ C i
  occupied : ∀ i, ((C i ∩ W).card:ℝ) ≤ 2*b*d
  assigned : ∀ x ∈ H, ∃ i, home x = some i
  sep : ∀ i, Disjoint H (C i)
  heavy : ∀ x ∈ H, ∀ i, home x = some i → 7/(40*μ) ≤ ∑ y ∈ C i, Q x y

set_option maxHeartbeats 800000 in
theorem rounded (h : Kernel Q) (A B : I → Finset V) (ab : ∀ i, Disjoint (A i) (B i))
    (dis : ∀ i j, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j))
    (ordinary : ∀ i, B i = ∅ → ∀ x ∈ A i, ∀ y ∈ A i, x ≠ y →
      0.99 ≤ ((A i).card:ℝ) * Q x y)
    (size : ∀ i, (B i).Nonempty →
      0.9 * max ((A i).card:ℝ) (B i).card ≤ min ((A i).card:ℝ) (B i).card)
    (lower : ∀ i x, x ∈ A i → ∀ y, y ∈ B i →
      0.99 ≤ max ((A i).card:ℝ) (B i).card * Q x y)
    (p : Window (fun i => A i ∪ B i) Q S W H home d N n k μ l β b)
    (U : Finset V) (small : (U.card:ℝ) ≤ n*d) (many : k*d ≤ ((U ∩ W).card:ℝ))
    (low : cut Q U < β*d) :
    ∃ Y : Finset V, (Y.card:ℝ) ≤ N*d ∧ (∀ i, A i ∪ B i ⊆ Y ∨ Disjoint (A i ∪ B i) Y) ∧
      (∀ x ∈ H, ∀ i, home x = some i → (x ∈ Y ↔ A i ∪ B i ⊆ Y)) ∧
      ((included (fun i => A i ∪ B i) Y).card:ℝ) ≤ n/l ∧
      k/2*d ≤ ((Y ∩ S).card:ℝ) ∧ cut Q Y < 68*μ*β*d := by
  obtain ⟨T,_,whole,edit,cost⟩ := shortcut_round h A B ab dis ordinary size lower U
  have mp : 0 < μ := lt_of_lt_of_le zero_lt_one p.mp
  obtain ⟨Y,blocks,_,placed,move,pay⟩ := home_round h _ H home p.assigned p.sep mp p.heavy T whole
  have nn : 0 ≤ cut Q U := by
    rw [← sum_cutRow]
    exact sum_nonneg fun x _ => h.cutRow_nonneg U x
  have a := mul_le_mul_of_nonneg_right p.mp nn
  have c := mul_le_mul_of_nonneg_left cost mp.le
  have f := mul_lt_mul_of_pos_left low mp
  have change : ((U ∆ T).card:ℝ) + ((T ∆ Y).card:ℝ) ≤ 67*μ*β*d := by
    linarith only [edit,move,a,c,f,nn]
  have area : (Y.card:ℝ) ≤ (n+67*μ*β)*d := by
    have q := Walk.card_le_change T U
    have r := Walk.card_le_change Y T
    rw [symmDiff_comm T U] at q
    rw [symmDiff_comm Y T] at r
    linarith only [q,r,change,small]
  obtain ⟨number,loss⟩ := occupied_bound p.dp p.lp p.bn dis p.large p.cover p.occupied
    blocks (area.trans (mul_le_mul_of_nonneg_right p.second p.dp.le))
  refine ⟨Y,area.trans (mul_le_mul_of_nonneg_right p.first p.dp.le),blocks,placed,number,?_,?_⟩
  · linarith only [many,Walk.inter_drop U T W,Walk.inter_drop T Y W,loss,change,
      mul_le_mul_of_nonneg_right p.third p.dp.le,mul_le_mul_of_nonneg_right p.fourth p.dp.le]
  · linarith only [pay,cost,a,c,f,nn]

end MultiTotal.Shortcut
