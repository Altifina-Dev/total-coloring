import MultiTransfer.CoreTotal

/-! The terminal tests of MultiTransfer.Core and MultiTransfer.CoreTotal
at the smaller core widths of the fixed-multiplicity construction.
A core can have an empty second side. -/

namespace MultiTotal.Shortcut

open Finset Walk TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V I C : Type} [Fintype V] [Fintype I] [Fintype C] [DecidableEq V]
    {A B : I → Finset V} {S : Finset V} {starts : C → Finset V}
    {d n : ℕ} {l τ κ g : ℝ}

private theorem positive (lp : 0 < l) (big : 20 ≤ κ * (8*l*d)) :
    0 < κ ∧ (0:ℝ) < d := by
  have pos : 0 < κ * (8*l*d) := by linarith only [big]
  have kp := pos_of_mul_pos_left pos (by positivity)
  have dp := pos_of_mul_pos_right pos kp.le
  exact ⟨kp,pos_of_mul_pos_right dp (by positivity)⟩

theorem ordinary_counts (z : Zones A B S) (lp : 0 < l)
    (size : ∀ i, 8*l*(d:ℝ) ≤ width (A i) (B i))
    (T : Table starts n) (cap : T.EndCap (τ / d))
    (rd : Fintype.card C ≤ d) (tn : 0 ≤ τ) (tp : τ ≤ 1 / 100) (small : 100 * τ ≤ κ)
    (big : 20 ≤ κ * (8*l*d)) : Counts T.law (1/128) (OrdinaryCounts A B d κ) := by
  let K := univ.image fun i => A i ∪ B i
  let m (X : K) := max ((X.val.card : ℝ) / 2) (8*l*d)
  have sep : (K : Set (Finset V)).PairwiseDisjoint id := by
    intro X hx Y hy ne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact z.dis i j (fun eq => ne (by rw [eq]))
  obtain ⟨kp,dp'⟩ := positive lp big
  have dp : 0 < d := Nat.cast_pos.mp dp'
  have lower (X : K) : 8*l*d ≤ m X := le_max_right _ _
  have large (X : K) : 20 ≤ κ * m X :=
    big.trans (mul_le_mul_of_nonneg_left (lower X) kp.le)
  have dims (X : K) : (X.val.card : ℝ) ≤ 2 * m X := by
    linarith only [show (X.val.card : ℝ) / 2 ≤ m X from le_max_left _ _]
  obtain ⟨J,inst,H,k,t,expected,pos,room,fee,ok⟩ :=
    T.core_counts_scale K m sep cap dp rd tn (by linarith only [tp]) small dims large
  refine ⟨J,inst,H,k,t,expected,pos,room,fee,?_⟩
  intro x hx tests i
  let X : K := ⟨A i ∪ B i, mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have mp : 0 < m X := lt_of_lt_of_le (by positivity) (lower X)
  have le : m X ≤ width (A i) (B i) := by
    refine max_le ?_ (size i)
    change ((A i ∪ B i).card : ℝ) / 2 ≤ max ((A i).card : ℝ) (B i).card
    rw [card_union_of_disjoint (z.ab i), Nat.cast_add, div_le_iff₀ (by norm_num : (0:ℝ)<2),
      mul_two]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  obtain ⟨each,total⟩ := (ok x hx tests).strict X dp mp kp
  refine ⟨fun c => lt_of_lt_of_le (each c) ?_, lt_of_lt_of_le total ?_⟩
  · exact Nat.mul_le_mul_left 10 (Nat.ceil_mono (div_le_div_of_nonneg_right le
      (Nat.cast_nonneg d)))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le kp.le) (by norm_num)

theorem terminal_counts (z : Zones A B S) (lp : 0 < l)
    (size : ∀ i, 8*l*(d:ℝ) ≤ width (A i) (B i))
    (T : Table starts n) (cap : T.EndCap (τ / d))
    (rd : Fintype.card C ≤ d) (tn : 0 ≤ τ) (tp : τ ≤ 1 / 100) (small : 100 * τ ≤ κ)
    (big : 20 ≤ κ * (8*l*d)) (ex : C → I → Finset V)
    (each : ∀ c i, ((ex c i).card : ℝ) ≤ 2 * g)
    (total : ∀ i, (∑ c, ((ex c i).card : ℝ)) ≤ κ*l*d)
    (direct : ∀ j a, 0 < T.law.atom j a → a.2 = none →
      ∀ i, a.1 ∈ A i ∪ B i → j.2.val ∈ ex j.1 i) :
    Counts T.law (1/128) (TerminalCounts A B d κ g) := by
  obtain ⟨J,inst,H,k,t,expected,pos,room,fee,ok⟩ :=
    ordinary_counts z lp size T cap rd tn tp small big
  refine ⟨J,inst,H,k,t,expected,pos,room,fee,?_⟩
  intro x hx tests i
  have bound (c : C) : ((terminals x (A i ∪ B i) c).card : ℝ) ≤
      (coreColor x (A i ∪ B i) c).card + ((ex c i).card : ℝ) := by
    rw [← Nat.cast_add, Nat.cast_le]
    exact terminals_le x _ c (fun a => ex a i) fun j nd => direct j (x j) (hx j) nd i
  obtain ⟨kp,dp⟩ := positive lp big
  obtain ⟨per,all⟩ := ok x hx tests i
  constructor
  · intro c
    have wp : 0 < width (A i) (B i) := lt_of_lt_of_le (by positivity) (size i)
    have ceilp : 0 < ⌈width (A i) (B i) / d⌉₊ :=
      Nat.cast_pos.mp ((div_pos wp dp).trans_le (Nat.le_ceil _))
    have ceil1 : (1:ℝ) ≤ ⌈width (A i) (B i) / d⌉₊ := by exact_mod_cast ceilp
    have long : ((coreColor x (A i ∪ B i) c).card : ℝ) ≤
        10 * ⌈width (A i) (B i) / d⌉₊ := by exact_mod_cast (per c).le
    rw [add_mul]
    exact (bound c).trans (add_le_add long ((each c i).trans
      (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans (each c i)) ceil1)))
  · refine (sum_le_sum (fun c _ => bound c)).trans ?_
    rw [sum_add_distrib, ← Nat.cast_sum, sum_coreColor]
    linarith only [all, total i, mul_le_mul_of_nonneg_left (size i) kp.le, big]

end
end MultiTotal.Shortcut
