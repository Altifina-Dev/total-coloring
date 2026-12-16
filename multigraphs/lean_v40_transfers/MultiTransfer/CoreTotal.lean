import MultiTransfer.Core
import TotalColoring.FlowCoreTerminals

/-! The direct transfers to a given core are indexed by exceptional
starts assigned to it. Adding them needs no further random tests. -/

namespace MultiTotal.Walk

open Finset TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V I C : Type} [Fintype V] [Fintype I] [Fintype C] [DecidableEq V]
    {A B : I → Finset V} {S : Finset V} {starts : C → Finset V}
    {d n : ℕ} {τ κ g : ℝ}

def TerminalCounts (A B : I → Finset V) (d : ℕ) (κ g : ℝ)
    (x : Index starts → Pick V n) : Prop :=
  ∀ i, (∀ c, ((terminals x (A i ∪ B i) c).card : ℝ) ≤
      (10 + 2 * g) * ⌈width (A i) (B i) / d⌉₊) ∧
    (∑ c, ((terminals x (A i ∪ B i) c).card : ℝ)) ≤ κ * width (A i) (B i)

theorem Zones.terminal_counts (z : Zones A B S)
    (size : ∀ i, 0.49 * (d:ℝ) ≤ width (A i) (B i))
    (T : Table starts n) (cap : T.EndCap (τ / d))
    (rd : Fintype.card C ≤ d) (tn : 0 ≤ τ) (tp : τ ≤ 1 / 100) (small : 100 * τ ≤ κ)
    (big : 100 ≤ κ * d) (ex : C → I → Finset V)
    (each : ∀ c i, ((ex c i).card : ℝ) ≤ 2 * g)
    (total : ∀ i, (∑ c, ((ex c i).card : ℝ)) ≤ κ * d / 10)
    (direct : ∀ j a, 0 < T.law.atom j a → a.2 = none →
      ∀ i, a.1 ∈ A i ∪ B i → j.2.val ∈ ex j.1 i) :
    Counts T.law (1/128) (TerminalCounts A B d κ g) := by
  obtain ⟨J,inst,H,k,t,expected,pos,room,fee,ok⟩ :=
    z.ordinary_counts size T cap rd tn tp small big
  refine ⟨J,inst,H,k,t,expected,pos,room,fee,?_⟩
  intro x hx tests i
  have bound (c : C) : ((terminals x (A i ∪ B i) c).card : ℝ) ≤
      (coreColor x (A i ∪ B i) c).card + ((ex c i).card : ℝ) := by
    rw [← Nat.cast_add, Nat.cast_le]
    exact terminals_le x _ c (fun a => ex a i) fun j nd => direct j (x j) (hx j) nd i
  have kp : 0 < κ := pos_of_mul_pos_left (show 0 < κ * d by linarith only [big])
    (Nat.cast_nonneg d)
  have dp : (0:ℝ) < d :=
    pos_of_mul_pos_right (show 0 < κ * d by linarith only [big]) kp.le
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
end MultiTotal.Walk
