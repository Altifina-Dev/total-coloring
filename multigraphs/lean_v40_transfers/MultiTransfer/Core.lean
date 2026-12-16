import MultiStep.Pair
import TotalColoring.FlowCoreBound

/-! Ordinary transfers to paired cores. Each test uses at least
0.49 d as its scale, even if one side is shorter than the other. -/

namespace MultiTotal.Walk

open Finset TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V I C : Type} [Fintype V] [Fintype I] [Fintype C] [DecidableEq V]
    {A B : I → Finset V} {S : Finset V} {starts : C → Finset V}
    {d n : ℕ} {τ κ : ℝ}

def OrdinaryCounts (A B : I → Finset V) (d : ℕ) (κ : ℝ)
    (x : Index starts → Pick V n) : Prop :=
  ∀ i, (∀ c, (coreColor x (A i ∪ B i) c).card < 10 * ⌈width (A i) (B i) / d⌉₊) ∧
    ((coreAll x (A i ∪ B i)).card : ℝ) < κ * width (A i) (B i) / 2

theorem Zones.ordinary_counts (z : Zones A B S)
    (size : ∀ i, 0.49 * (d:ℝ) ≤ width (A i) (B i))
    (T : Table starts n) (cap : T.EndCap (τ / d))
    (rd : Fintype.card C ≤ d) (tn : 0 ≤ τ) (tp : τ ≤ 1 / 100) (small : 100 * τ ≤ κ)
    (big : 100 ≤ κ * d) : Counts T.law (1/128) (OrdinaryCounts A B d κ) := by
  let K := univ.image fun i => A i ∪ B i
  let m (X : K) := max ((X.val.card : ℝ) / 2) (0.49 * d)
  have sep : (K : Set (Finset V)).PairwiseDisjoint id := by
    intro X hx Y hy ne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact z.dis i j (fun eq => ne (by rw [eq]))
  have kp : 0 < κ := pos_of_mul_pos_left (show 0 < κ * d by linarith only [big])
    (Nat.cast_nonneg d)
  have dp : 0 < d := Nat.cast_pos.mp
    (pos_of_mul_pos_right (show 0 < κ * d by linarith only [big]) kp.le)
  have lower (X : K) : 0.49 * d ≤ m X := le_max_right _ _
  have large (X : K) : 20 ≤ κ * m X := by
    linarith only [big, mul_le_mul_of_nonneg_left (lower X) kp.le]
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

end
end MultiTotal.Walk
