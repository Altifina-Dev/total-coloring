import MultiSplit.Initial
import MultiSplit.Choose
import MultiSplit.Joined
import MultiSplit.VertexComplement
import MultiSplit.Endpoint

/-!
Lemma 14.2. The degree threshold is chosen before the graph,
the cells, the tests and the target degree. The ambient degree
parameter is d, the current degree is k, and the target is m.
-/

namespace MultiTotal.Division

open Finset
open scoped Classical

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J] {G : Graph V E} {p k m d N n : ℕ} {s z : ℝ}

def Permitted (p : ℕ) (z : ℝ) (k m : ℕ) :=
  m = 0 ∨ m = k ∨ (Even m ∧ b₀ p z ≤ m ∧ m ≤ k - b₀ p z)

theorem Plan.divide (P : Plan G J p) {A : Finset E}
    (sc : Scale (2^p) d k N s n) (zp : 0 < z) (le : z ≤ 1) (kp : 0 < k)
    (even : Even k) (ready : P.Ready A k z) (choice : Permitted p z k m) :
    ∃ U, P.Good A U k m N z ∧ P.Good A (A \ U) k (k-m) N z := by
  suffices h : m ≤ k ∧ ∃ U, P.Good A U k m N z by
    obtain ⟨mk,U,good⟩ := h
    exact ⟨U,good,P.complement kp mk ready good⟩
  rcases choice with rfl | rfl | ⟨me,low,high⟩
  · exact ⟨Nat.zero_le _,_,P.empty N zp⟩
  · exact ⟨le_rfl,_,P.full N kp zp ready⟩
  have mk : m ≤ k := by omega
  obtain ⟨D,init⟩ := P.initial sc ready kp even me mk
  obtain ⟨C,pick⟩ := P.choose kp zp low high ready init
  exact ⟨mk,D ∪ C,P.joined kp zp le ready init pick⟩

/-- All conclusions of Lemma 14.2 for the same set of edge names.
The bound N on test sizes can be any integer at most Ld. -/
theorem lemma_14_2 (p : ℕ) {z L : ℝ} (zp : 0 < z) (le : z ≤ 1) (lp : 0 < L) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ k m N : ℕ, z * (Real.log d) ^ 6 ≤ k → k ≤ d →
      (N : ℝ) ≤ L * d → Even k → Permitted p z k m →
      ∀ {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        [Fintype J] [DecidableEq J] {G : Graph V E} (P : Plan G J p) (A : Finset E),
        P.Ready A k z → ∃ U, P.Good A U k m N z ∧ P.Good A (A \ U) k (k-m) N z := by
  obtain ⟨D,large⟩ := scales (2^p) L lp
  refine ⟨max D ⌈Real.exp (1/z)⌉₊,?_⟩
  intro d hd k m N low high cap even choice V E J _ _ _ _ _ _ G P A ready
  obtain ⟨hd,exp⟩ := max_le_iff.mp hd
  have el : Real.exp (1/z) ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast exp)
  have size : 1/z ≤ Real.log d := by
    apply Real.exp_le_exp.mp
    rwa [Real.exp_log ((Real.exp_pos _).trans_le el)]
  have pos : 0 < Real.log d := (by positivity : 0 < 1/z).trans_le size
  have budget := (div_le_iff₀ zp).mp size
  have bound : (Real.log d)^5 ≤ k := by
    refine le_trans ?_ low
    linarith only [mul_le_mul_of_nonneg_left budget (pow_nonneg pos.le 5)]
  have kp : 0 < k := by
    exact_mod_cast (show (0:ℝ) < k from (by positivity : 0 < (Real.log d)^5).trans_le bound)
  obtain ⟨s,n,sc⟩ := large d hd k N bound high cap
  exact P.divide sc zp le kp even ready choice

end MultiTotal.Division
