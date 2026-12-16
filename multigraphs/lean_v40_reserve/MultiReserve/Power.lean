import MultiReserve.Paper
import MultiMain.Dyadic

/-! Specialize the universal pair of color counts to the least
admissible power of two. This also supplies the room in the class
estimate for the weight test. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

def ForCounts (j r h : ℕ) (θ η t ε L : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    let T := Walk.step A B (actual (H₀) (narrow (H) (X) R') (k:ℝ))
    Common G P Q A B S R R' F θ η (4*share j) t ε j k r ∧
    (Returns S T Y h d L →
      EarlyRoutes G P Q (X) A B S Y (G.liftNames P Q F) R' r h k (4*share j) η L)

set_option maxHeartbeats 1200000 in
theorem power_choice (j : ℕ) (gl : 4*share j ≤ 1/4) {η ε : ℝ}
    (ep : 0 < ε) (et : 0 < η) (room : 72 * η ≤ ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ m r : ℕ,
      4*share j*d ≤ ((2^m:ℕ):ℝ) ∧ (∀ b : ℕ, 4*share j*d ≤ ((2^b:ℕ):ℝ) → m ≤ b) ∧
      ((2^m:ℕ):ℝ) < 2*(4*share j)*d ∧ r+2^m=d+2 ∧ r ≤ d ∧ d ≤ 2*r ∧
      ∀ {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E) (P : Parts I V)
        {N h : ℕ} (Q : G.PadGraphs P N d) {θ t L : ℝ},
        Chosen G P Q j θ η t ε → 0 < L → 0 < h →
        10 * (1+L) * (20 + 30/(4*share j)) / (4*share j) ≤ N →
        (∀ u : ℝ, |u - (4*share j) / 4 * d| ≤ 3 →
          SmallLoss d h (4*share j) L t ((Real.log d)^2)
            (2*10^8*(d:ℝ)^((1:ℝ)/3)) (2*(Real.log d)^2) u) →
        ForCounts G P Q j r h θ η t ε L := by
  obtain ⟨A,pow⟩ := late_power (by unfold share; positivity) gl
  obtain ⟨B,large⟩ := TotalColoring.Restore.scale_powers 2 le_rfl
  obtain ⟨C,big⟩ := exists_nat_gt (2 / η)
  refine ⟨max A (max B C),?_⟩
  intro d hd
  obtain ⟨a,rest⟩ := max_le_iff.mp hd
  obtain ⟨b,c⟩ := max_le_iff.mp rest
  obtain ⟨m,r,lo,least,hi,split,rd,half⟩ := pow d a
  refine ⟨m,r,lo,least,hi,split,rd,half,?_⟩
  intro V E I _ _ _ G P N h Q θ t L chosen lp hp size loss
  obtain ⟨K,inst,U,W,S,R,k,close,select⟩ := chosen
  obtain ⟨F,R',data⟩ := select r (2^m) lo split rd half
  refine ⟨K,inst,U,W,S,R,R',F,k,data,?_⟩
  have two : 2 ≤ η * d := (div_le_iff₀' et).mp (big.le.trans (Nat.cast_le.mpr c))
  have small : 9 * (4 * η * d / ε) + allowance d ≤ d := by
    obtain ⟨_,_,_,_,limit,_⟩ := large d b
    have mass : 4 * η * d / ε ≤ (d:ℝ) / 18 := by
      rw [div_le_iff₀ ep]
      linarith only [mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (α := ℝ) d)]
    change 9 * _ + (d:ℝ)^((4:ℝ)/5) ≤ _
    linarith only [limit, mass]
  exact data.routes half two ep small lp hp size (loss k close)

end
end MultiTotal.Stage
