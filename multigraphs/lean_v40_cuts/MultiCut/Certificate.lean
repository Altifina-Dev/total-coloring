import MultiCut.Compare
import MultiCut.Source
import MultiReserve.CutRoutes

/-! The restored graph test for the actual reserve. All comparisons
are made using the original names or their specified images. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {ε : ℝ}

local notation "R₀" => narrow (H) (X) R
local notation "R₁" => narrow (H) (X) R'
local notation "M₀" => coreMass (H₀) (R₀) A B (k:ℝ)
local notation "Q₁" => Walk.step A B (actual (H₀) (R₁) (k:ℝ))
local notation "E₀" => assign S (M₀) ε

local notation "ι" => original G P N d
local notation "O" => ordinaryZone G P N d
local notation "J" => ambient G P Q
local notation "H'" => fromActive G P Q univ
local notation "K'" => restoredNames G P Q
local notation "W" => fromActive G P Q (R₁)
local notation "Z" => fromActive G P Q (virtualNames G P Q)

variable {G P Q} (c : Common G P Q A B S R R' F θ η γ t ε j k r)
include c

set_option maxHeartbeats 2400000 in
theorem Common.certificate {n q α : ℝ} (qp : 0 < q) (ap : 0 < α) (al : α ≤ 1/2)
    (host : ∀ x, (H).deg x = d) (eq : γ = 4 * share j)
    (hd : OriginalDensity G P d N q α) (size : 1.9 * n ≤ N)
    (bound : ErrorBound d j t γ n (q*α/100)) :
    CutData (E := (↥((H).inside (X))) ⊕ E)
      (J) (H') (Z) (K') (W) S (O) (fun i => A i ∪ B i) (Q₁)
      d n q (q*α/100) α k (share j) (countError d t γ) (degreeError d t γ) := by
  have p := c.final
  unfold Prepared at p
  have sc := c.setting.scale
  refine ⟨sc.dp,by positivity,ap,by unfold share; positivity,
    lt_of_lt_of_le (by have := sc.gp; have := sc.dp; positivity) sc.lower,
    by ring,?_,cut_error_nonneg c.setting.tp sc.gp d,c.first.high,bound,
    p.overlay_step (originalGraph G P N d),?_,?_,?_,virtual_sub G P Q,?_,?_,
    ordinary_away G P c.setting.sides,?_,c.setting.restored_reg,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left al qp.le,qp]
  · intro x
    rw [active_star, active_star]
    exact c.point host eq x
  · intro T sm
    unfold fromActive ambient
    rw [count_overlay_left, count_overlay_left]
    exact c.compare T (short_test size sm)
  · intro x _
    rw [active_star]
    exact (narrow_degree (H) (X) x).trans_eq (host _)
  · intro x hx
    rw [active_star]
    exact padding G P Q c.setting.pads x hx
  · intro T sm
    unfold fromActive ambient
    rw [count_overlay_left]
    exact padding_thin G P Q c.setting.pads T (short_test size sm)
  · intro e he
    exact c.setting.restored e (mem_sdiff.mp he).1 (mem_sdiff.mp he).2
  · intro U away sm
    exact c.setting.test hd U away (short_test size sm)

end
end MultiTotal.Stage
