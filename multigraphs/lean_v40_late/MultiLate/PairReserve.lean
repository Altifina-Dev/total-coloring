import MultiLate.PairDegree
import MultiReserve.Common

/-! The split test on the real names is sufficient here. Subtract
those names from the total reserve, allowing an error of six for
the split and four for the reserve degree and its rounding. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    {G : Graph V E} {P : Parts I V} {d N r h j k m : ℕ} {Q : G.PadGraphs P N d}
    {γ η u t L θ ε : ℝ} {F : Finset E} {R R' F₀ : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {e : ↥(active G P N d) → Option K} {T : Fin r → Finset (G.padHost P Q).EdgeType}
    {Y : Fin r → Finset (↥((G.padHost P Q).inside (active G P N d)))}

theorem Common.virtual_reserve (c : Common G P Q A B S R R' F θ η γ t ε j k r)
    (sp : SplitAtPairs G P Q R' γ) (eq : γ = 4*share j)
    {i : I} (hi : P.opposite i ≠ i) {x : V} (hx : x ∈ P.part i) :
    γ / 4 * (0.9999*d) - 10 ≤ virtualCount G P Q R' x := by
  have hit : Sum.inl x ∈ padSet (G.padEmbed P N d) i :=
    (block_pad G P _ _).mpr (block_original G P N d hx)
  have size : γ / 4 * d - 4 ≤ (((H).star R' (.inl x)).card : ℝ) := by
    rw [c.first.paired i hi _ hit, eq]
    rcases c.first.initial (.inl x) with a | a
    · rw [a]
      linarith only [c.first.low]
    · have h := congrArg (Nat.cast : ℕ → ℝ) a
      rw [Nat.cast_add,Nat.cast_one] at h
      linarith only [h,c.first.low]
  have bd := mul_le_mul_of_nonneg_left (G.kept_cap P c.setting.reg c.setting.bounds hx)
    (show 0 ≤ γ / 4 by have := c.setting.scale.gp; positivity)
  linarith only [size,bd,(abs_le.mp (sp i hi x hx)).2,real_virtual_card G P Q R' x]

private theorem pair_room {p : ℕ} {used dr : ℝ}
    (raw : used ≤ (d:ℝ) - r - dr + 2*allowance d + (d:ℝ)^((7:ℝ)/8) + (Real.log d)^2)
    (low : γ / 4 * (0.9999*d) - 10 ≤ dr)
    (small : 2*allowance d + (d:ℝ)^((7:ℝ)/8) + (Real.log d)^2 + 10 ≤ γ*d/25)
    (psum : p+r = d+2) (cap : (p:ℝ) ≤ 2*γ*d) : used ≤ (p:ℝ) - p/10 := by
  have sum : (p:ℝ) + r = (d:ℝ)+2 := by exact_mod_cast psum
  linarith only [raw,low,small,sum,cap,Nat.cast_nonneg (α := ℝ) p]

set_option Elab.async false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem Joint.pair_degree (data : Joint G P Q (X) A B S e F₀ R' r h u γ η L T)
    (c : Common G P Q A B S R R' F θ η γ t ε j k r)
    (sp : SplitAtPairs G P Q R' γ) (host : ∀ v, (H).deg v = d) (eq : γ = 4*share j)
    (changes : SiteCounts (H₀) (fun a => narrow (H) (X) (T a)) Y (testPart G P N d) m d)
    (thin : ∀ a, (H₀).Matching (Y a)) (sep : Pairwise fun a b => Disjoint (Y a) (Y b))
    (small : 2*allowance d + (d:ℝ)^((7:ℝ)/8) + (Real.log d)^2 + 10 ≤ γ*d/25)
    {p : ℕ} (psum : p+r = d+2) (cap : (p:ℝ) ≤ 2*γ*d)
    {i : I} (hi : P.opposite i ≠ i) {x : V} (hx : x ∈ P.part i) :
    (((H₀).star (uncolored Y) (original G P N d x)).card : ℝ) ≤ (p:ℝ) - p/10 :=
  pair_room (data.pair_degree_raw c.setting.pads host changes thin sep hi hx)
    (c.virtual_reserve sp eq hi hx) small psum cap

end
end MultiTotal.Stage
