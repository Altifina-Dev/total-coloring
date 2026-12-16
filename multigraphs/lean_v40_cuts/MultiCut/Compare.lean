import MultiCut.Origin
import MultiCut.Count
import MultiCut.PadThin
import MultiCut.Point
import MultiCut.Scale

/-! The discrepancy of the reduced reserve compared with all names
surviving the restriction to active vertices. -/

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

open TotalColoring.Split

def countError (d : ℕ) (t γ : ℝ) : ℝ :=
  23 * err d + 64 * ((Real.log d)^2 / (t*γ))

def degreeError (d : ℕ) (t γ : ℝ) : ℝ :=
  6 + 64 * ((Real.log d)^2 / (t*γ))

def ErrorBound (d j : ℕ) (t γ n β : ℝ) : Prop :=
  (2 * countError d t γ + degreeError d t γ) * (1.9 * n * d) ≤ share j * β * d^2

omit [Fintype K] in
theorem active_star (U : Finset (H₀).EdgeType) (x : ↥(X)) :
    ((J).star (fromActive G P Q U) x).card = ((H₀).star U x).card := by
  unfold fromActive ambient
  rw [star_overlay_left, card_map]

omit [Fintype K] in
theorem virtual_sub : (Z) ⊆ (H') := by
  intro e he
  obtain ⟨a,_,rfl⟩ := mem_map.mp he
  exact mem_map.mpr ⟨a,mem_univ _,rfl⟩

theorem short_test {n : ℝ} (hd : 1.9 * n ≤ N)
    {m d : ℕ} (h : (m:ℝ) ≤ 1.9 * n * d) : m ≤ N * d := by
  have b := h.trans (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg d))
  exact_mod_cast b

variable {G P Q} (c : Common G P Q A B S R R' F θ η γ t ε j k r)
include c

theorem Common.compare (T : Finset (↥(X))) (sm : T.card ≤ N*d) :
    |count (H₀) (R₁) T - share j * count (H₀) univ T| ≤ countError d t γ * T.card :=
  narrow_close (H) (X) T (first_count c.first ((H).inside (X)) (T.map (put (X)))
    (by rwa [card_map]) (inside_active (H) (X) T))

end
end MultiTotal.Stage
