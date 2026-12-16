import MultiMoving.Table
import MultiTransfer.DirectLoad
import MultiTransfer.Loads
import MultiShortcut.SystemData
import TotalColoring.FlowLoadsTable

/-! Loads are charged per unordered pair, including all
parallel copies. This permits testing the stronger
conflict of reusing even the same pair across different colors. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.StoppedWalk TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V} {e : V → Option I}
    {d h n : ℕ} {u γ L g ε ρ : ℝ}

variable {μ : ℕ} {T : Table (misses G U S) n} {D : V → ℝ} {N η t l b a : ℝ}
    (law : Shortcut.Mixed G R U S A B e u ρ T)
    (p : Data G R A B S d γ u L μ)
    (inputs : Shortcut.PathInputs G U R A B S u η d b)
    (laws : ∀ c, MatchingLaw G (U c) A B S (Shortcut.error d γ L μ))
    (one : ∀ c, SingleLaw G R ∅ (U c) A B e ε u)
    (ep : 0 < ε) (bn : 0 ≤ b)

include law p inputs laws one ep bn

theorem Mixed.visits (gn : 0 ≤ g)
    (ex : ∀ c i, ((exceptional G U S e c i).card : ℝ) ≤ 2*g)
    (c : C) (v : V) : T.visitLoad c v ≤ visitCost n g ε u b (100*μ/(γ*d)) := by
  have data := p.jump_from_law (laws c) zero_lt_one le_rfl
    (le_refl 0) zero_le_one bn (inputs.few c)
  apply T.visit_le c v data (miss_bad c) (law.longRow c).bound
  rw [law.shortRow]
  exact (one c).column p.zones ep p.up (by positivity) (ex c) v

variable [Fintype C]

theorem Mixed.inserts (few : ∀ v, (startCount (misses G U S) v : ℝ) ≤ a)
    (x y : V) :
    T.insertLoad x y ≤ insertionCost n (Fintype.card C) a ε u b (100*μ/(γ*d)) := by
  have data (c) := p.jump_from_law (laws c) zero_lt_one le_rfl
    (le_refl 0) zero_le_one bn (inputs.few c)
  have pn : 0 ≤ 100*μ / (γ * d) :=
    div_nonneg (by positivity) (mul_pos p.gp p.dp).le
  have few' (v : V) : ((univ.filter fun c =>
      v ∈ S ∧ ¬(G.star (U c) v).Nonempty).card : ℝ) ≤ a := by
    simpa only [startCount, misses, mem_filter] using few v
  refine T.insert_le (F := fun c => matching G (U c) A B)
    (ok := fun c => matchGood G (U c) S) x y data p.cap pn miss_bad
      (fun c => (law.longRow c).bound) few ?_
  simp_rw [law.shortRow]
  exact SingleLaw.insert one ep p.up few' x y

end
end MultiTotal.Shortcut
