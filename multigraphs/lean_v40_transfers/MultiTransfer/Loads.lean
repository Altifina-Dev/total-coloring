import MultiTransfer.Table
import MultiTransfer.DirectLoad
import MultiPath.System
import TotalColoring.FlowLoadsTable

/-! Loads are charged per unordered pair, including both copies
when it has two reserve names. This permits testing the stronger
conflict of reusing even the same pair across different colors. -/

namespace MultiTotal.Walk

open Finset TotalColoring.StoppedWalk TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R F : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V} {e : V → Option I}
    {d h n : ℕ} {u γ L g ε ρ : ℝ}

variable {T : Table (misses G U S) n} {D : V → ℝ} {N η t l b a : ℝ}
    (law : Mixed G R F U S A B e u ρ T)
    (p : ReserveData G R D A B S d N γ η u t l)
    (inputs : PathInputs G U R A B S u η d b)
    (one : ∀ c, SingleLaw G R F (U c) A B e ε u)
    (ep : 0 < ε) (bn : 0 ≤ b)

def visitCost (n : ℕ) (g ε u b p : ℝ) :=
  2 * g * (4/(ε*u)) + 4*(n:ℝ)*(b*p)

def insertionCost (n r : ℕ) (a ε u b p : ℝ) :=
  2*a*(4/(ε*u)) + (4*p*a + (r:ℝ)*(4*n*(b*p)*p))

omit [Fintype I] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem miss_bad (c : C) (x : V) (hx : x ∈ misses G U S c) :
    ¬ matchGood G (U c) S x :=
  fun ok => (mem_filter.mp hx).2 (ok (mem_filter.mp hx).1)

include law p inputs one ep bn

theorem Mixed.visits (gn : 0 ≤ g)
    (ex : ∀ c i, ((exceptional G U S e c i).card : ℝ) ≤ 2*g)
    (c : C) (v : V) : T.visitLoad c v ≤ visitCost n g ε u b (100/(γ*d)) := by
  have data := p.jump (inputs.matching c) (inputs.occupied c) zero_lt_one le_rfl
    (le_refl 0) zero_le_one bn (inputs.few c)
  apply T.visit_le c v data (miss_bad c) (law.longRow c).bound
  rw [law.shortRow]
  exact (one c).column p.zones ep p.scale.up (by positivity) (ex c) v

variable [Fintype C]

theorem Mixed.inserts (few : ∀ v, (startCount (misses G U S) v : ℝ) ≤ a)
    (x y : V) :
    T.insertLoad x y ≤ insertionCost n (Fintype.card C) a ε u b (100/(γ*d)) := by
  have data (c) := p.jump (inputs.matching c) (inputs.occupied c) zero_lt_one le_rfl
    (le_refl 0) zero_le_one bn (inputs.few c)
  have pn : 0 ≤ 100 / (γ * d) :=
    div_nonneg (by norm_num) (mul_pos p.scale.gp p.scale.dp).le
  have few' (v : V) : ((univ.filter fun c =>
      v ∈ S ∧ ¬(G.star (U c) v).Nonempty).card : ℝ) ≤ a := by
    simpa only [startCount, misses, mem_filter] using few v
  refine T.insert_le (F := fun c => matchMatrix G (U c) A B)
    (ok := fun c => matchGood G (U c) S) x y data p.cap pn miss_bad
      (fun c => (law.longRow c).bound) few ?_
  simp_rw [law.shortRow]
  exact SingleLaw.insert one ep p.scale.up few' x y

end
end MultiTotal.Walk
