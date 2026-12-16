import MultiRows.Weights
import MultiRows.Limits
import MultiRows.Regular

/-! The row bounds and the total mass for the reserve chosen by
Proposition 14.3. Regularity of the original graph is used in
the signed estimate, including when both shores were compressed. -/

namespace MultiTotal.Rows

open Finset Graph TotalColoring.Host Physical Division Walk
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {μ d N p k j : ℕ} {θ z : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}
    {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [Fintype J] [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}

variable {ξ t η b L : ℝ}

local notation "G₀" => expanded C G Q
local notation "R₀" => reserved C G Q O
local notation "A₀" => A C G N d
local notation "B₀" => Physical.B C G N d
local notation "S₀" => live C G N d
local notation "wt" => Grouping.weight (P := P) G

set_option maxHeartbeats 3100000 in
theorem matrix (h : Entry.Reserved R.frame O k N j z)
    (g : Accounting.ReservedTotals B (C.support G Q reg) O k)
    (regularity : ∀ x, G.deg x = d)
    (hm : (G.padHost C.pads Q).mu ≤ μ)
    (labels : R.ExactLabels)
    (spec : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (shape : Shape C G μ N d η ξ)
    (cap : ∀ i ∉ C.K, ∀ x ∈ P.part i, ((G.star (G.keptEdges P) x).card:ℝ) ≤ 2*(θ*d))
    (s : Scale μ N d p θ z ξ η t b L) :
    Shortcut.Data (G₀) (R₀) (A₀) (B₀) (S₀) d (20*z) k L μ ∧
    (∀ i, ∑ y ∈ (A₀) i ∪ (B₀) i, (((G₀).star (R₀) y).card:ℝ) / k ≤ 4*b*d) := by
  obtain ⟨kp,base,gl,lc,mc,sc⟩ := s.bounds (k := k) h.near
  have nn : 0 ≤ a₁ p z + 5 := by
    have := s.zp
    unfold a₁ a₀
    positivity
  have D := shores R h g labels spec shape cap s.dp gl s.log nn s.product lc
  have Z := zones C G N d
  obtain ⟨size,ratio⟩ := geometry C G (N := N) s.small fun i hi =>
    ⟨(shape i hi).1,(shape i hi).2.2.2.1⟩
  constructor
  · have zp := s.zp
    refine data s.dp (by positivity) s.ztop s.mp s.large base (bundle C G Q hm O)
      ?_ Z size ratio ?_ ?_
    · intro x hx
      rcases Rows.regular R h spec x hx with eq | eq
      · rw [eq]
        exact ⟨sub_le_self _ (by norm_num),le_rfl⟩
      · have hk : 1 ≤ k := Nat.succ_le_of_lt (by exact_mod_cast kp)
        rw [eq,Nat.cast_sub hk,Nat.cast_one]
        exact ⟨le_rfl,sub_le_self _ (by norm_num)⟩
    · intro i x hx
      exact (mem_union.mp hx).elim ((D i).1.2 x) ((D i).2.2 x)
    · intro i hr
      exact (D i).1.1.gap (D i).2.1 s.dp kp (signed C G regularity i hr) sc
  · intro i
    obtain ⟨a,c⟩ := shape.weights (s.en.trans s.eb) s.eb i
    exact (D i).1.1.total (D i).2.1 s.dp kp a c mc (Z.ab i)

end
end MultiTotal.Rows
