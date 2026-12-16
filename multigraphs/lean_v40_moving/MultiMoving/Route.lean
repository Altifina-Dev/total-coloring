import MultiShortcut.Jump
import MultiShortcut.Return
import MultiTransfer.Table

/-! Proposition 14.7, Step 5. The ordinary starts use the same
reserve on both kinds of cores. The flow first distinguishes the
parallel reserve names. Summing over these choices preserves the
two marginals and leaves every positive route with a valid labeling. -/

namespace MultiTotal.Shortcut

open Finset Walk TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R U : Finset E}
    {A B : I → Finset V} {S T : Finset V}
    {d h μ : ℕ} {u γ L L₀ g b : ℝ}

def Routed (G : Graph V E) (R U : Finset E) (S : Finset V)
    (A B : I → Finset V) (u : ℝ) (T : Finset V) (γ L g : ℝ) (h d : ℕ) : Prop :=
  let M := matching G U A B
  let K := extra A B (remain (actual G R u))
  ∃ t, TotalColoring.Flow.Allocated T
    (fun x y (z : NamedRoute V E (Walk.flowLength γ L h)) =>
      namedWeight G R u M K x y z.1 z.2)
    t (2048*g/(L*d)) ∧
    ∀ x y z, 0 < t x y z →
      Valid T (matchGood G U S) (reserve A B (actual G R u)) M x y z.1 ∧
      ∀ i, match z.2 i with
      | none => 0 < K (endpoints x z.1 i).1 (endpoints x z.1 i).2
      | some e => e ∈ R ∧ e ∉ (∅ : Finset E) ∧
          e ∈ G.bundle (endpoints x z.1 i).1 (endpoints x z.1 i).2

def SmallLoss (d h : ℕ) (γ L L₀ b : ℝ) (μ : ℕ) : Prop :=
  let p := 100*(μ:ℝ)/(γ*d)
  let n := Walk.flowLength (γ/μ) L h
  (n:ℝ) * (2 * error d γ L₀ μ + b*p + 4*p*n) ≤ 1/4

local notation "Q" => reserve A B (actual G R u)
local notation "M" => matching G U A B
local notation "K" => extra A B (remain (actual G R u))

theorem Data.route (p : Data G R A B S d γ u L₀ μ)
    (law : MatchingLaw G U A B S (error d γ L₀ μ))
    (bn : 0 ≤ b) (few : ∀ x, ∃ Z : Finset V, (Z.card:ℝ) ≤ b ∧
      ∀ y, ¬ matchGood G U S y → y ∉ Z → actual G R u x y = 0)
    (T : Finset V) (lp : 0 < L) (gn : 0 ≤ g) (hp : 0 < h)
    (loss : SmallLoss d h γ L L₀ b μ)
    (energy : Energy (Q) T h d g (γ/μ) L) :
    Routed G R U S A B u T (γ/μ) L g h d := by
  have data := p.jump_from_law law zero_lt_one le_rfl (le_refl 0) zero_le_one bn few
  have fee (x : V) : ((G.star ∅ x).card:ℝ) ≤ 0 := by simp [Graph.star]
  have ok := named_flow G R ∅ p.up data (le_refl 0) fee T (Nat.cast_pos.mp p.dp)
    (div_pos p.gp (Nat.cast_pos.mpr p.mp)) lp gn hp p.cap law.diag law.zero
    (by simpa only [SmallLoss,zero_div,add_zero] using loss) energy
  rw [sdiff_empty] at ok
  exact ok

theorem Routed.project (p : Routed G R U S A B u T γ L g h d) :
    ∃ w, TotalColoring.Flow.Allocated T
      (pairWeight (Q) (M) (Walk.flowLength γ L h)) w (2048*g/(L*d)) ∧
      ∀ x y r, 0 < w x y r →
        Valid T (matchGood G U S) (Q) (M) x y r ∧ Liftable G R ∅ (K) x r := by
  obtain ⟨t,alloc,valid⟩ := p
  obtain ⟨w,ok,_,support⟩ := project_alloc (L := Labels E) alloc
    (namedWeight_sum G R u (M) (K))
  refine ⟨w,ok,?_⟩
  intro x y r pos
  obtain ⟨lab,hit⟩ := support x y r pos
  obtain ⟨path,names⟩ := valid x y ⟨r,lab⟩ hit
  exact ⟨path,lab,names⟩

end
end MultiTotal.Shortcut
