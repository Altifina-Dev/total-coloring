import MultiStep.Active

/-! Route every ordinary miss using the energy test from the padded
host. The matching stays inside the active set. The reserve and the
protected edges may have other names which drop out on restriction. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    [Fintype E] [DecidableEq E] (G : Graph V E) (L : Finset V)
    {R F U : Finset E} {W : Finset V} {S : Finset (↥L)}
    {A B : I → Finset (↥L)} {D : (↥L) → ℝ} {e : (↥L) → Option I}
    {d h : ℕ} {N γ η u t l b f q g : ℝ}

def starts (G : Graph V E) (U : Finset E) (S : Finset V) (e : V → Option I) :=
  S.filter fun x => ¬ (G.star U x).Nonempty ∧ e x = none

local notation "H" => induced G L
local notation "Q" => step A B (actual (H) (narrow G L R) u)

omit [Fintype V] [DecidableEq V] [Fintype I] in
theorem start_map (sub : U ⊆ G.inside L) (live : S.map (put L) = W)
    (hit : V → Prop) (agree : ∀ x, (G.star U x).Nonempty ↔ hit x) (c : Option I) :
    (S.filter fun x => ¬ ((H).star (narrow G L U) x).Nonempty ∧ e x = c).map (put L) =
      W.filter fun x => ¬ hit x ∧ liftClass (put L) e x = c := by
  rw [← live, ← missed_map (put L) e S hit c]
  apply congrArg (fun Z => Finset.map (put L) Z)
  apply filter_congr
  intro x _
  rw [narrow_some G L sub, agree, put_apply]

theorem narrow_route (p : ReserveData (H) (narrow G L R) D A B S d N γ η u t l)
    (sub : U ⊆ G.inside L) (live : S.map (put L) = W)
    (hm : G.Matching U) (o : ∀ i, Occupied G U ((A i).map (put L)) ((B i).map (put L)) η d)
    (bn : 0 ≤ b) (few : ∀ x, ∃ Z : Finset V, (Z.card : ℝ) ≤ b ∧
      ∀ y, ¬ matchGood G U W y → y ∉ Z → actual G R u x y = 0)
    (fn : 0 ≤ f) (fee : ∀ x, ((G.star F x).card : ℝ) ≤ f)
    (lp : 0 < q) (gn : 0 ≤ g) (hp : 0 < h) (loss : SmallLoss d h γ q t l b f u)
    (hit : V → Prop) (agree : ∀ x, (G.star U x).Nonempty ↔ hit x)
    (energy : Energy (liftKernel (put L) (Q))
      (W.filter fun x => ¬ hit x ∧ liftClass (put L) e x = none) h d g γ q) :
    Routed (H) (narrow G L R) (narrow G L F) (narrow G L U) S A B u
      (starts (H) (narrow G L U) S e) γ q g h d := by
  rw [← start_map G L sub live hit agree none] at energy
  exact p.route (narrow_matching G L hm) (fun i => narrow_occupied G L sub (o i)) bn
    (narrow_few G L sub live few) _ fn
    (fun x => (Nat.cast_le.mpr (narrow_star_le G L F x)).trans (fee x.val))
    _ lp gn hp loss (liftKernel_energy (put L) energy)

end
end MultiTotal.Walk
