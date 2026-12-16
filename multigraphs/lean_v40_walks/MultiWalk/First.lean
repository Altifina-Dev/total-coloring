import MultiWalk.Keep
import MultiWalk.Transfer
import MultiMain.FirstProperty

/-! The retained actual reserve on one copy of the full padded host.
On a test set that spans only actual names, the initial discrepancy
and the pointwise deletion cost give a bound for the cut. -/

namespace MultiTotal.Walk

open Finset Graph Factor Protect TotalColoring.Host TotalColoring.Split TotalColoring.Reserve
open scoped Classical

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {d N j k : ℕ} {z : ℝ}
    {G : Graph V E} {P : Parts I V} {Q : G.PadGraphs P N d} {F : Finset E}
    {R R' : Finset (G.padHost P Q).EdgeType} (a : FirstProperty G P Q F R R' j k z)
    (H : Finset (G.padHost P Q).EdgeType)

include a

theorem first_count (T : Finset (G.PadVertex P N d)) (small : T.card ≤ N * d)
    (inside : (G.padHost P Q).inside T ⊆ H) :
    |count (G.padHost P Q) (R' ∩ H) T - share j * count (G.padHost P Q) H T| ≤
      (23 * err d + 64 * ((Real.log d) ^ 2 / z)) * T.card :=
  keep_count (G.padHost P Q) H R R' T a.sub a.cost inside (a.close T small)

theorem first_degree {c : ℝ}
    (initial : ∀ x, share j * ((G.padHost P Q).star H x).card ≤
      ((G.padHost P Q).star (R ∩ H) x).card + c) (x : G.PadVertex P N d) :
    share j * ((G.padHost P Q).star H x).card ≤
      ((G.padHost P Q).star (R' ∩ H) x).card + (c + 64 * ((Real.log d) ^ 2 / z)) :=
  keep_degree (G.padHost P Q) H R R' a.sub a.cost initial x

theorem first_transfer (T : Finset (G.PadVertex P N d)) (small : T.card ≤ N * d)
    (inside : (G.padHost P Q).inside T ⊆ H) {c : ℝ}
    (initial : ∀ x, share j * ((G.padHost P Q).star H x).card ≤
      ((G.padHost P Q).star (R ∩ H) x).card + c) :
    share j * ((H ∩ (G.padHost P Q).boundary T).card : ℝ) ≤
      (((R' ∩ H) ∩ (G.padHost P Q).boundary T).card : ℝ) +
        (2 * (23 * err d + 64 * ((Real.log d) ^ 2 / z)) +
          (c + 64 * ((Real.log d) ^ 2 / z))) * T.card :=
  transfer (G.padHost P Q) H (R' ∩ H) T (first_count a H T small inside)
    (fun x _ => first_degree a H initial x)

end MultiTotal.Walk
