import MultiPath.Support
import MultiPath.Protected
import MultiStep.Restore

/-! The occupied set is now allowed in the cut. In particular it
contains all possible matching partners of a live vertex. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R U F : Finset E}
    {D : V → ℝ} {A B : I → Finset V} {S O : Finset V}
    {d : ℕ} {N γ η u t l ε n q β α w a b t₀ L f σ z : ℝ}
    (p : ReserveData G R D A B S d N γ η u t l)

local notation "M" => matchMatrix G U A B
local notation "T" => actual G R u
local notation "K" => short A B (remain (T))
local notation "Q" => step A B (T)
local notation "Q'" => actual G (R \ F) u + (K)
local notation "δ" => 400 * l / (t * γ^2 * d)

variable {E' : Type} [Fintype E'] [DecidableEq E']
    {J : Graph V E'} {H Z Y W : Finset E'}

include p

theorem ReserveData.occupied_cut (hm : G.Matching U)
    (o : ∀ i, Occupied G U (A i) (B i) η d) (small : 1000 * η ≤ 1)
    (cd : CutData J H Z Y W S O (fun i => A i ∪ B i) (Q) d n q β α u w a b)
    (tiny : 2.5 * β ≤ 0.9 * n) (room : 40 * n * η < q / 4)
    (X : Finset V) (size : (X.card : ℝ) ≤ n * d)
    (many : q * d ≤ ((X ∩ matched G U).card : ℝ)) : β * d ≤ cut (Q) X := by
  have large (i : I) : 0.49 * (d : ℝ) ≤ ((A i ∪ B i).card : ℝ) :=
    (p.pairs i).size.trans (max_le
      (Nat.cast_le.mpr (card_le_card subset_union_left))
      (Nat.cast_le.mpr (card_le_card subset_union_right)))
  have sizePair (i : I) : 0.99 * width (A i) (B i) ≤ min ((A i).card : ℝ) (B i).card := by
    have slack := mul_le_mul_of_nonneg_right small p.scale.dp.le
    have low := (p.pairs i).size
    have sides := sides_large (p.pairs i)
    apply le_min <;> linarith only [sides.1, sides.2, low, slack, p.scale.dp]
  exact paper_cut p.loss.1 (matched G U) A B p.zones.ab p.zones.dis sizePair p.lower cd
    (fun y _ => or_iff_not_imp_left.mpr (p.zones.cover y)) p.scale.en tiny room large
    (p.support hm o).2 X size many

theorem ReserveData.expand (hm : G.Matching U)
    (o : ∀ i, Occupied G U (A i) (B i) η d) (small : 1000 * η ≤ 1)
    (cd : CutData J H Z Y W S O (fun i => A i ∪ B i) (Q) d n q β α u w a b)
    (tiny : 2.5 * β ≤ 0.9 * n) (room : 40 * n * η < q / 4)
    (fn : 0 ≤ f) (fee : ∀ x, ((G.star F x).card : ℝ) ≤ f)
    (cost : n * d * (f / u) ≤ β * d / 2)
    (tp : 0 < t₀) (np : 0 < n) (scale : 2 ≤ t₀ * (n * d))
    (lp : 0 < L) (ls : n * d * (4 * L) < (t₀ * (β * d / 2)) ^ 2) :
    Expansion S (matched G U) (M) (Q') (100 / (γ * d)) t₀ (n*d)
      (β*d/2) (q*d) L := by
  have qp : 0 < q := by linarith only [cd.tiny,cd.bp]
  refine ⟨tp,mul_pos np cd.dp,half_pos (mul_pos cd.bp cd.dp),
    (mul_pos qp cd.dp).le,scale,lp,ls,?_,(p.support hm o).1,?_⟩
  · intro x y
    exact (add_le_add (actual_mono G cd.up.le sdiff_subset x y) le_rfl).trans (p.cap x y)
  · intro X size many
    exact cut_delete G R F (K) cd.up.le fn fee cost X size
      (p.occupied_cut hm o small cd tiny room X size many)

end
end MultiTotal.Walk
