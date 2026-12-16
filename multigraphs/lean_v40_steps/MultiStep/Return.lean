import MultiStep.Exceptional
import MultiWalk.PaperCut
import MultiWalk.Spread

/-! The assignment before an exchange and the return test after it. -/

namespace MultiTotal.Walk.ReserveData

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R H Z K : Finset E}
    {D : V → ℝ} {A B : I → Finset V} {S O : Finset V}
    {d : ℕ} {N γ η u t l ε n k β α w a b t₀ L : ℝ}
    (p : ReserveData G R D A B S d N γ η u t l)

local notation "Q" => step A B (actual G R u)

include p

theorem returns (small : 1000 * η ≤ 1) {m : V → I → ℝ}
    (same : ∀ x ∈ S, ∀ i, m x i = coreMass G R A B u x i)
    (cutData : CutData G H Z K R S O (fun i => A i ∪ B i) (Q) d n k β α u w a b)
    (tiny : 2.5 * β ≤ 0.9 * n) (lp : 0 < L) (tp : 0 < t₀) (en : 0 ≤ ε)
    (enough : 4 / t₀ ≤ n)
    (budget : t₀ + 2 * (100 / γ) ^ 2 * k + 600 * n * ε / γ ≤ 1 / L) :
    Stage.Returns S (Q) (assign S m ε) (duration γ ((t₀ * β)^2 / (16 * n))) d L := by
  have large (i : I) : 0.49 * (d : ℝ) ≤ ((A i ∪ B i).card : ℝ) :=
    (p.pairs i).size.trans (max_le
      (Nat.cast_le.mpr (card_le_card subset_union_left))
      (Nat.cast_le.mpr (card_le_card subset_union_right)))
  have size (i : I) : 0.99 * width (A i) (B i) ≤ min ((A i).card : ℝ) (B i).card := by
    have h := mul_le_mul_of_nonneg_right small p.scale.dp.le
    have w := (p.pairs i).size
    have s := sides_large (p.pairs i)
    apply le_min <;> linarith only [s.1, s.2, w, h, p.scale.dp]
  have no (i : I) : Disjoint (A i ∪ B i) S :=
    disjoint_left.mpr fun x hx hs => p.zones.out x hs i hx
  intro x hx ex
  exact return_of_cut_data p.loss.1 A B p.zones.ab p.zones.dis size p.lower cutData
    (fun y => or_iff_not_imp_left.mpr (p.zones.cover y)) no tiny large p.scale.gp
    lp tp en enough budget p.cap x (p.ordinary same hx ex)

end
end MultiTotal.Walk.ReserveData
