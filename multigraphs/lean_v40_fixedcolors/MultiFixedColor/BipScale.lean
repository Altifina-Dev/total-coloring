import MultiFixedColor.BipPrice
import MultiFixedColor.ShortSide
import MultiType.PairUnused

/-! Scale the integer parameters in the greedy and Hall estimates.
Products such as the degree bound are preserved exactly. -/

namespace MultiTotal.FixedColor.Bip

open Finset Typed
open scoped Classical

variable {V E C : Type} [Fintype C] [DecidableEq C] {G : Graph V E} {R : Finset E}
    {N d k : ℕ} {a q b ρ t : ℝ} {S : Finset V} {bad : V → Finset C}

theorem input [DecidableRel G.underlying.Adj] {P : (G.spanning R).Painting C}
    {X : C → ℕ} {Q D : ℕ} {α : ℝ} (side : FixedColor.Side P S bad N d a q t)
    (inside : ∀ x ∈ S, ((S.filter (G.underlying.Adj x)).card:ℝ) ≤ a*d)
    (avoid : ∀ c ∈ FixedColor.trouble S bad d (t/4), X c = 0)
    (room : (k:ℝ) + ((∑ c, X c : ℕ):ℝ) + 0.75*t*d ≤ S.card)
    (degree : (cap N:ℝ)*a ≤ t/100) (large : 100 ≤ t*d) (card : S.card ≤ Q)
    (lo : 25*t*d ≤ (D:ℝ)) (hi : (D:ℝ) < 25*t*d + 1) (scale : α*D = a*d) :
    PairInput G.underlying bad S X D k (cap N) Q α := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [mul_assoc,scale,← mul_assoc]
    exact side.row x hx
  · intro x hx
    rw [scale]
    exact inside x hx
  · intro c hc
    exact (FixedColor.rare (fun h => hc.ne' (avoid c h))).trans (by linarith only [lo])
  · rw [scale]
    linarith only [room,large,hi,
      mul_le_mul_of_nonneg_right degree (Nat.cast_nonneg (α := ℝ) d)]
  · have one : 1 ≤ (D:ℝ) := by linarith only [large,lo]
    exact (Nat.cast_le.mpr card).trans ((le_add_of_nonneg_right (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) one))

variable {A B : Finset V} {F H : Finset C} {X Y W u v : C → ℕ} {f : V → C}

set_option maxHeartbeats 1300000 in
theorem apply_unused [Nonempty C] (P : (G.spanning R).Painting C)
    (sc : Small N a q b ρ) (sz : Size N d b ρ)
    (sel : Designation (P.offset A B ((A.card:ℤ)-B.card)) F H A.card B.card (cap N) X Y k)
    (point : ∀ c, (P.offset A B ((A.card:ℤ)-B.card) c).natAbs ≤ cap N)
    (labels : PairLabels G.underlying bad A B X Y k N f W u v)
    (apart : Disjoint A B) (free : ∀ x ∈ A ∪ B, ¬P.hit (f x) x)
    (degree : ∀ x ∈ A ∪ B, ((G.star R x).card:ℝ) ≤ a*d)
    (covA : ∀ c, (P.coverage A c:ℝ) ≤ q*d) (covB : ∀ c, (P.coverage B c:ℝ) ≤ q*d)
    (fitA : (k:ℝ) + ((∑ c, X c : ℕ):ℝ) + 0.75*t*d ≤ A.card)
    (fitB : (k:ℝ) + ((∑ c, Y c : ℕ):ℝ) + 0.75*t*d ≤ B.card)
    (large : 100 ≤ t*d) (fee : q ≤ t/10) (tail : limit N b ≤ t*d/10) :
    ∃ w : V → C, (∀ x ∈ A ∪ B, ¬P.hit (w x) x ∧ f x ≠ w x) ∧
      (∀ c, (A.filter fun x => c ∈ Slots.palette P f w x).card =
        (B.filter fun x => c ∈ Slots.palette P f w x).card) ∧
      ∀ S ∈ ({A,B} : Finset (Finset V)), ∀ c,
        ((P.coverage S c + (S.filter fun x => f x = c).card +
          (S.filter fun x => w x = c).card : ℕ):ℝ) ≤ q*d + limit N b := by
  let D := ⌈4*t*d⌉₊
  have lo : 4*t*d ≤ (D:ℝ) := Nat.le_ceil _
  have hi : (D:ℝ) < 4*t*d+1 := Nat.ceil_lt_add_one (by linarith only [large])
  have pos : 0 < (D:ℝ) := by linarith only [lo,large]
  have α : a*d/(D:ℝ)*D = a*d := div_mul_cancel₀ _ pos.ne'
  have η : q*d/(D:ℝ)*D = q*d := div_mul_cancel₀ _ pos.ne'
  obtain ⟨w,ok,same,count⟩ := Typed.pair_unused G P A B sel point labels apart free
    (d := D) (α := a*d/(D:ℝ)) (η := q*d/(D:ℝ))
    (by rw [α]; exact degree) (by rw [η]; exact covA) (by rw [η]; exact covB)
    (by linarith only [fitA,hi,large]) (by linarith only [fitB,hi,large])
    (by rw [η,α]; linarith only [unused sc sz fee tail,lo])
  refine ⟨w,ok,same,fun S hS c => (count S hS c).trans ?_⟩
  rw [η]
  linarith only [(enough N b sz.bp sz.bs).2.2]

end MultiTotal.FixedColor.Bip
