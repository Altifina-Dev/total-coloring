import MultiStep.Pair
import MultiStep.Loss

/-! The reserve matrix on the active host. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {D : V → ℝ} {A B : I → Finset V} {S : Finset V}
    {d N γ η u t l : ℝ}

structure ReserveData (G : Graph V E) (R : Finset E) (D : V → ℝ)
    (A B : I → Finset V) (S : Finset V) (d N γ η u t l : ℝ) : Prop where
  scale : BoundaryScale d N γ η u
  tp : 0 < t
  tl : t ≤ 1
  ll : 1 ≤ l
  room : (N + 2) * t * γ ≤ l
  zones : Zones A B S
  pairs : ∀ i, PairData G R D (A i) (B i) d N γ η
  mult : ∀ x y, (R ∩ G.bundle x y).card ≤ 2
  live : ∀ x ∈ S, u - (1 + 64 * l / (t * γ)) ≤ (G.star R x).card ∧
    ((G.star R x).card : ℝ) ≤ u

namespace ReserveData

variable (p : ReserveData G R D A B S d N γ η u t l)

local notation "T" => actual G R u
local notation "K" => short A B (remain (T))
local notation "Q" => step A B (T)
local notation "δ" => 400 * l / (t * γ^2 * d)

include p

omit [Fintype I] in
theorem kbase : Kernel (T) := by
  apply actual_kernel G R p.scale.up
  intro x
  by_cases hx : x ∈ S
  · exact (p.live x hx).2
  obtain ⟨i, hi⟩ := p.zones.cover x hx
  have sm : 1 - 0.0002 ≤ remain (T) x := by
    rcases mem_union.mp hi with a | b
    · exact (remain_point p.scale (p.pairs i).left a).1
    · exact (remain_point p.scale (p.pairs i).right b).1
  rw [remain, actual_row] at sm
  apply (div_le_one p.scale.up).mp
  linarith

theorem loss : Kernel (Q) ∧ ∀ x, 1 - (δ) ≤ ∑ y, (Q) x y := by
  have lower (i : I) := (div_le_div_of_nonneg_right (p.pairs i).size
    (by norm_num : (0 : ℝ) ≤ 3)).trans (remain_width p.scale (p.pairs i)).1
  apply completion A B S (T) p.zones p.kbase
  · intro x hx
    rw [actual_row]
    exact p.scale.live_lower p.tp p.tl p.ll (p.live x hx).1
  · intro i
    have := p.scale.dp
    exact lt_of_lt_of_le (by positivity) (lower i)
  · intro i
    exact (remain_gap p.scale (p.pairs i)).trans (p.scale.reserve_loss p.tp p.room (lower i))

theorem cross {i : I} {x y : V} (hx : x ∈ A i) (hy : y ∈ B i) :
    0.99 ≤ width (A i) (B i) * (K) x y ∧
    (K) x y ≤ 3 / width (A i) (B i) := by
  have a := remain_point p.scale (p.pairs i).left hx
  have b := remain_point p.scale (p.pairs i).right hy
  have w := remain_width p.scale (p.pairs i)
  have := p.scale.dp
  rw [short_cross A B _ p.zones.dis hx hy]
  exact cross_weight a.1 a.2 b.1 b.2 (lt_of_lt_of_le (by positivity) (p.pairs i).size) w.1 w.2

theorem lower (i : I) (x : V) (hx : x ∈ A i) (y : V) (hy : y ∈ B i) :
    0.99 ≤ width (A i) (B i) * (Q) x y := by
  have w := (p.pairs i).size
  have dp := p.scale.dp
  exact (p.cross hx hy).1.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (p.kbase.nn x y)) (by linarith))

theorem cap (x y : V) : (Q) x y ≤ 100 / (γ * d) := by
  have h : (T) x y ≤ 2 / u := by
    simpa only [Nat.cast_ofNat] using actual_cap_of G R p.scale.up.le p.mult x y
  rw [step, Matrix.add_apply]
  by_cases e : (K) x y = 0
  · rw [e, add_zero]
    have dp := p.scale.dp
    exact h.trans ((le_add_of_nonneg_right (by positivity : 0 ≤ 3/d)).trans
      (p.scale.step_cap (by linarith)))
  obtain ⟨i,hi⟩ := short_support A B _ e
  apply le_trans _ (p.scale.step_cap (p.pairs i).size)
  apply add_le_add h
  rcases hi with h' | h'
  · exact (p.cross h'.1 h'.2).2
  · have eq := congrArg (fun M : Matrix V V ℝ => M y x) (short_sym A B (remain (T)))
    change (K) x y = (K) y x at eq
    rw [eq]
    exact (p.cross h'.2 h'.1).2

end ReserveData
end
end MultiTotal.Walk
