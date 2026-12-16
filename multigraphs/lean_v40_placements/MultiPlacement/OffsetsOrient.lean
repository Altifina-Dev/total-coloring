import MultiPhysical.Layout
import MultiEarly.Estimates

/-! Each mixed core records its two shores in one order. Reversal
negates every discrepancy, preserving the absolute bounds and
the status of the core as grouped or ungrouped. -/

namespace MultiTotal.Placement

open Finset Graph TotalColoring.Host Physical Walk
open scoped Classical
noncomputable section

variable {V I J : Type} {P : Parts I V} {d r : ℕ} {m b g κ δ : ℝ}

structure OffsetBounds (e : Fin r → ℝ) (grouped : Bool) (d : ℕ) (m b g κ δ : ℝ) : Prop where
  total : (∑ c, |e c|) ≤ Shortcut.coreBound grouped r m + (κ+4*δ)*m
  balance : |∑ c, e c| ≤ 5*b*d + (κ+4*δ)*m
  individual : ∀ c, |e c| ≤ (13+2*g)*⌈m/d⌉₊

theorem OffsetBounds.neg {e : Fin r → ℝ} {w : Bool} (h : OffsetBounds e w d m b g κ δ) :
    OffsetBounds (fun c => -e c) w d m b g κ δ := by
  constructor
  · simpa only [abs_neg] using h.total
  · simpa only [sum_neg_distrib,abs_neg] using h.balance
  · intro c
    simpa only [abs_neg] using h.individual c

variable (C : Grouping P J)

private theorem grouped_head (a : Core C) :
    Sum.isLeft a = decide ((mixed C).head a ∉ C.K) := by
  cases a with
  | inl j =>
    have off : (mixed C).head (.inl j) ∉ C.K := C.free j
    simp [off]
  | inr j =>
    have mem : (mixed C).head (.inr j) ∈ C.K := j.val.property
    simp [mem]

private theorem grouped_opp (i : I) :
    decide (P.opposite i ∉ C.K) = decide (i ∉ C.K) := by
  by_cases hi : i ∈ C.K
  · simp [hi,C.opp i hi]
  have no : P.opposite i ∉ C.K := fun h => hi (P.inv i ▸ C.opp _ h)
  simp [hi,no]

theorem orient_offsets {W F : Type} (G : Graph W F) (Y : Fin r → Finset F)
    (u : V ↪ W) (nonempty : ∀ i, (P.part i).Nonempty)
    (h : ∀ a : Core C, ((rhs C a).map u).Nonempty →
      OffsetBounds (fun c => discrepancy G (Y c) ((lhs C a).map u) ((rhs C a).map u))
        (Sum.isLeft a) d (width ((lhs C a).map u) ((rhs C a).map u)) b g κ δ)
    (i : I) (pair : P.opposite i ≠ i) :
    OffsetBounds (fun c => discrepancy G (Y c) ((P.part i).map u) ((P.part (P.opposite i)).map u))
      (decide (i ∉ C.K)) d (width (P.part i) (P.part (P.opposite i))) b g κ δ := by
  have step (a : Core C) (k : I) (eq : (mixed C).head a = k) (ne : P.opposite k ≠ k) :
      OffsetBounds (fun c => discrepancy G (Y c) ((P.part k).map u) ((P.part (P.opposite k)).map u))
        (decide (k ∉ C.K)) d (width (P.part k) (P.part (P.opposite k))) b g κ δ := by
    have data := h a
    rw [lhs_eq,rhs_eq,Grouping.L,Grouping.R,grouped_head,eq,ite_eq_right ne] at data
    simpa only [width,card_map] using data (nonempty _).map
  obtain ⟨a,ha⟩ := (mixed C).cover i (fun hi => pair (mem_filter.mp hi).2)
  rcases ha with ha | ha
  · exact step a i ha.symm pair
  have rev := step a (P.opposite i) (by rw [ha,P.inv]) (by rw [P.inv]; exact Ne.symm pair)
  rw [P.inv,grouped_opp,width,max_comm] at rev
  have eq : (fun c => discrepancy G (Y c) ((P.part i).map u) ((P.part (P.opposite i)).map u)) =
      fun c => -discrepancy G (Y c) ((P.part (P.opposite i)).map u) ((P.part i).map u) := by
    funext c
    unfold Walk.discrepancy
    ring
  rw [eq]
  exact rev.neg

end
end MultiTotal.Placement
