import MultiTransfer.Loads
import MultiPath.Class

/-! Count the starts of the transfer table on the active graph.
The returned matchings have both ends active. Each exceptional
start can therefore be counted at its original host vertex. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

private theorem start_count {V E : Type} [Fintype E] [DecidableEq E]
    {r : ℕ} (H : Graph V E) (X : Finset V) [DecidableEq (↥X)]
    (T : Fin r → Finset E) (S : Finset (↥X))
    (sub : ∀ j, T j ⊆ H.inside X) (v : X) (hv : v ∈ S) :
    TotalColoring.Flow.startCount (Walk.misses (induced H X) (fun j => narrow H X (T j)) S) v =
    Round.missed H T v.val := by
  unfold TotalColoring.Flow.startCount Round.missed
  apply congrArg Finset.card
  ext c
  simp only [Walk.misses, mem_filter, and_iff_right hv]
  rw [narrow_some H X (sub c) v, not_nonempty_iff_eq_empty]

private theorem class_count {V E K : Type} [DecidableEq V] {r : ℕ}
    (H : Graph V E) (T : Fin r → Finset E) (S : Finset V) (e : V → Option K) (i : K) :
    (∑ j, ((Walk.exceptional H T S e j i).card : ℝ)) =
    ∑ v ∈ S.filter (fun v => e v = some i),
      (TotalColoring.Flow.startCount (Walk.misses H T S) v : ℝ) := by
  have eq (j : Fin r) : Walk.exceptional H T S e j i =
      (S.filter (fun v => e v = some i)).filter (fun v => v ∈ Walk.misses H T S j) := by
    ext v
    simp only [Walk.exceptional, Walk.misses, mem_filter]
    tauto
  simp_rw [eq]
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  apply congrArg (Nat.cast : ℕ → ℝ)
  simp only [TotalColoring.Flow.startCount, card_filter]
  rw [sum_comm]

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {ε : ℝ}

local notation "R₀" => narrow (H) (X) R
local notation "M₀" => coreMass (H₀) (R₀) A B (k:ℝ)
local notation "E₀" => assign S (M₀) ε

variable {G P Q} (c : Common G P Q A B S R R' F θ η γ t ε j k r)
include c

theorem Common.start_totals {κ : ℝ} (ep : 0 < ε)
    (room : 9 * (4 * η * d / ε) + allowance d ≤ κ*d/10)
    {U : Fin r → Finset (H).EdgeType}
    (ok : Joint G P Q (X) A B S (E₀) (G.liftNames P Q F) R' r h k γ η L U) :
    (∀ v, (TotalColoring.Flow.startCount
      (Walk.misses (H₀) (fun j => narrow (H) (X) (U j)) S) v : ℝ) ≤ allowance d) ∧
    (∀ i, (∑ j, ((Walk.exceptional (H₀) (fun j => narrow (H) (X) (U j)) S (E₀) j i).card : ℝ))
      ≤ κ*d/10) := by
  have sub (j : Fin r) : U j ⊆ (H).inside (X) := by
    obtain ⟨C,J,dec,_,_,_,T,_,_,_,_,_,_,_,a,_,back,_⟩ := ok
    intro z hz
    obtain ⟨x,y⟩ := back.keep j z hz
    simp only [Graph.inside, mem_filter, mem_univ, true_and]
    exact ⟨(mem_active G P).mpr x, (mem_active G P).mpr y⟩
  constructor
  · intro v
    by_cases hv : v ∈ S
    · have h : v.val ∈ live G P N d := by
        rw [← c.setting.live_eq]
        exact mem_map.mpr ⟨v,hv,rfl⟩
      exact (le_of_eq (Nat.cast_inj.mpr (start_count (H) (X) U S sub v hv))).trans
        (ok.misses.1 _ h)
    · simp [TotalColoring.Flow.startCount, Walk.misses, hv, allowance, Real.rpow_nonneg]
  · intro i
    have bound := c.exceptional_total ep room ok i
    have eq := map_class (put (X)) (E₀) S (some i)
    rw [c.setting.live_eq] at eq
    unfold classes at bound
    rw [← eq, sum_map] at bound
    rw [class_count]
    refine le_trans (le_of_eq ?_) bound
    refine sum_congr rfl fun v hv => ?_
    exact Nat.cast_inj.mpr (start_count (H) (X) U S sub v (mem_filter.mp hv).1)

end
end MultiTotal.Stage
