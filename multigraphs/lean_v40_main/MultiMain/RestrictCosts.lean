import MultiMain.RestrictFirst
import TotalColoring.StagesSum

/-!
## Costs in the first copy

The charge b comes from the later stages. The extra charge w records
the colors lost when dropping the initial joining edges. Subtracting both
recovers the tested number of misses in the chosen layer. The estimates
for b alone therefore need no additional term for those joining edges.
-/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Split TotalColoring.Restore
open TotalColoring.Round TotalColoring.Stages
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] {d N r n : ℕ}

structure FirstOutput (G : Graph V E) (F : SimpleGraph V) (T : Finset (Finset V))
    (L Z : I → Finset V) (a : I → ℝ) (U : Fin r → SimpleGraph V) (b w : V → ℕ)
    (d N n : ℕ) (γ : ℝ) : Prop where
  thin : ∀ j, Thin (U j)
  pairs : ∀ x y, times U x y ≤ (G.bundle x y).card ∨ (times U x y ≤ 1 ∧ NewPair F L Z x y)
  load : ∀ x, (added (G.view univ) U x : ℝ) ≤ n * (3 * err d)
  paid : ∀ x, b x + w x ≤ requests U x
  near : ∀ S ∈ T, |(∑ x ∈ S, ((requests U x : ℝ) - ((b x + w x : ℕ) : ℝ))) -
    r * (S.card : ℝ) / ((N*d:ℕ):ℝ)| ≤ n * (17 * err d)
  test : ∀ S ∈ T, (∑ x ∈ S, (b x : ℝ)) ≤ incomingCost d N r n γ * S.card + n * err d
  block : ∀ k, (∑ x ∈ L k ∪ Z k, (b x : ℝ)) ≤ padCost d N r n (a k) γ

variable [NeZero d] (G : Graph V E)
    {F : SimpleGraph V} {T : Finset (Finset V)} {L Z : I → Finset V}
    {a : I → ℝ} {M : Fin r → SimpleGraph (Copies d × V)} {c : Copies d × V → ℕ}
    {γ : ℝ} {q : V → ℕ}

theorem project_first (low : ∀ x, q x ≤ d)
    (later : Projected (G.restored (d := d) q)
      (clone (Copies d) F ⊔ (G.restored (d := d) q).view univ)
      (layers (Copies d) T) (parts (Copies d) L) (parts (Copies d) Z) (fun z => a z.2)
      M c d N n γ) (i : Copies d) :
    ∃ (U : Fin r → SimpleGraph V) (b w : V → ℕ),
      FirstOutput G F T L Z a U b w d N n γ ∧ ∀ x, w x ≤ q x := by
  obtain ⟨U, w, thin, pairs, load, cost⟩ := restrict_first G low later i
  refine ⟨U, fun x => c (i,x), w, ⟨thin, pairs, load, ?_, ?_, ?_, ?_⟩,
    fun x => (cost x).2⟩
  · intro x
    rw [(cost x).1]
    exact Nat.add_le_add_right (later.paid (i,x)) _
  · intro S hs
    have eq (x : V) : (requests U x : ℝ) - ((c (i,x) + w x : ℕ) : ℝ) =
        (requests M (i,x) : ℝ) - c (i,x) := by
      rw [(cost x).1, Nat.cast_add, Nat.cast_add, add_sub_add_right_eq_sub]
    have h := later.near _ (layer_mem_layers i hs)
    rw [sum_layer, card_layer] at h
    rw [sum_congr rfl (fun x _ => eq x)]
    exact h
  · intro S hs
    have h := later.test _ (layer_mem_layers i hs)
    rw [sum_layer, card_layer] at h
    exact h
  · intro k
    simpa only [parts, ← layer_union, sum_layer] using later.block (i,k)

end
end MultiTotal.Stage
