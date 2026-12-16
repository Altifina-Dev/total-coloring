import MultiWalk.Named
import MultiWalk.Refine
import MultiWalk.PaperFlow

/-! The 9.4 allocation on paths with named reserve steps. Refine
the surviving walk before comparing with the original law, so that
no deleted label can receive mass. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem named_flow (G : Graph V E) (R F : Finset E) {u : ℝ} (up : 0 < u)
    {S : Finset V} {M K : Matrix V V ℝ} {good : V → Prop} {σ t δ b p f : ℝ}
    (data : JumpData S M (actual G R u) K good σ t δ b p)
    (fn : 0 ≤ f) (fee : ∀ x, ((G.star F x).card : ℝ) ≤ f)
    (T : Finset V) {γ l g : ℝ} {d h : ℕ}
    (dp : 0 < d) (gp : 0 < γ) (lp : 0 < l) (gn : 0 ≤ g) (hp : 0 < h)
    (cap : ∀ x y, (actual G R u + K) x y ≤ p) (diag : ∀ z, M z z = 0)
    (missed : ∀ z, ¬ good z → ∀ w, M z w = 0)
    (loss : (flowLength γ l h : ℝ) *
      (2 * (δ + f / u) + b * p + 4 * p * flowLength γ l h) ≤ 1 / 4)
    (energy : Energy (actual G R u + K) T h d g γ l) :
    ∃ t, TotalColoring.Flow.Allocated T
      (fun x y (z : NamedRoute V E (flowLength γ l h)) =>
        namedWeight G R u M K x y z.1 z.2)
      t (2048 * g / (l * d)) ∧
      ∀ x y z, 0 < t x y z →
        Valid T good (actual G (R \ F) u + K) M x y z.1 ∧
        ∀ i, match z.2 i with
        | none => 0 < K (endpoints x z.1 i).1 (endpoints x z.1 i).2
        | some e => e ∈ R ∧ e ∉ F ∧ e ∈ G.bundle (endpoints x z.1 i).1 (endpoints x z.1 i).2 := by
  have reduced := delete G R F up data fn fee
  have le (x y) : (actual G (R \ F) u + K) x y ≤ (actual G R u + K) x y :=
    add_le_add (actual_mono G up.le sdiff_subset x y) le_rfl
  obtain ⟨w,ok,valid⟩ := flow_lemma reduced T dp gp lp gn hp
    (fun x y => (le x y).trans (cap x y)) diag missed loss (energy.thin reduced.original le)
  obtain ⟨t,alloc,_,support⟩ := refine_alloc (L := Labels E) ok
    (namedWeight G (R \ F) u M K) (namedWeight_nn G _ up data.matching data.short_nn)
    (namedWeight_sum G _ u M K)
  refine ⟨t,⟨alloc.nn,?_,alloc.off,alloc.row,alloc.col⟩,?_⟩
  · intro x y z
    exact (alloc.bound x y z).trans (mul_le_mul_of_nonneg_left
      (namedWeight_le G R F up data.matching data.short_nn x y z.1 z.2) (by norm_num))
  · intro x y z pos
    obtain ⟨pr,pl⟩ := support x y z pos
    exact ⟨valid x y z.1 pr, namedWeight_valid G R F up data.matching data.short_nn pl⟩

end
end MultiTotal.Walk
