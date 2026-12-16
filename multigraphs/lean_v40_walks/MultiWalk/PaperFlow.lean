import MultiWalk.ThinFlow
import MultiWalk.Delete

/-! For the energy test use the full transition matrix. The allocated
simple paths use only the reserve after deleting protected names.
On every jump either a shortcut is available or a specific unprotected
edge can be chosen, even if other parallel edges were protected. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def Usable (G : Graph V E) (R F : Finset E) (K : Matrix V V ℝ) (x y : V) : Prop :=
  (∃ e ∈ R, e ∉ F ∧ e ∈ G.bundle x y) ∨ 0 < K x y

inductive Tail (G : Graph V E) (R F : Finset E) (M K : Matrix V V ℝ) : V → V → List V → Prop
  | last {x y : V} (matching : 0 < M x y) : Tail G R F M K x y [x,y]
  | step {x z w y : V} {s : List V} (matching : 0 < M x z)
      (jump : Usable G R F K z w) (rest : Tail G R F M K w y s) :
      Tail G R F M K x y (x :: z :: s)

omit [Fintype V] [DecidableEq V] in
theorem clean_tail (G : Graph V E) (R F : Finset E) {u : ℝ} {M K : Matrix V V ℝ}
    {x y : V} {s : List V} (alt : Alternates M (actual G (R \ F) u + K) x y s) :
    Tail G R F M K x y s := by
  induction alt with
  | last m => exact .last m
  | step m j _ ih => exact .step m (clean_jump G R F _ _ j) ih

theorem paper_flow (G : Graph V E) (R F : Finset E) {u : ℝ} (up : 0 < u)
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
    ∃ w, TotalColoring.Flow.Allocated T (pairWeight (actual G R u + K) M (flowLength γ l h))
      w (2048 * g / (l * d)) ∧
      ∀ x y r, 0 < w x y r →
        Valid T good (actual G (R \ F) u + K) M x y r ∧
        Usable G R F K x r.2.1 ∧ Tail G R F M K r.2.1 y (vertices r.1.val r.2.1 y r.2.2) := by
  have reduced := delete G R F up data fn fee
  have le (x y) : (actual G (R \ F) u + K) x y ≤ (actual G R u + K) x y :=
    add_le_add (actual_mono G up.le sdiff_subset x y) le_rfl
  obtain ⟨w,ok,valid⟩ := thin_flow_lemma reduced T dp gp lp gn hp
    (fun x y => (le x y).trans (cap x y)) diag missed loss le energy
  refine ⟨w,ok,?_⟩
  intro x y r pos
  have v := valid x y r pos
  exact ⟨v,clean_jump G R F _ _ v.first,clean_tail G R F v.rest⟩

end
end MultiTotal.Walk
