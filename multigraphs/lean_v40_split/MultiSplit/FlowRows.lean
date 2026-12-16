import MultiSplit.FlowNetwork
import MultiTotalNext.RoundOrient

/-! Simultaneous rounding for edge names and the two levels of rows
at each end. Names outside the input finite set carry no requirements. -/

namespace MultiTotal.Division

open Finset Factor
open scoped Classical
noncomputable section

variable {E L R U V : Type}

def Rows (F : Finset E) (a : E → L) (x : E → ℝ) (f : E → ℕ) : Prop :=
  ∀ i, ⌊∑ e ∈ row a F i, x e⌋₊ ≤ (∑ e ∈ row a F i, f e) ∧
    (∑ e ∈ row a F i, f e) ≤ ⌈∑ e ∈ row a F i, x e⌉₊

private theorem restrict_group {M : Type} [AddCommMonoid M] [DecidableEq L]
    (F : Finset E) (a : E → L) (x : E → M) (i : L) :
    Network.group (fun e : ↥F => a e.val) (fun e => x e.val) i = ∑ e ∈ row a F i, x e := by
  rw [row, sum_filter, ← sum_attach F]
  unfold Network.group
  refine sum_congr rfl fun e _ => ?_
  by_cases h : a e.val = i <;> simp [h]

private theorem transfer [DecidableEq L] (F : Finset E) (a : E → L)
    (x : E → ℝ) (g : ↥F → ℕ) (f : E → ℕ) (same : ∀ e : ↥F, f e.val = g e)
    (h : Network.Rounded (fun e : ↥F => a e.val) (fun e => x e.val) g) :
    Rows F a x f := by
  intro i
  rw [← restrict_group F a x, ← restrict_group F a f, funext same]
  exact h i

theorem integral_rows [Fintype L] [Fintype R] [Fintype U] [Fintype V]
    [DecidableEq L] [DecidableEq R] [DecidableEq U] [DecidableEq V]
    (F : Finset E) (a : E → L) (b : E → R) (u : L → U) (v : R → V)
    (x : E → ℝ) (nn : ∀ e ∈ F, 0 ≤ x e) :
    ∃ f : E → ℕ, (∀ e ∈ F, ⌊x e⌋₊ ≤ f e ∧ f e ≤ ⌈x e⌉₊) ∧
      Rows F a x f ∧ Rows F b x f ∧ Rows F (u ∘ a) x f ∧ Rows F (v ∘ b) x f := by
  obtain ⟨g,good,left,right,first,last⟩ := Network.integral_groups
    (fun e : ↥F => a e.val) (fun e => b e.val) u v (fun e => x e.val)
    (fun e => nn e.val e.property)
  let f (e : E) := if he : e ∈ F then g ⟨e,he⟩ else 0
  have same (e : ↥F) : f e.val = g e := by simp [f,e.property]
  refine ⟨f, ?_, transfer F a x g f same left, transfer F b x g f same right,
    transfer F (u ∘ a) x g f same first, transfer F (v ∘ b) x g f same last⟩
  intro e he
  rw [show f e = g ⟨e,he⟩ from same ⟨e,he⟩]
  exact good ⟨e,he⟩

end
end MultiTotal.Division
