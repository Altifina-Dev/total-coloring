import MultiSplit.FlowBounds

/-! Flows of capacity one can be read as a subset of edge names.
Each row sum of its indicator counts the retained names in that row. -/

namespace MultiTotal.Division

open Finset Factor
open scoped Classical

variable {E L R U V : Type} {F C : Finset E}

theorem Rows.agree {a : E → L} {x : E → ℝ} {f g : E → ℕ} (h : Rows F a x f)
    (same : ∀ e ∈ F, f e = g e) : Rows F a x g := by
  intro i
  have eq : ∑ e ∈ row a F i, f e = ∑ e ∈ row a F i, g e :=
    sum_congr rfl fun e he => same e (filter_subset _ _ he)
  rw [← eq]
  exact h i

variable [DecidableEq E]

theorem count_rows (sub : C ⊆ F) (a : E → L) (i : L) :
    (∑ e ∈ row a F i, if e ∈ C then 1 else 0 : ℕ) = (row a C i).card := by
  have eq : (row a F i).filter (fun e => e ∈ C) = row a C i := by
    ext e
    simp only [row, mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩⟩
  rw [← sum_filter, eq]
  simp

theorem select_rows [Fintype L] [Fintype R] [Fintype U] [Fintype V]
    [DecidableEq L] [DecidableEq R] [DecidableEq U] [DecidableEq V]
    (F : Finset E) (a : E → L) (b : E → R) (u : L → U) (v : R → V)
    (x : E → ℝ) (nn : ∀ e ∈ F, 0 ≤ x e) (hi : ∀ e ∈ F, x e ≤ 1) :
    ∃ C ⊆ F, Rows F a x (fun e => if e ∈ C then 1 else 0) ∧
      Rows F b x (fun e => if e ∈ C then 1 else 0) ∧
      Rows F (u ∘ a) x (fun e => if e ∈ C then 1 else 0) ∧
      Rows F (v ∘ b) x (fun e => if e ∈ C then 1 else 0) := by
  obtain ⟨f,box,l,r,p,q⟩ := integral_rows F a b u v x nn
  let C := F.filter fun e => f e = 1
  have same (e) (he : e ∈ F) : f e = if e ∈ C then 1 else 0 := by
    have cap : f e ≤ 1 := (box e he).2.trans (Nat.ceil_le.mpr (by simpa using hi e he))
    simp only [C, mem_filter, he, true_and]
    split <;> omega
  exact ⟨C, filter_subset _ _, l.agree same, r.agree same, p.agree same, q.agree same⟩

end MultiTotal.Division
