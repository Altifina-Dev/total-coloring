import MultiSplit.Plan

/-!
The cut of a union of cells in Proposition 14.3. An actual edge
between two selected cells contributes twice to the sum of their
individual cuts. Subtracting the ordered cell-pair tests removes
both contributions. The diagonal tests vanish.
-/

namespace MultiTotal.Division.Plan

open Finset
open scoped Classical
noncomputable section

variable {V E J : Type} {G : Graph V E} {p : ℕ} (P : Plan G J p)

def wall (A : Finset E) (I : Finset J) : ℝ :=
  (A.filter fun e => P.realEdge e ∧
    ¬ ((∃ i ∈ I, P.cell (G.a e) = some i) ↔ (∃ i ∈ I, P.cell (G.b e) = some i))).card

theorem wall_boundary [Fintype V] [Fintype E] [DecidableEq E] (A : Finset E) (I : Finset J) :
    P.wall A I = ((G.boundary (univ.filter fun x => ∃ i ∈ I, P.cell x = some i) ∩
      A.filter P.realEdge).card:ℝ) := by
  unfold wall
  refine congrArg (fun S : Finset E => (S.card:ℝ)) ?_
  ext e
  simp only [Graph.boundary,mem_inter,mem_filter,mem_univ,true_and]
  tauto

private def point (x : Option J) (i : J) : ℝ := if x = some i then 1 else 0

private theorem point_sum (I : Finset J) (x : Option J) :
    ∑ i ∈ I, point x i = if ∃ i ∈ I, x = some i then 1 else 0 := by
  cases x <;> simp [point]

private def wt (s : CellTest V J) (e : E) :=
  cellWeight G P.X P.W P.cell P.side P.realEdge s e

private theorem wall_at (I : Finset J) (e : E) :
    (if P.realEdge e ∧ ¬ ((∃ i ∈ I, P.cell (G.a e) = some i) ↔
      (∃ i ∈ I, P.cell (G.b e) = some i)) then (1:ℝ) else 0) =
      (∑ i ∈ I, P.wt (.cut i) e) - ∑ i ∈ I, ∑ j ∈ I, P.wt (.between i j) e := by
  by_cases real : P.realEdge e
  case neg => simp [wt,cellWeight,cellMatch,real]
  by_cases same : P.cell (G.a e) = P.cell (G.b e)
  · have zero (i j : J) : P.wt (.between i j) e = 0 := by
      apply ite_eq_right
      simp only [cellMatch,CellTest.forward]
      grind
    simp only [zero]
    simp [wt,cellWeight,cellMatch,CellTest.forward,same]
  have cut (i : J) : P.wt (.cut i) e =
      point (P.cell (G.a e)) i + point (P.cell (G.b e)) i := by
    by_cases a : P.cell (G.a e) = some i
    · have b : P.cell (G.b e) ≠ some i := fun b => same (a.trans b.symm)
      simp [wt,cellWeight,cellMatch,CellTest.forward,point,real,a,b]
    · simp [wt,cellWeight,cellMatch,CellTest.forward,point,real,a]
  have pair (i j : J) : P.wt (.between i j) e =
      point (P.cell (G.a e)) i * point (P.cell (G.b e)) j +
      point (P.cell (G.b e)) i * point (P.cell (G.a e)) j := by
    by_cases a : P.cell (G.a e) = some i
    · have b : P.cell (G.b e) ≠ some i := fun b => same (a.trans b.symm)
      by_cases eq : i = j
      · subst j
        simp [wt,cellWeight,cellMatch,CellTest.forward,point,b]
      simp [wt,cellWeight,cellMatch,CellTest.forward,point,real,a,b,eq]
    by_cases b : P.cell (G.b e) = some i
    · by_cases eq : i = j
      · subst j
        simp [wt,cellWeight,cellMatch,CellTest.forward,point,a]
      simp [wt,cellWeight,cellMatch,CellTest.forward,point,real,a,b,eq]
    simp [wt,cellWeight,cellMatch,CellTest.forward,point,a,b]
  simp only [cut,pair,sum_add_distrib,← mul_sum,← sum_mul,point_sum]
  by_cases left : ∃ i ∈ I, P.cell (G.a e) = some i <;>
    by_cases right : ∃ i ∈ I, P.cell (G.b e) = some i <;> simp [left,right,real]

theorem wall_eq (A : Finset E) (I : Finset J) :
    P.wall A I = (∑ i ∈ I, (P.count A (.cut i):ℝ)) -
      ∑ i ∈ I, ∑ j ∈ I, (P.count A (.between i j):ℝ) := by
  have as_sum (s : CellTest V J) : (P.count A s:ℝ) = ∑ e ∈ A, P.wt s e :=
    (cell_count G P.X P.W P.cell P.side P.realEdge A s).symm
  rw [wall,← sum_boole]
  simp_rw [P.wall_at I,as_sum]
  rw [sum_sub_distrib]
  congr 1
  · rw [sum_comm]
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm

theorem wall_error (A B : Finset E) (I : Finset J) (u v t : ℝ)
    (bound : ∀ s, |u * P.count B s - v * P.count A s| ≤ t) :
    |u * P.wall B I - v * P.wall A I| ≤ t * ((I.card:ℝ) + (I.card:ℝ)^2) := by
  let d (s : CellTest V J) := u * P.count B s - v * P.count A s
  have one : |∑ i ∈ I, d (.cut i)| ≤ I.card * t := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => bound (.cut i)).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul]
  have row (i : J) : |∑ j ∈ I, d (.between i j)| ≤ I.card * t := by
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun j _ => bound (.between i j)).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul]
  have two : |∑ i ∈ I, ∑ j ∈ I, d (.between i j)| ≤ I.card * (I.card * t) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => row i).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul]
  have result := (abs_sub _ _).trans (add_le_add one two)
  rw [wall_eq,wall_eq,mul_sub,mul_sub,sub_sub_sub_comm]
  simp only [d,mul_sum,← sum_sub_distrib] at result ⊢
  exact result.trans_eq (by ring)

end
end MultiTotal.Division.Plan
