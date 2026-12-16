import MultiEntry.Mass

/-! The induced discrepancy on a union of cells and ordinary vertices.
The contribution from edges between these two sets uses one test per vertex and cell. -/

namespace MultiTotal.Entry

open Finset Division Factor TotalColoring.Split
open scoped Classical

private theorem sum_error {α : Type} (S : Finset α) (a b : α → ℝ) {s t : ℝ}
    (row : ∀ i, |b i - s * a i| ≤ t) :
    |(∑ i ∈ S, b i) - s * ∑ i ∈ S, a i| ≤ S.card * t := by
  rw [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => row i).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]

theorem union_error {V E J : Type} {G : Graph V E} {p : ℕ}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (P : Plan G J p) (A B : Finset E) (ra : ∀ e ∈ A, P.realEdge e)
    (rb : ∀ e ∈ B, P.realEdge e) (I : Finset J) (Y : Finset V) (sub : Y ⊆ P.X)
    {s d t c : ℝ} (low : |mass B (inSet G Y) - s * mass A (inSet G Y)| ≤ d * Y.card)
    (into : ∀ x i, |(P.count B (.into x i):ℝ) - s * P.count A (.into x i)| ≤ t)
    (deg : ∀ x, |((G.star B x).card:ℝ) - s * (G.star A x).card| ≤ t)
    (cut : |P.wall B I - s * P.wall A I| ≤ c) :
    let U := univ.filter (fun x => ∃ i ∈ I, P.cell x = some i)
    2 * |mass B (inSet G (U ∪ Y)) - s * mass A (inSet G (U ∪ Y))| ≤
      2 * (d * Y.card) + 2 * (Y.card * (I.card * t)) + U.card * t + c := by
  intro U
  have cross := sum_error Y
    (fun x => ∑ i ∈ I, (P.count A (.into x i):ℝ))
    (fun x => ∑ i ∈ I, (P.count B (.into x i):ℝ))
    (fun x => sum_error I (fun i => (P.count A (.into x i):ℝ))
      (fun i => (P.count B (.into x i):ℝ)) (into x))
  have stars := sum_error U (fun x => ((G.star A x).card:ℝ))
    (fun x => ((G.star B x).card:ℝ)) deg
  have old := congrArg (fun r : ℝ => s * r) (union_mass P A ra I Y sub)
  have now := union_mass P B rb I Y sub
  have two (x : ℝ) : 2 * |x| = |2 * x| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [two,abs_le]
  constructor <;> linarith only [old,now,abs_le.mp low,abs_le.mp cross,abs_le.mp stars,abs_le.mp cut]

end MultiTotal.Entry
