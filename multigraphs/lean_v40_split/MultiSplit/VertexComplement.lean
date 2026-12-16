import MultiSplit.Plan

/-! Taking the complementary set reverses every discrepancy, including
the signed one. The error for an induced set still uses the original
degree k. -/

namespace MultiTotal.Division.Plan

open Finset Factor TotalColoring.Split
open scoped Classical

variable {V E J : Type} [DecidableEq E] {G : Graph V E} {p : ℕ}

private theorem reverse_error {k m : ℕ} (kp : 0 < k) (mk : m ≤ k)
    {a b c t : ℝ} (parts : c + b = a) (near : |b - ((m : ℝ) / k) * a| ≤ t) :
    |c - (((k - m : ℕ) : ℝ) / k) * a| ≤ t := by
  have eq : ((k - m : ℕ) : ℝ) / k = 1 - (m : ℝ) / k := by
    rw [Nat.cast_sub mk, sub_div, div_self (by positivity)]
  rw [eq, show c - (1 - (m : ℝ) / k) * a = -(b - ((m : ℝ) / k) * a) by
    linarith only [parts], abs_neg]
  exact near

theorem complement [Fintype V] (P : Plan G J p) {A U : Finset E} {k m N : ℕ} {z : ℝ}
    (kp : 0 < k) (mk : m ≤ k) (ready : P.Ready A k z) (good : P.Good A U k m N z) :
    P.Good A (A \ U) k (k - m) N z := by
  have split (q : E → Prop) : mass (A \ U) q + mass U q = mass A q := by
    rw [← mass_union sdiff_disjoint, sdiff_union_of_subset good.sub]
  have stars (x : V) :
      ((G.star (A \ U) x).card : ℝ) + (G.star U x).card = (G.star A x).card :=
    split (G.Inc x)
  refine ⟨sdiff_subset, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have eq := stars x
    rw [ready.regular x hx, good.regular x hx] at eq
    have totals : (G.star (A \ U) x).card + m = k := by exact_mod_cast eq
    omega
  · intro x hx j
    refine reverse_error kp mk ?_ (good.classes x hx j)
    have eq (S : Finset E) : (P.cl S x j : ℝ) =
        mass S (fun e => G.Inc x e ∧ P.lab x e j = true) := by
      unfold cl Graph.star mass
      apply congrArg (fun Z : Finset E => (Z.card : ℝ))
      ext e
      simp only [mem_filter, and_assoc]
    rw [eq, eq, eq]
    exact split _
  · intro x hx
    refine reverse_error kp mk ?_ (good.bags x hx)
    have eq (S : Finset E) : ((P.bag S x).card : ℝ) =
        mass S (fun e => e ∈ P.R ∧ P.u e = x) := by
      unfold bag saved row mass
      apply congrArg (fun Z : Finset E => (Z.card : ℝ))
      ext e
      simp only [mem_filter, mem_inter, and_assoc]
    rw [eq, eq, eq]
    exact split _
  · exact fun x => reverse_error kp mk (stars x) (good.degree x)
  · intro i
    refine reverse_error kp mk ?_ (good.signs i)
    unfold signed
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    split
    · rw [← mul_add, stars]
    · rw [add_zero]
  · exact fun t => reverse_error kp mk
      (split (cellMatch G P.X P.W P.cell P.side P.realEdge t)) (good.cells t)
  · exact fun S hs hn => reverse_error kp mk (split (inSet G S)) (good.induced S hs hn)

end MultiTotal.Division.Plan
