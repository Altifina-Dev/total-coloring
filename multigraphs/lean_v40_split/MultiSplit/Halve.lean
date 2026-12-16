import MultiSplit.Labels
import MultiSplit.Reserve
import MultiSplit.SignHalf

/-!
Halve the indicated rows on X while controlling the internal
edge counts, the incidence classes, and a family of sparse
linear tests supported on the remaining edges.
-/

namespace MultiTotal.Division

open Finset Factor TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I T : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
  {d k N n : ℕ} {s K : ℝ} (G : Graph V E)

theorem halve {A : Finset E}
    (sc : Scale (Fintype.card I) d k N s n) (reg : ∀ x, (G.star A x).card ≤ k)
    (X : Finset V) (a b : E → V) (ends : ∀ e, G.Joins e (a e) (b e))
    (even : ∀ x ∈ X, Even (row a A x).card ∧ Even (row b A x).card)
    (lab : V → E → I) (w : T → E → ℝ) (kn : 0 ≤ K)
    (sparse : ∀ e ∈ A, ∑ i, |w i e| ≤ K)
    (zero : ∀ e ∈ A, inSet G X e → ∀ i, w i e = 0) :
    ∃ U ⊆ A, (∀ x ∈ X, 2 * (row a U x).card = (row a A x).card ∧
        2 * (row b U x).card = (row b A x).card) ∧
      (∀ i, |(∑ e ∈ U, w i e) - (∑ e ∈ A, w i e) / 2| ≤ 2*K) ∧
      (∀ x ∈ X, ∀ i, |(classCount G lab U x i : ℝ) - (classCount G lab A x i : ℝ) / 2| ≤ 1) ∧
      ∀ S ⊆ X, S.card ≤ N →
        |deviation A U (inSet G S)| ≤ (s ^ 3 + 4 * Fintype.card I) * S.card := by
  obtain ⟨l,r,apart,join,ev,recover⟩ := labels_on G X A a b ends
    (fun x hx => (even x hx).1) (fun x hx => (even x hx).2) lab
  obtain ⟨B,hB,U,hu,near⟩ := reserve G sc reg X l r apart join
  have sub : B ⊆ A := hB.trans (filter_subset _ _)
  have sep := apart_diff A B
  have rest (x) (hx : x ∈ copies I X) : Even (deg (incidence l r) (A \ B) x) := by
    have eq := deg_union (incidence l r) sep x
    rw [union_sdiff_of_subset sub] at eq
    have p := Nat.even_iff.mp (ev x hx)
    have h := hu.2 x
    exact Nat.even_iff.mpr (by omega)
  have empty (e) (he : e ∈ A \ B) (hl : l e ∈ copies I X) (hr : r e ∈ copies I X) :
      ∀ i, w i e = 0 := by
    apply zero e (mem_sdiff.mp he).1
    have left : (l e).2.1 ∈ X := (mem_filter.mp hl).2
    have right : (r e).2.1 ∈ X := (mem_filter.mp hr).2
    have j := join e
    unfold Graph.Joins at j
    unfold inSet
    grind
  obtain ⟨C,hC,hh,tests⟩ := weighted_half l r apart _ _ rest w kn
    (fun e he => sparse e (mem_sdiff.mp he).1) empty
  have all : U ∪ C ⊆ A := union_subset (hu.1.trans sub) (hC.trans sdiff_subset)
  have split := sep.mono hu.1 hC
  have half (x) (hx : x ∈ copies I X) :
      2 * deg (incidence l r) (U ∪ C) x = deg (incidence l r) A x := by
    rw [deg_union _ split,mul_add,hu.2,hh x hx,← deg_union _ sep,union_sdiff_of_subset sub]
  have ok := recover _ all half
  refine ⟨_,all,fun x hx => ⟨(ok x hx).1,(ok x hx).2.1⟩,?_,fun x hx => (ok x hx).2.2,near C hC⟩
  intro i
  have none (D : Finset E) (hd : D ⊆ B) : ∑ e ∈ D, w i e = 0 := by
    apply sum_eq_zero
    intro e he
    have hit := mem_filter.mp (hB (hd he))
    exact zero e hit.1 hit.2 i
  have eq := sum_union sep (f := w i)
  rw [union_sdiff_of_subset sub,none B (Subset.refl _),zero_add] at eq
  rw [sum_union split,none U hu.1,zero_add,eq]
  exact tests i

end
end MultiTotal.Division
