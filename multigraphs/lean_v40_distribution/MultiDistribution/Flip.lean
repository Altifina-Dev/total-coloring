import MultiDistribution.FlipCut
import Mathlib.Algebra.BigOperators.Field

/-!
# Comparing normalized cuts after changing exceptional vertices

In Lemma 14.4 the initial comparison is on a union S of cells.
Only the vertices in Z can change sides. For a changed vertex, the
links to the new set differ from the links to S by at most its
links to Z. The identity for the change of a cut uses one link
count to each set, so this last allowance is needed only once.
-/

namespace MultiTotal.Distribution

open Finset
open scoped Classical

variable {V E : Type} [DecidableEq V]

private theorem changed_sum (S T Z : Finset V) (changed : (T \ S) ∪ (S \ T) ⊆ Z)
    (f : V → ℝ) {B : ℝ} (bn : 0 ≤ B) (point : ∀ x ∈ Z, |f x| ≤ B) :
    |(∑ x ∈ T \ S, f x) - ∑ x ∈ S \ T, f x| ≤ B*Z.card := by
  have bound (Y : Finset V) (sub : Y ⊆ Z) : |∑ x ∈ Y, f x| ≤ B*Y.card := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x hx => point x (sub hx)).trans_eq ?_)
    simp [mul_comm]
  have dis : Disjoint (T \ S) (S \ T) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  have size : ((T \ S).card:ℝ) + (S \ T).card ≤ Z.card := by
    exact_mod_cast (card_union_of_disjoint dis).symm.trans_le (card_le_card changed)
  refine (abs_sub _ _).trans ((add_le_add (bound _ (subset_union_left.trans changed))
    (bound _ (subset_union_right.trans changed))).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left size bn

variable (G : Graph V E) (F : Finset E)

theorem links_change (S T Z : Finset V) (changed : (T \ S) ∪ (S \ T) ⊆ Z) (x : V) :
    |links G F x T - links G F x S| ≤ links G F x Z := by
  have eq : links G F x T - links G F x S =
      links G F x (T \ S) - links G F x (S \ T) := by
    unfold links Graph.edgeTo
    rw [sum_sdiff_sub_sum_sdiff]
  rw [eq,abs_le]
  have right := links_mono G F x (subset_union_right.trans changed)
  have left := links_mono G F x (subset_union_left.trans changed)
  constructor
  · linarith only [right,links_nonneg G F x (T \ S)]
  · linarith only [left,links_nonneg G F x (S \ T)]

private theorem scaled_links {d : ℕ} (dp : 0 < d) (S T Z : Finset V)
    (changed : (T \ S) ∪ (S \ T) ⊆ Z) (x : V) :
    |links G F x T/d - links G F x S/d| ≤ links G F x Z/d := by
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr dp
  rw [← sub_div,abs_div,abs_of_pos pos]
  exact div_le_div_of_nonneg_right (links_change G F S T Z changed x) pos.le

variable [Fintype E] [DecidableEq E]

theorem cut_distance (S T Z : Finset V) (changed : (T \ S) ∪ (S \ T) ⊆ Z)
    {B : ℝ} (bn : 0 ≤ B) (cap : ∀ x ∈ Z, ((G.star F x).card:ℝ) ≤ B) :
    |cut G F T - cut G F S| ≤ B*Z.card := by
  rw [cut_change]
  apply changed_sum S T Z changed _ bn
  intro x hx
  rw [abs_le]
  constructor
  · linarith only [cap x hx,links_degree G F x T,links_degree G F x S]
  · linarith only [cap x hx,links_nonneg G F x T,links_nonneg G F x S]

variable (F' : Finset E) {d k : ℕ} {D L P : ℝ} (dp : 0 < d) (kp : 0 < k)
    (dn : 0 ≤ D) (ln : 0 ≤ L) (pn : 0 ≤ P) (S T Z : Finset V)
    (changed : (T \ S) ∪ (S \ T) ⊆ Z)
    (degrees : ∀ x ∈ Z, |((G.star F' x).card:ℝ)/k - ((G.star F x).card:ℝ)/d| ≤ D)
    (toS : ∀ x ∈ Z, |links G F' x S/k - links G F x S/d| ≤ L)
    (toZ : ∀ x ∈ Z, links G F' x Z/k + links G F x Z/d ≤ P)

include dp kp dn ln pn changed degrees toS toZ

theorem flip_bound :
    |(cut G F' T/k - cut G F T/d) - (cut G F' S/k - cut G F S/d)| ≤
      (D + 2*L + P)*Z.card := by
  let f (H : Finset E) (r : ℕ) (x : V) :=
    (((G.star H x).card:ℝ) - links G H x S - links G H x T)/r
  have scale (H : Finset E) (r : ℕ) : (cut G H T - cut G H S)/r =
      (∑ x ∈ T \ S, f H r x) - ∑ x ∈ S \ T, f H r x := by
    rw [cut_change,sub_div,sum_div,sum_div]
  have eq : (cut G F' T/k - cut G F T/d) - (cut G F' S/k - cut G F S/d) =
      (∑ x ∈ T \ S, (f F' k x - f F d x)) - ∑ x ∈ S \ T, (f F' k x - f F d x) := by
    calc
      _ = (cut G F' T - cut G F' S)/k - (cut G F T - cut G F S)/d := by ring
      _ = _ := by rw [scale,scale,sum_sub_distrib,sum_sub_distrib]; ring
  rw [eq]
  apply changed_sum S T Z changed _ (by linarith only [dn,ln,pn])
  intro x hx
  obtain ⟨hl,hu⟩ := abs_le.mp (scaled_links G F dp S T Z changed x)
  obtain ⟨hl',hu'⟩ := abs_le.mp (scaled_links G F' kp S T Z changed x)
  obtain ⟨dl,du⟩ := abs_le.mp (degrees x hx)
  obtain ⟨sl,su⟩ := abs_le.mp (toS x hx)
  simp only [f,sub_div,abs_le]
  constructor <;> linarith only [hl,hu,hl',hu',dl,du,sl,su,toZ x hx]

theorem flip :
    |(cut G F' T/k - cut G F T/d) - (cut G F' S/k - cut G F S/d)| ≤
      (D + 2*(L+P))*Z.card := by
  refine (flip_bound G F F' dp kp dn ln pn S T Z changed degrees toS toZ).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [pn]) (Nat.cast_nonneg _)

end MultiTotal.Distribution
