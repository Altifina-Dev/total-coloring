import MultiTransition.Approx
import MultiEntry.Point
import MultiEntry.Induced
import MultiEntry.Cells

/-! Charge changes after the selection once at each vertex and
once at each cell. The copied graph already contains the new
artificial names, so all these comparisons use the same graph. -/

namespace MultiTotal.Transition

open Finset Division Division.Frame TotalColoring.Split
open scoped Classical
noncomputable section

open Entry

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {k q g j N : ℕ} {b e z : ℝ} {A B : Finset E}

private theorem move {x y u v c : ℝ} (a : |x/k-u| ≤ v) (h : |y-x| ≤ c) :
    |y/k-u| ≤ v+c/k := by
  refine (abs_sub_le _ (x/k) _).trans ?_
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),add_comm v]
  exact add_le_add (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)) a

variable [DecidableEq J] {D : Finset E} {u c : ℝ}

set_option maxHeartbeats 1800000 in
theorem amend (h : Approx T A k j b e)
    (left : A \ B ⊆ D) (right : B \ A ⊆ D)
    (reg : ∀ x ∈ P.X ∪ P.W, (G.star B x).card = k)
    (point : ∀ x, ((G.star D x).card:ℝ) ≤ u)
    (cell : ∀ i, (∑ x ∈ univ.filter (fun x => P.cell x = some i),
      ((G.star D x).card : ℝ)) ≤ c) (un : 0 ≤ u) :
    T.Track B k j (b+c/k) (e+u/k) := by
  have localChange (x : V) (f : Finset E → ℕ) (loc : AtVertex G x f)
      (old : |(f A:ℝ)/k - (f T.A:ℝ)/T.D| ≤ e) :
      |(f B:ℝ)/k - (f T.A:ℝ)/T.D| ≤ e+u/k :=
    move old ((loc.change left right).trans (point x))
  refine ⟨fun x hx => reg x (mem_union.mpr hx),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun x hx i => localChange x (fun S => P.cl S x i) (at_class P x i) (h.classes x hx i)
  · exact fun x hx => localChange x (fun S => (P.bag S x).card) (at_bag P x) (h.bags x hx)
  · exact fun x => localChange x (fun S => (G.star S x).card) (at_degree G x) (h.degree x)
  · exact fun x hx => localChange x (fun S => P.count S (.reps x)) (at_reps P x) (h.reps x hx)
  · exact fun x hx i => localChange x (fun S => P.count S (.group x i)) (at_group P x i) (h.group x hx i)
  · exact fun x hx i => localChange x (fun S => P.count S (.into x i)) (at_into P x i) (h.into x hx i)
  · intro i ne
    refine (move (h.signs i ne) (signed_change P left right cell i)).trans ?_
    linarith only [show 0 ≤ u/k by positivity]
  · intro I few
    refine (move (h.cuts I few) (wall_change P left right cell I)).trans ?_
    have extra : 0 ≤ u/k * (1+P.wall T.A I/T.D) := by unfold Plan.wall; positivity
    exact (le_add_of_nonneg_right extra).trans_eq (by ring)
  · intro S hs ss
    exact (move (h.induced S hs ss) (mass_change G left right point S)).trans_eq (by ring)

end
end MultiTotal.Transition
