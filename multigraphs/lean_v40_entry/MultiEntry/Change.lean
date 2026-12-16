import MultiEntry.Cells
import MultiEntry.Point
import MultiEntry.Induced
import MultiEntry.Origin
import MultiEntry.Ratio

/-! Enter the comparison regime of Proposition 14.3 after deleting
one net incidence at every regular vertex. The touched set covers
all insertions and deletions. The cost of the new denominator is
paid from the initial count of each cut. -/

namespace MultiTotal.Entry

open Finset Division Division.Frame
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    {A B D : Finset E}

variable [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    {U F : Type} {H : Graph U F} [Fintype U] [Fintype F] [DecidableRel H.underlying.Adj]
    {n N m : ℕ} {α : ℕ → ℝ} {β γ r a η θ : ℝ} {Y : H.Extraction T.D n N m α r a β γ}
    {L : Y.later.Tests} [Fintype E]

open Factor TotalColoring.Split

variable [DecidableEq J] {c : ℝ}

structure Edit (B D : Finset E) (c : ℝ) : Prop where
  regular : ∀ x, x ∈ P.X ∨ x ∈ P.W → (G.star B x).card = T.D-1
  left : T.A \ B ⊆ D
  right : B \ T.A ⊆ D
  point : ∀ x, ((G.star D x).card:ℝ) ≤ 4
  cell : ∀ i, (∑ x ∈ univ.filter (fun x => P.cell x = some i), ((G.star D x).card:ℝ)) ≤ c

variable {T}

theorem Edit.local_bound (h : Edit T B D c) (l : T.Layout Y L η θ)
    (small : 8*θ ≤ 1) (big : 2 ≤ T.D) {x : V} {f : Finset E → ℕ}
    (loc : AtVertex G x f) :
    |(f B:ℝ)/((T.D-1:ℕ):ℝ) - (f T.A:ℝ)/T.D| ≤ 5/((T.D-1:ℕ):ℝ) :=
  shift_card big ((loc.change h.left h.right).trans (h.point x))
    ((loc.bound T.A).trans (degree_bound T l small x))

set_option maxHeartbeats 850000 in
theorem Edit.track (h : Edit T B D c) (l : T.Layout Y L η θ)
    (small : 8*θ ≤ 1) (big : 2 ≤ T.D) (en : 0 ≤ η) (j : ℕ) :
    T.Track B (T.D-1) j ((2*η*T.D+c)/((T.D-1:ℕ):ℝ)) (5/((T.D-1:ℕ):ℝ)) := by
  refine ⟨h.regular,fun x _ i => h.local_bound (x := x) l small big (at_class P x i),
    fun x _ => h.local_bound (x := x) l small big (at_bag P x),
    fun x => h.local_bound (x := x) l small big (at_degree G x),
    fun x _ => h.local_bound (x := x) l small big (at_reps P x),
    fun x _ i => h.local_bound (x := x) l small big (at_group P x i),
    fun x _ i => h.local_bound (x := x) l small big (at_into P x i),?_,?_,?_⟩
  · intro i _
    exact (shift_sign big (signed_change P h.left h.right h.cell i) (signed_bound T l i)).trans
      (le_add_of_nonneg_right (by positivity))
  · intro I _
    exact shift_cut big (wall_change P h.left h.right h.cell I) (by unfold Plan.wall; positivity) en
  · intro S _ _
    exact shift_mass big (mass_change G h.left h.right h.point S)
      (by rw [mass_part]; positivity)
      (mass_upper G (fun x => Nat.cast_le.mpr (degree_bound T l small x)) S)

end
end MultiTotal.Entry
