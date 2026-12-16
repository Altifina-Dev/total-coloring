import MultiTransition.Charge
import MultiFactors.Frame

/-! The cell sum separates into the grouped representatives and
the high vertices assigned to that group. The multiplicity bound
enters through the size of the second set and the incoming rate. -/

namespace MultiTotal.Transition

open Finset Division Division.Frame TotalColoring.Split
open scoped Classical
noncomputable section

open Restore

def cellCost (d N q μ : ℕ) (γ η : ℝ) :=
  let w := 11*(μ:ℝ)*η*d
  groupRate d N q γ (2*η) + err d +
    (2*(rate d N q μ γ*w + err d) + (q*w/((N*d:ℕ):ℝ) + 17*err d))

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {k q g j N : ℕ} {b e z : ℝ} {A B : Finset E}
    [Fintype E] {Q : V → Finset E} {D : Finset E}
    {m r : V → ℕ} {η γ : ℝ} {M : Finset (Request V E)}

omit [Fintype E] [DecidableEq E] in
theorem reps_out (T : Frame P C) (i : J) (x : V) (hx : x ∈ (T.layer T.A T.D).B i) :
    x ∉ P.X ∪ P.W := by
  obtain ⟨hw,hi⟩ := (T.mem_B i x).mp hx
  intro hit
  have no := (P.cells x).mpr ((mem_union.mp hit).resolve_right hw)
  rw [hi] at no
  contradiction

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem assigned_sub (P : Plan G J p) (i : J) : assigned P i ⊆ P.X ∪ P.W :=
  fun _ h => mem_union_right _ (mem_filter.mp h).1

variable [DecidableEq J]

theorem cell_charge (a : Chosen G A D (P.X ∪ P.W) M m Q T.D N q T.μ γ)
    (low : ∀ x, r x ≤ (Stage.incoming G Q x \ Q x).card)
    (skip : ∀ x, x ∉ P.X ∪ P.W → r x = 0)
    (off : ∀ x, x ∉ P.X ∪ P.W → m x = 0)
    (en : 0 ≤ η) (es : 2*η ≤ 1) (gp : 0 < γ) (i : J)
    (group : recv D ((T.layer T.A T.D).B i) ∈ M)
    (high : recv D (assigned P i) ∈ M)
    (vol : ((recv D ((T.layer T.A T.D).B i)).volume G:ℝ) ≤ 2*η*T.D^2)
    (size : ((assigned P i).card:ℝ) ≤ 11*T.μ*η*T.D)
    (miss : |(∑ x ∈ assigned P i, (m x:ℝ)) -
      q*(((assigned P i).card:ℝ)/((N*T.D:ℕ):ℝ))| ≤ 17*err T.D) :
    (∑ x ∈ univ.filter (fun x => P.cell x = some i),
      (((G.star (univ.biUnion Q) x).card:ℝ) + r x)) ≤ cellCost T.D N q T.μ γ η := by
  have eq : univ.filter (fun x => P.cell x = some i) =
      (T.layer T.A T.D).B i ∪ assigned P i := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_union,T.mem_B,assigned]
    tauto
  have dis : Disjoint ((T.layer T.A T.D).B i) (assigned P i) :=
    disjoint_left.mpr fun x hx hy => (T.mem_B i x |>.mp hx).1 (by
      simp only [assigned, mem_filter] at hy
      exact hy.1)
  have left := group_charge a group (fun x hx => off x (reps_out T i x hx))
    (fun x hx => skip x (reps_out T i x hx)) (by positivity) es
    (vol.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have right := high_charge a high (assigned_sub P i) low miss
  rw [eq,sum_union dis]
  unfold cellCost
  dsimp only
  refine add_le_add left (right.trans ?_)
  have rn : 0 ≤ rate T.D N q T.μ γ := by unfold rate err; positivity
  gcongr

end
end MultiTotal.Transition
