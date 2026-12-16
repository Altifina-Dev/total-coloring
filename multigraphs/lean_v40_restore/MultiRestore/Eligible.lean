import MultiRestore.Room
import MultiRestore.Data
import MultiEntry.First

/-! The eligible names at entry are the working names retained
from the original frame. Their multiplicities and degrees bound the
trials. The initial layout pays for a whole grouped core. -/

namespace MultiTotal.Restore

open Finset Division Division.Frame
open scoped Classical

variable {V E J C : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {p : ℕ} {P : Plan G J p} {T : Frame P C}
    {A : Finset E} {g j : ℕ} {b e η θ : ℝ}

theorem eligible (h : T.Track A g j b e) (ground : T.Ground j b η) (ee : e ≤ T.ε)
    (gp : 0 < g) (gd : g ≤ T.D) (legal : T.Legal A) :
    (∀ x, (G.star (A ∩ T.A) x).card ≤ T.D) ∧
    (∀ x, x ∉ P.X ∪ P.W → ((G.star (A ∩ T.A) x).card:ℝ) ≤ 0.005*g) ∧
    (∀ x ∈ P.X ∪ P.W, ∀ y ∈ P.X ∪ P.W, (G.bundle x y ∩ (A ∩ T.A)).card ≤ T.μ) := by
  have repBound := rep T.A (Subset.refl A) h ground ee gp
  refine ⟨?_,repBound,?_⟩
  · intro x
    by_cases hx : x ∈ P.X ∪ P.W
    · have sub : G.star (A ∩ T.A) x ⊆ G.star A x :=
        filter_subset_filter _ inter_subset_left
      exact (card_le_card sub).trans ((h.regular x (mem_union.mp hx)).trans_le gd)
    · apply Nat.cast_le (α := ℝ) |>.mp
      exact (repBound x hx).trans ((mul_le_of_le_one_left (Nat.cast_nonneg g)
        (by norm_num : (0.005:ℝ) ≤ 1)).trans (Nat.cast_le.mpr gd))
  · intro x hx y hy
    exact (card_le_card (inter_subset_inter (Subset.refl _) inter_subset_left)).trans
      (legal.mult x hx y hy)

variable {U F : Type} {H : Graph U F} [Fintype U] [Fintype F] [DecidableRel H.underlying.Adj]
    {n N m : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ} {Y : H.Extraction T.D n N m α r a β γ}
    {L : Y.later.Tests}

theorem group_volume (A : Finset E) (lay : T.Layout Y L η θ) (i : J) :
    ((recv (A ∩ T.A) ((T.layer T.A T.D).B i)).volume G : ℝ) ≤ 2*η*T.D^2 := by
  rw [Request.volume,Nat.cast_sum]
  refine le_trans ?_ (lay.total i)
  refine sum_le_sum fun x _ => Nat.cast_le.mpr (card_le_card ?_)
  exact filter_subset_filter (G.Inc x) inter_subset_right

omit [Fintype E] [DecidableEq E] in
theorem group_card (T : Frame P C) {z t : ℝ}
    (s : Parameters T.μ N j T.g b η θ z β γ)
    (sc : Entry.FirstScale p T.μ j T.D b η θ z t)
    (bound : ∀ i, (((T.layer T.A T.D).B i).card:ℝ) ≤ numberBound T.μ T.D (2*η*T.D^2) θ)
    (i : J) : ((T.layer T.A T.D).B i).card ≤ T.D := by
  have mp : (1:ℝ) ≤ T.μ := by exact_mod_cast s.mp
  have en := s.en
  have one : 1/(2*(T.μ:ℝ)) ≤ 1 := by
    exact (div_le_one (by linarith only [mp])).mpr (by linarith only [mp])
  have top : 2*b/3 ≤ 1 := by linarith only [s.room,one,en]
  have dp : 0 < ((T.D-1:ℕ):ℝ) := Nat.cast_pos.mpr (by have := sc.big; omega)
  have pay := sc.budget.trans top
  unfold Entry.allowance Entry.fee at pay
  have paid := (div_le_one dp).mp pay
  have positive : 0 ≤ TotalColoring.EvenHost.error T.D := by
    unfold TotalColoring.EvenHost.error
    positivity
  apply Nat.cast_le (α := ℝ) |>.mp
  refine (bound i).trans (le_trans ?_ (Nat.cast_le.mpr (Nat.sub_le T.D 1)))
  linarith only [paid,show 0 ≤ 2*η*(T.D:ℝ) by positivity,
    show 0 ≤ 40*(T.μ:ℝ)*TotalColoring.EvenHost.error T.D by positivity,
    show 0 ≤ 3*(11*(T.μ:ℝ)*η*T.D) by positivity]

end MultiTotal.Restore
