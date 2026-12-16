import MultiEntry.First
import MultiEntry.Slice
import MultiEntry.Pair
import MultiCopies.Join

/-! Sparsity of every small set of regular vertices in one slice. -/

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

variable [Fintype C] {d k j u l : ℕ} {b t z : ℝ} {W : Finset V}
    {R : Finset ((Bool × E) ⊕ V)} {idx : V → Option (Fin p)}
open Layers
local notation "T₁" => (enlarge T (pair V) idx)
local notation "A₁" => (active Bool (univ \ D) W)

theorem reserve_sparse (lay : T.Layout Y L η θ) (v : T.Values N j b η β)
    (s : Parameters T.μ N j T.g b η θ z β γ)
    (q : StageScale p u T.μ N j T.D l T.g b η θ z β)
    (sc : FirstScale p T.μ j T.D b η θ z t)
    (split : FirstSplit T₁ A₁ R d k j (2*b/3) (5/((T.D-1:ℕ):ℝ)+t) z) (c : Bool) :
    ∀ S ⊆ P.X ∪ P.W, S.card ≤ T.n →
      2*((G.inside S ∩ edgeSlice R c).card:ℝ) ≤ (1-T.g)*k*S.card := by
  have v₁ : (T₁).Values N j b η β := frame_values T (pair V) (fun _ => False) (artLab idx) ∅ v
  have lay₁ := enlarge_layout T (pair V) lay s.mp idx
  have bound := (q.ok T₁ rfl rfl rfl v₁).1
  have ground := lay₁.ground v₁ s bound
  have small : 5/((T.D-1:ℕ):ℝ)+t ≤ (T₁).ε := by
    refine sc.total.trans ?_
    rw [v₁.scale]
    exact le_add_of_nonneg_right ((add_nonneg (by positivity) sc.tn).trans sc.total)
  have kp : 0 < k := by
    apply Nat.cast_pos (α := ℝ) |>.mp
    exact lt_of_lt_of_le (by linarith only [sc.large] : 0 < 4*z*T.D) split.low
  have both := split.reserve_track.reserve_gap (by linarith only [s.bn] : 2*b/3 ≤ b) small
    ground kp (Subset.refl _)
  apply gap_slice G (pair V) (fun _ => Bool.false_ne_true) R _ c
  intro S hs ss
  apply both S _ ss
  rintro ⟨i,x⟩ hx
  simpa only [mem_union,plan_X,plan_W] using (mem_product.mp (hs hx)).2

end
end MultiTotal.Entry
