import MultiStep.LiftEnergy
import MultiWalk.Spread

/-! Move the tests between active vertices and the padded index set. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V W I : Type} (f : V ↪ W) (e : V → Option I)

def liftClass (x : W) : Option I :=
  if h : x ∈ Set.range f then e h.choose else none

@[simp] theorem liftClass_apply (x : V) : liftClass f e (f x) = e x := by
  have h : f x ∈ Set.range f := ⟨x, rfl⟩
  rw [liftClass, dite_eq_left h, f.injective h.choose_spec]

theorem map_class (S : Finset V) (i : Option I) :
    (S.filter fun x => e x = i).map f = (S.map f).filter fun x => liftClass f e x = i := by
  ext y
  simp only [mem_map, mem_filter]
  constructor
  · rintro ⟨x,⟨hx,ex⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩, (liftClass_apply f e x).trans ex⟩
  · rintro ⟨⟨x,hx,rfl⟩,ex⟩
    exact ⟨x,⟨hx,(liftClass_apply f e x).symm.trans ex⟩,rfl⟩

variable [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
    {Q : Matrix V V ℝ} {S : Finset V} {h d : ℕ} {l : ℝ}

theorem lift_returns (ok : Stage.Returns S Q e h d l) :
    Stage.Returns (S.map f) (liftKernel f Q) (liftClass f e) h d l := by
  intro x hx ex
  obtain ⟨x,hx₀,rfl⟩ := mem_map.mp hx
  rw [liftClass_apply] at ex
  rw [liftKernel_pow]
  exact ok x hx₀ ex

omit [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V] in
theorem missed_map (S : Finset V) (hit : W → Prop) (i : Option I) :
    (S.filter fun x => ¬ hit (f x) ∧ e x = i).map f =
      (S.map f).filter fun y => ¬ hit y ∧ liftClass f e y = i := by
  ext y
  simp only [mem_map, mem_filter]
  constructor
  · rintro ⟨x,⟨hx,miss,ex⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩, miss, (liftClass_apply f e x).trans ex⟩
  · rintro ⟨⟨x,hx,rfl⟩,miss,ex⟩
    exact ⟨x,⟨hx,miss,(liftClass_apply f e x).symm.trans ex⟩,rfl⟩

end
end MultiTotal.Walk
