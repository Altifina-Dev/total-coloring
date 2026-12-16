import MultiTotal.Numbers

/-! Every original vertex is either left in place or sent to its
unique representative. Its former position becomes isolated in
the second case, so that the ambient type need not be trimmed. -/

namespace MultiTotal.Attach

open Finset
open scoped Classical
noncomputable section

variable {V E Z : Type} (G : Graph V E) (loc : V → Option Z)

def target (x : V) : V ⊕ Z :=
  match loc x with
  | none => .inl x
  | some z => .inr z

def Separate := ∀ e z, loc (G.a e) = some z → loc (G.b e) ≠ some z

theorem target_left (x y : V) : target loc x = .inl y ↔ loc y = none ∧ x = y := by
  cases h : loc x <;> simp [target,h] <;> grind

theorem target_right (x : V) (z : Z) : target loc x = .inr z ↔ loc x = some z := by
  cases h : loc x <;> simp [target,h]

theorem Separate.ok {G : Graph V E} {loc : V → Option Z} (sep : Separate G loc) :
    ∀ e, target loc (G.a e) ≠ target loc (G.b e) := by
  intro e eq
  cases h : loc (G.a e) with
  | none =>
    have a : target loc (G.a e) = .inl (G.a e) := (target_left loc _ _).mpr ⟨h,rfl⟩
    exact G.ne e ((target_left loc _ _).mp (eq.symm.trans a)).2.symm
  | some z =>
    have a := (target_right loc _ z).mpr h
    exact sep e z h ((target_right loc _ z).mp (eq.symm.trans a))

variable [Fintype V]

def stays := univ.filter (fun x => loc x = none)
def fiber (z : Z) := univ.filter (fun x => loc x = some z)

theorem mem_stays {x : V} : x ∈ stays loc ↔ loc x = none := by simp [stays]

theorem mem_fiber {x : V} {z : Z} : x ∈ fiber loc z ↔ loc x = some z := by simp [fiber]

theorem fiber_left (x : V) :
    univ.filter (fun y => target loc y = .inl x) =
      if loc x = none then {x} else ∅ := by
  ext y
  by_cases h : loc x = none <;> simp [target_left,h]

theorem fiber_right (z : Z) :
    univ.filter (fun x => target loc x = .inr z) = fiber loc z := by
  ext x
  simp [mem_fiber,target_right]

end
end MultiTotal.Attach
