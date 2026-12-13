import TotalColoring.SpreadHalf

/-! A single division of an embedded palette, using a matrix
test only at vertices with at least one missing color. -/

namespace TotalColoring.Spread

open Finset Kempe Oriented.System
open scoped Classical
noncomputable section

variable {V C D K I : Type} [Fintype V] [Fintype I] [Fintype D] [Fintype K]
    {G : SimpleGraph V} {A : Classes G C}
    {fine coarse : Finset (Finset V)} {flip : V → Prop} {U : Finset V}
    {T : Tests V I} {s t : ℝ} (e : D ↪ C) (pair : D ≃ K × Bool)

theorem cut (grp : Grouping fine coarse flip)
    (out : ∀ x ∈ U, ∀ S ∈ coarse, x ∉ S)
    (full : A.covers) (good : Smooth A fine coarse flip)
    (hs : 85 ≤ s) (ht : 0 ≤ t) (split : 2 * t ^ 4 = s ^ 4)
    (start : Fits (slice A e) U T (s ^ 4 + 85 * s ^ 3)) :
    ∃ B : Classes G C, B.covers ∧ Smooth B fine coarse flip ∧
      (∀ c, c ∉ Set.range e → B.free c = A.free c) ∧
      ∀ b, Fits (slice B (half e pair b)) U T (t ^ 4 + 85 * t ^ 3) := by
  obtain ⟨H⟩ := exists_doubles (slice A e) grp pair
  let _ := Fintype.ofFinite H.Signal
  let v := site (slice A e) U
  let sig (z : ↥(holes (slice A e) U)) := H.signal (pair z.val.2).1 z.val.1
  let label (z : ↥(holes (slice A e) U)) := flipBy (pair z.val.2).2
  have fit : Divide.Fits (T.weight v) s := start.divide
  obtain ⟨f, bounds⟩ := Divide.divide sig label (T.weight v) hs (H.two U out)
    (T.range v) fit (T.incidence v hs fit) ht split
  refine ⟨turn A e H f, turn_covers A e H f full, turn_smooth A e H f grp good,
    turn_fixed A e H f, fun b => ⟨?_, ?_⟩⟩
  · intro j x hx pos
    obtain ⟨i,hi⟩ := (misses_pos _).mp pos
    let a := pair.symm (i,b)
    have free : (H.altered f).free a x := (turn_free A e H f a x).mp hi
    let y : ↥(holes (H.altered f) U) := ⟨(x,a),mem_holes.mpr ⟨hx,free⟩⟩
    have mem : x ∈ univ.image v := by
      obtain ⟨z,hz⟩ := (H.move f U).surjective y
      exact mem_image.mpr ⟨z,mem_univ _,(H.move_vertex f U z).symm.trans
        (congrArg (fun q => q.val.1) hz)⟩
    rw [turn_mass]
    exact bounds (.inl (j,⟨x,mem⟩)) b
  · intro i
    rw [turn_mass]
    exact bounds (.inr i) b

end
end TotalColoring.Spread
