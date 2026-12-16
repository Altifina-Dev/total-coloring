import MultiStep.Induce
import MultiStep.LiftTest
import MultiStep.Route

/-! The matching tests use the padded vertex type. The path allocation
uses only active vertices. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    [Fintype E] [DecidableEq E] (G : Graph V E) (L : Finset V)

def put (L : Finset V) : (↥L) ↪ V := Function.Embedding.subtype (fun x => x ∈ L)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem put_apply (x : L) : put L x = x.val := rfl

variable {U R : Finset E} {W : Finset V} {S : Finset (↥L)} {A B : I → Finset (↥L)}
    {u b : ℝ}

omit [Fintype V] [DecidableEq V] in
theorem narrow_few (sub : U ⊆ G.inside L) (live : S.map (put L) = W)
    (few : ∀ x, ∃ Z : Finset V, (Z.card : ℝ) ≤ b ∧
      ∀ y, ¬ matchGood G U W y → y ∉ Z → actual G R u x y = 0)
    (x : L) :
    ∃ Z : Finset (↥L), (Z.card : ℝ) ≤ b ∧ ∀ y,
      ¬ matchGood (induced G L) (narrow G L U) S y → y ∉ Z →
      actual (induced G L) (narrow G L R) u x y = 0 := by
  obtain ⟨Z,sz,h⟩ := few x.val
  let T := univ.filter (fun y : L => y.val ∈ Z)
  have ss : T.map (put L) ⊆ Z := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
    exact (mem_filter.mp hy).2
  refine ⟨T, le_trans ?_ sz, ?_⟩
  · have c := card_le_card ss
    rw [card_map] at c
    exact Nat.cast_le.mpr c
  · intro y bad out
    rw [narrow_actual]
    refine h y.val (fun yes => bad fun hy => (narrow_some G L sub y).mpr (yes ?_)) ?_
    · rw [← live]
      exact mem_map.mpr ⟨y,hy,rfl⟩
    · exact fun hz => out (mem_filter.mpr ⟨mem_univ _,hz⟩)

omit [Fintype V] in
theorem jump_live (zones : Zones A B S) (live : S.map (put L) = W)
    (away : ∀ x ∉ L, ∀ y ∈ W, actual G R u x y = 0)
    (x y : V) (hy : y ∈ W) :
    liftKernel (put L) (step A B (actual (induced G L) (narrow G L R) u)) x y =
      actual G R u x y := by
  by_cases hx : x ∈ L
  · obtain ⟨v,hv,rfl⟩ := mem_map.mp (live.symm ▸ hy : y ∈ S.map (put L))
    let i : L := ⟨x,hx⟩
    change liftKernel (put L) _ (put L i) _ = _
    rw [liftKernel_apply, step, Matrix.add_apply, narrow_actual]
    have zero := short_outside A B (remain (actual (induced G L) (narrow G L R) u))
      (zones.out v hv) i
    have sym := congrArg (fun M : Matrix (↥L) (↥L) ℝ => M v i)
      (short_sym A B (remain (actual (induced G L) (narrow G L R) u)))
    rw [Matrix.transpose_apply] at sym
    rw [sym, zero, add_zero]
    all_goals rfl
  · have no : x ∉ Set.range (put L) := by
      rintro ⟨i,rfl⟩
      exact hx i.property
    rw [liftKernel_zero_left _ _ no, away x hx y hy]

end
end MultiTotal.Walk
