import MultiResidual.Allowed

/-! Balancing changes the class of an actual name, but the
union of all actual names is unchanged. -/

namespace MultiTotal.Residual

open Finset Graph TotalColoring.Host Physical Division
open scoped Classical
noncomputable section

variable {X F W I J C : Type} {t p : ℕ} [Fintype F] [Fintype W] [DecidableEq W]
    {B : Graph W F} {P : Plan B J p} {A : Frame P C}
    {L Z : I → Finset W} {M : Fin t → Finset F} {D Y : Fin t → Finset (W × W)}
    {U : Finset F} (h : Restriction.Family A L Z U M D Y) (K : Finset F)

omit [Fintype F] [Fintype W] [DecidableEq W] in
private theorem recover (c : Fin t) (e : ↥(cut M K c)) :
    (source (cut M K) D (emptyPairs W t)
      ⟨⟨c,.inl e⟩,actual_mem _ _ _ c e⟩).2.val = e.val := by
  let a : ↥(surviving M D K) := ⟨⟨c,.inl e⟩,actual_mem _ _ _ c e⟩
  let value (u : Name (cut M K) D (emptyPairs W t)) : F :=
    Sum.elim (fun v => v.val) (fun _ => e.val) u.2
  exact congrArg value (source_spec _ _ _ a).symm

variable [DecidableEq F] (H : Graph X F) (T : Finset X) (E : Type) [DecidableEq E]

theorem old_union (Z₀ : (unionGraph h (kept H T)).Painting (Fin t)) :
    univ.biUnion (Expand.classes (surviving M D (kept H T)) (embed H T E h) Z₀) =
      select H T E (univ.biUnion M) := by
  ext e
  constructor
  · intro he
    obtain ⟨c,_,mem⟩ := mem_biUnion.mp he
    obtain ⟨a,_,rfl⟩ := (Expand.mem_classes _ _ Z₀).mp mem
    let u := source (cut M (kept H T)) D (emptyPairs W t) a
    exact (mem_select H T _ _).mpr (mem_biUnion.mpr
      ⟨u.1,mem_univ _,(mem_cut.mp u.2.property).1⟩)
  · intro he
    obtain ⟨a,ha,rfl⟩ := (selected H T _ _).mp he
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp ha
    let u : ↥(cut M (kept H T) c) := ⟨a.val,mem_cut.mpr ⟨hc,a.property⟩⟩
    let v : ↥(surviving M D (kept H T)) := ⟨⟨c,.inl u⟩,actual_mem _ _ _ c u⟩
    refine mem_biUnion.mpr ⟨Z₀.color v.val,mem_univ _,(Expand.mem_classes _ _ Z₀).mpr
      ⟨v,rfl,?_⟩⟩
    exact congrArg Sum.inl (Subtype.ext (recover (D := D) (kept H T) c u))

end
end MultiTotal.Residual
