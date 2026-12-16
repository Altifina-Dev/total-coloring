import MultiRecolor.Old
import MultiRecolor.New

/-!
A live vertex on a selected path is missed after switching exactly at
a real end. Every internal live vertex has a jump with a reserve name,
since the only unnamed jumps cross a pair of core sides.
-/

namespace MultiTotal.Walk

open Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [Fintype C] [DecidableEq C] {G : Graph V E} {R F : Finset E}
    {A B : I → Finset V} {U Y : C → Finset E} {S : Finset V}
    {d n m : ℕ} {u κ g z γ T τ : ℝ} {K : Trial V C m → Prop}
    {X : System C S m T τ} {H : System.Transfers V C}
    {x : Index (misses G U S) → Pick V n}
    (spec : PathEstimates G U R F A B S u z γ d X)
    (swaps : Swaps G R F U S A B u x Y d κ g)
    (pack : X.Pack H K) (usedEq : H.used = used x)
    (ins : H.inserted = insertPairs G R F u (short A B (remain (actual G R u))) x)

include spec pack

theorem PathEstimates.pack_shortcut {p : Trial V C m} (hp : K p) {v w : V}
    (jump : Jump p v w) (none_eq : pick G R F u (short A B (remain (actual G R u))) v w = none) :
    ∃ i, (v ∈ A i ∧ w ∈ B i) ∨ (v ∈ B i ∧ w ∈ A i) := by
  have name := spec.names.jump_name p.1 v w (by
    obtain ⟨i,pair⟩ := jump
    have pos := X.jump_positive (pack.allowed p hp).2 i
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact pos
    · exact pos.trans_eq ((X.kernels p.1).reduced.flip _ _))
  change pick G R F u (X.K p.1) v w = none at none_eq
  rw [none_eq] at name
  exact name

theorem PathEstimates.pack_live_miss (zones : Zones A B S) {p : Trial V C m}
    (hp : K p) {v : V} (hx : v ∈ visits p) (live : v ∈ S) :
    ¬(G.star (packEdges G R F u (short A B (remain (actual G R u))) K p.1) v).Nonempty ↔
      RealEnd S p v := by
  rw [packEdges_hit G R F u _ pack hp hx]
  have jump := X.jump_iff (pack.allowed p hp).2 v
  constructor
  · intro miss
    refine ⟨live,?_⟩
    by_contra! h
    obtain ⟨w,j⟩ := jump.mpr ⟨hx,h.1,h.2⟩
    refine miss ⟨w,j,?_⟩
    intro none_eq
    obtain ⟨i,cross⟩ := spec.pack_shortcut pack hp j none_eq
    exact zones.out v live i (mem_union.mpr (cross.imp And.left And.left))
  · rintro ⟨_,endpt⟩ ⟨w,j,_⟩
    have mid := jump.mp ⟨w,j⟩
    exact endpt.elim mid.2.1 mid.2.2

include swaps usedEq ins

theorem PathEstimates.pack_misses (zones : Zones A B S) (c : C) (v : V) (live : v ∈ S) :
    ¬(G.star (switched G Y (packSites K)
      (packEdges G R F u (short A B (remain (actual G R u))) K) c) v).Nonempty ↔
      predicted S (fun j y => y ∈ ends S x j) K c v := by
  have sd := spec.packSwitch pack swaps ins (spec.pack_closed swaps pack usedEq)
  constructor
  · intro miss
    by_cases hv : v ∈ packSites K c
    · rw [sd.inside hv] at miss
      obtain ⟨p,hp,rfl,hx⟩ := mem_packSites.mp hv
      exact .inr ⟨p,hp,rfl,(spec.pack_live_miss pack zones hp hx live).mp miss⟩
    rw [sd.outside hv] at miss
    exact .inl ((swaps.missed c v live).mp miss)
  · rintro (old | ⟨p,hp,rfl,hend⟩)
    · have free := (swaps.missed c v live).mpr old
      have out : v ∉ packSites K c :=
        fun hv => free (spec.pack_occupied swaps pack usedEq zones c v hv live)
      rw [sd.outside out]
      exact free
    · have both := X.ends_visit (pack.allowed p hp).2
      have hit : v ∈ visits p := by
        rcases hend.2 with rfl | rfl
        · exact both.1
        · exact both.2
      have hv : v ∈ packSites K p.1 := mem_packSites.mpr ⟨p,hp,rfl,hit⟩
      rw [sd.inside hv]
      exact (spec.pack_live_miss pack zones hp hit live).mpr hend

end
end MultiTotal.Walk
