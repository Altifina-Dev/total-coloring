import MultiPick.New
import MultiPick.Old

/-! After the packed switches, the new live misses are exactly
the previously missed live vertices and the selected real ends.
Every internal live vertex receives a named reserve edge. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [Fintype C] [DecidableEq C] {G : Graph V E} {R : Finset E}
    {A B : I → Finset V} {U Y : C → Finset E} {S : Finset V}
    {d n m μ : ℕ} {u κ g z γ T τ : ℝ} {K : Trial V C m → Prop}
    {X : System C S m T τ} {H : System.Transfers V C}
    {x : Index (misses G U S) → Pick V n}
    (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (swaps : Shortcut.Swaps G R U S A B u x Y d κ g)
    (pack : X.Pack H K) (usedEq : H.used = used x)
    (ins : H.inserted = insertPairs G R ∅ u (extra A B (remain (actual G R u))) x)

local notation "L" => extra A B (remain (actual G R u))

include spec pack

theorem PathEstimates.pack_shortcut {p : Trial V C m} (hp : K p) {v w : V}
    (jump : Jump p v w) (none_eq : pick G R ∅ u (L) v w = none) :
    ∃ i, Link A B i v w := by
  have name := spec.names.jump_name p.1 v w (by
    obtain ⟨i,pair⟩ := jump
    have pos := X.jump_positive (pack.allowed p hp).2 i
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact pos
    · exact pos.trans_eq ((X.kernels p.1).reduced.flip _ _))
  rw [(spec.names.2.2 p.1).2.2.1,none_eq] at name
  exact name

theorem PathEstimates.pack_live_miss (zones : Walk.Zones A B S) {p : Trial V C m}
    (hp : K p) {v : V} (hx : v ∈ visits p) (live : v ∈ S) :
    ¬(G.star (packEdges G R ∅ u (L) K p.1) v).Nonempty ↔ RealEnd S p v := by
  rw [packEdges_hit G R ∅ u _ pack hp hx]
  have jump := X.jump_iff (pack.allowed p hp).2 v
  constructor
  · intro miss
    refine ⟨live,?_⟩
    by_contra! h
    obtain ⟨w,j⟩ := jump.mpr ⟨hx,h.1,h.2⟩
    refine miss ⟨w,j,?_⟩
    intro none_eq
    obtain ⟨i,link⟩ := spec.pack_shortcut pack hp j none_eq
    exact zones.out v live i link.start
  · rintro ⟨_,endpt⟩ ⟨w,j,_⟩
    have mid := jump.mp ⟨w,j⟩
    exact endpt.elim mid.2.1 mid.2.2

include swaps usedEq ins

theorem PathEstimates.pack_misses (zones : Walk.Zones A B S) (c : C) (v : V) (live : v ∈ S) :
    ¬(G.star (switched G Y (packSites K)
      (packEdges G R ∅ u (L) K) c) v).Nonempty ↔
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
end MultiTotal.Shortcut
