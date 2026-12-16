import MultiMain.Scope
import MultiTotalNext.PadPrune
import MultiTotalNext.PadTests
import MultiStages.LiftNamesFirst

/-! Block identities for the actual padding. The ordinary region also
includes exterior vertices. Each original vertex in a paired part is
excluded from this region, including when its charge vanishes. -/

namespace MultiTotal.Protect

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] (G : Graph V E) (P : Parts I V) {d N : ℕ}

abbrev atBlock (N d : ℕ) := padIndex (G.padEmbed P N d)

theorem block_original (N d : ℕ) {x : V} {i : I} (hx : x ∈ P.part i) :
    atBlock G P N d (.inl x) = some i :=
  padIndex_at (G.padEmbed P N d) (G.padEmbed_sep P N d) i (.inl (.inl ⟨x,hx⟩))

theorem block_iff (N d : ℕ) (x : V) (i : I) :
    atBlock G P N d (.inl x) = some i ↔ x ∈ P.part i := by
  refine ⟨?_,block_original G P N d⟩
  intro h
  unfold atBlock padIndex at h
  split at h
  next b =>
    have eq := Option.some.inj h
    obtain ⟨y,hy⟩ := b.choose_spec
    subst i
    change G.padPut P b.choose y = .inl x at hy
    rcases y with (v | p | c) | z
    · have e : v.val = x := Sum.inl.inj hy
      exact Eq.mp (congrArg (fun z => z ∈ P.part b.choose) e) v.property
    all_goals simp [padPut] at hy
  next => contradiction

theorem block_pad (v : G.PadVertex P N d) (i : I) :
    v ∈ padSet (G.padEmbed P N d) i ↔ atBlock G P N d v = some i := by
  constructor
  · intro h
    obtain ⟨y,_,rfl⟩ := mem_map.mp h
    exact padIndex_at _ (G.padEmbed_sep P N d) _ _
  · intro h
    unfold atBlock padIndex at h
    split at h
    next b =>
      have eq := Option.some.inj h
      subst i
      obtain ⟨y,hy⟩ := b.choose_spec
      exact mem_map.mpr ⟨y,mem_univ _,hy⟩
    next => contradiction

variable [Fintype V] [Fintype I] (Q : G.PadGraphs P N d)

def visible (v : G.PadVertex P N d) :=
  ∀ i, atBlock G P N d v = some i → P.opposite i = i

def regionNeighbors (y : G.PadVertex P N d) :=
  ((G.padHost P Q).view univ).neighborFinset y |>.filter (visible G P)

theorem region_orig (y : G.PadVertex P N d) (x : V) :
    Sum.inl x ∈ regionNeighbors G P Q y ↔
      x ∈ hostNeighbors (G.padHost P Q) Function.Embedding.inl (ordinary P) y := by
  rw [regionNeighbors,mem_filter,SimpleGraph.mem_neighborFinset,mem_hostNeighbors,
    ordinary_iff,and_comm]
  simp only [visible,block_iff]
  rfl

omit [Fintype I] in
theorem pad_orig (i : I) :
    originals Function.Embedding.inl (padSet (G.padEmbed P N d) i) = P.part i := by
  ext x
  simp only [originals,mem_filter,mem_univ,true_and,block_pad]
  exact block_iff G P N d x i

omit [Fintype V] in
theorem together (N d : ℕ) :
    ∀ x ∈ (receivers P d).map (Function.Embedding.inl : V ↪ G.PadVertex P N d),
    ∃ i, ∀ y ∈ (receivers P d).map Function.Embedding.inl,
      atBlock G P N d y = atBlock G P N d x → y ∈ (pieces P d i).map Function.Embedding.inl := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
  refine ⟨i,?_⟩
  intro y hy same
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
  exact mem_map.mpr ⟨v,(block_iff G P N d v i.val).mp
    (same.trans (block_original G P N d hi)),rfl⟩

end
end MultiTotal.Protect
