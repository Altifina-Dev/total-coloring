import MultiReserve.Load
import MultiReserve.Kept

/-! The retained incidences of an active paired side are precisely
the named boundary incidences counted by the original split. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

def SplitAtPairs (R : Finset (H).EdgeType) (γ : ℝ) : Prop :=
  ∀ i, P.opposite i ≠ i → ∀ x ∈ P.part i,
    |((((H).star R (.inl x)).filter (G.hostReal P Q)).card : ℝ) -
      γ / 4 * (G.star (G.keptEdges P) x).card| ≤ 6

theorem split_preserved {z : ℝ} (split : SplitAtPairs G P Q R γ)
    (first : FirstProperty G P Q F R R' j k z) : SplitAtPairs G P Q R' γ := by
  intro i hi x hx
  have hit : Sum.inl x ∈ padSet (G.padEmbed P N d) i :=
    (block_pad G P _ _).mpr (block_original G P N d hx)
  rw [first.paired i hi _ hit]
  exact split i hi x hx

theorem reserve_side (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (bounds : G.PadBounds P N d) (geom : G.Geometry P N d θ η) (reg : ∀ x, G.deg x = d)
    (split : SplitAtPairs G P Q R γ) {A : Finset (↥(X))} {i : I} (hi : P.opposite i ≠ i)
    (eq : A.map (put (X)) = (P.part i).map Function.Embedding.inl) :
    SideData (H₀) (narrow (H) (X) R) (originalDegree G P N d) A d N γ η := by
  have old (v : ↥(X)) (hv : v ∈ A) : ∃ x ∈ P.part i, v.val = .inl x := by
    have mem : v.val ∈ (P.part i).map Function.Embedding.inl := eq ▸ mem_map.mpr ⟨v,hv,rfl⟩
    obtain ⟨x,hx,h⟩ := mem_map.mp mem
    exact ⟨x,hx,h.symm⟩
  refine ⟨?_,?_,?_,?_⟩
  · have c := congrArg Finset.card eq
    rw [card_map,card_map] at c
    rw [c]
    exact_mod_cast bounds.size i
  · intro v hv
    obtain ⟨x,hx,a⟩ := old v hv
    rw [paired_narrow_card G P Q pads R hi hx a, originalDegree, a]
    exact split i hi x hx
  · intro v hv
    obtain ⟨x,hx,a⟩ := old v hv
    rw [originalDegree, a]
    change ((G.star (G.keptEdges P) x).card : ℝ) ≤ _
    linarith only [G.kept_cap P reg bounds hx]
  · rw [side_load G P A i eq, partLoad, Nat.cast_sum]
    exact geom.paired i hi

theorem reserve_pair (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (bounds : G.PadBounds P N d) (geom : G.Geometry P N d θ η) (reg : ∀ x, G.deg x = d)
    (dp : 0 < (d : ℝ)) (split : SplitAtPairs G P Q R γ)
    {A B : Finset (↥(X))} {i : I} (hi : P.opposite i ≠ i)
    (size : 0.49 * (d : ℝ) ≤ Walk.width (P.part i) (P.part (P.opposite i)))
    (ha : A.map (put (X)) = (P.part i).map Function.Embedding.inl)
    (hb : B.map (put (X)) = (P.part (P.opposite i)).map Function.Embedding.inl) :
    PairData (H₀) (narrow (H) (X) R) (originalDegree G P N d) A B d N γ η := by
  have other : P.opposite (P.opposite i) ≠ P.opposite i := by
    rw [P.inv]
    exact Ne.symm hi
  have ca := congrArg Finset.card ha
  have cb := congrArg Finset.card hb
  simp only [card_map] at ca cb
  refine ⟨reserve_side G P Q pads bounds geom reg split hi ha,
    reserve_side G P Q pads bounds geom reg split other hb, ?_, ?_, ?_⟩
  · rw [Walk.width,ca,cb]
    exact size
  · rw [ca,cb]
    exact paired_small G P reg geom dp hi
  · rw [side_load G P _ _ ha, side_load G P _ _ hb, ca, cb]
    exact paired_diff G P reg hi

end
end MultiTotal.Stage
