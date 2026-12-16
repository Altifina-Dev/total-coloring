import MultiStep.Zones
import MultiMain.SharpPadded
import MultiMain.FirstProperty

/-!
## Reserve stars at original vertices of paired parts

At these vertices the port matching has no incidence, and a virtual
edge runs to a deleted vertex of the opposite padding side. Thus the
active star keeps exactly the original names. The exchanges leave
this star unchanged.
-/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk
open scoped Classical
noncomputable section

private theorem left_iff {X Y : Type} (e : X ⊕ Y) : e.isLeft ↔ ¬ e.isRight := by
  cases e <;> simp

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {N d : ℕ} (Q : G.PadGraphs P N d)

local notation "H" => G.padHost P Q
local notation "L" => active G P N d

theorem paired_active (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    {i : I} (hi : P.opposite i ≠ i) {x : V} (hx : x ∈ P.part i)
    {e : (H).EdgeType} (inc : (H).Inc (.inl x) e) :
    e ∈ (H).inside (L) ↔ G.hostReal P Q e := by
  let C := (univ : Finset (H).EdgeType)
  let J : SimpleGraph (G.PadVertex P N d) := ⊥
  let t : ↥C := ⟨e, mem_univ _⟩
  have paired := keep_paired G P Q C J pads (fun _ _ h => False.elim h) hi hx
    (e := .inl t) inc
  have eq := Finset.ext_iff.mp (G.hostReal_complement P Q x C) e
  have hit : e ∈ (H).star C (.inl x) := (H).mem_star.mpr ⟨t.property, inc⟩
  simp only [mem_filter, hit, true_and] at eq
  have old : e.isLeft ↔ G.hostReal P Q e := by rw [left_iff, ← eq, not_not]
  simp only [Graph.inside, mem_filter, mem_univ, true_and, mem_active]
  refine paired.trans ((base_mem G P Q C J).trans (Iff.trans ?_ old))
  constructor
  · rintro ⟨u, h, left⟩
    have same : t = u := Sum.inl.inj h
    exact (show t.val.isLeft from same.symm ▸ left)
  · exact fun h => ⟨t, rfl, h⟩

variable [DecidableEq (G.padHost P Q).EdgeType]

theorem paired_narrow_map (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (R : Finset (H).EdgeType) {i : I} (hi : P.opposite i ≠ i) {x : V} (hx : x ∈ P.part i)
    {v : ↥(L)} (hv : v.val = .inl x) :
    ((induced (H) (L)).star (narrow (H) (L) R) v).map
      (Function.Embedding.subtype (fun e => e ∈ (H).inside (L))) =
    ((H).star R (.inl x)).filter (G.hostReal P Q) := by
  rw [narrow_star_set, hv, map_narrow]
  ext e
  rw [mem_inter, mem_filter]
  exact and_congr_right fun he => paired_active G P Q pads hi hx ((H).mem_star.mp he).2

theorem paired_narrow_card (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (R : Finset (H).EdgeType) {i : I} (hi : P.opposite i ≠ i) {x : V} (hx : x ∈ P.part i)
    {v : ↥(L)} (hv : v.val = .inl x) :
    ((induced (H) (L)).star (narrow (H) (L) R) v).card =
      (((H).star R (.inl x)).filter (G.hostReal P Q)).card := by
  rw [← paired_narrow_map G P Q pads R hi hx hv, card_map]

variable {R R' : Finset (G.padHost P Q).EdgeType} {F : Finset E} {j k : ℕ} {z : ℝ}

theorem paired_narrow_eq (first : FirstProperty G P Q F R R' j k z)
    {i : I} (hi : P.opposite i ≠ i) {x : V} (hx : x ∈ P.part i) {v : ↥(L)}
    (hv : v.val = .inl x) :
    (induced (H) (L)).star (narrow (H) (L) R') v =
      (induced (H) (L)).star (narrow (H) (L) R) v := by
  have hit : Sum.inl x ∈ padSet (G.padEmbed P N d) i :=
    (block_pad G P _ _).mpr (block_original G P N d hx)
  rw [narrow_star_set, narrow_star_set, hv, first.paired i hi _ hit]

theorem paired_narrow_final (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (first : FirstProperty G P Q F R R' j k z)
    {i : I} (hi : P.opposite i ≠ i) {x : V} (hx : x ∈ P.part i) {v : ↥(L)}
    (hv : v.val = .inl x) :
    ((induced (H) (L)).star (narrow (H) (L) R') v).card =
      (((H).star R (.inl x)).filter (G.hostReal P Q)).card := by
  rw [paired_narrow_eq G P Q first hi hx hv, paired_narrow_card G P Q pads R hi hx hv]

end
end MultiTotal.Stage
