import MultiPhysical.Start

/-! The selected reserve injects into the padded host, preserving
its multiplicity bound. At each live vertex all incident reserve
names survive and project to the same star. -/

namespace MultiTotal.Rows

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

private theorem bundle_mem {X F : Type} [Fintype F] (D : Graph X F) (x y : X) (e : F) :
    e ∈ D.bundle x y ↔ x ≠ y ∧ D.Inc x e ∧ D.Inc y e := by
  rw [Graph.bundle,mem_filter,and_iff_right (mem_univ _)]

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E]
    {d N μ p k j : ℕ} {θ z : ℝ} (C : Grouping P J) (G : Graph V E)
    (Q : G.PadGraphs C.pads N d)

local notation "T" => vertices C G N d
local notation "H" => expanded C G Q
local notation "R₀" => reserved C G Q

theorem degree (reg : ∀ x, (G.padHost C.pads Q).deg x = d)
    (O : Finset ↥(G.activePad P C.K C.opp Q)) (x : ↥T) :
    ((H).star (R₀ O) x).card ≤ d := by
  rw [star_card G (activeGraph C G Q) T (orig C G N d)]
  refine le_trans ?_ (reg x.val).le
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro e he
  exact (G.padHost C.pads Q).mem_star.mpr
    ⟨mem_univ _,((activeGraph C G Q).mem_star.mp he).2⟩

theorem bundle [DecidableEq E] [DecidableEq (G.padHost C.pads Q).EdgeType]
    (hm : (G.padHost C.pads Q).mu ≤ μ) (O : Finset ↥(G.activePad P C.K C.opp Q))
    (x y : ↥T) : (R₀ O ∩ (H).bundle x y).card ≤ μ := by
  let U := (univ : Finset ↥(ground C G Q)).filter fun a =>
    a.val.val ∈ (G.padHost C.pads Q).bundle x.val y.val
  have sub : R₀ O ∩ (H).bundle x y ⊆ U.map Function.Embedding.inl := by
    intro e he
    obtain ⟨mem,hit⟩ := mem_inter.mp he
    obtain ⟨a,_,rfl⟩ := (selected (activeGraph C G Q) T O e).mp mem
    obtain ⟨ne,left,right⟩ := (bundle_mem _ _ _ _).mp hit
    exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,(bundle_mem _ _ _ _).mpr
      ⟨fun eq => ne (Subtype.ext eq),
        left.imp (congrArg Subtype.val) (congrArg Subtype.val),
        right.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩⟩,rfl⟩
  refine (card_le_card sub).trans ?_
  rw [card_map]
  refine le_trans ?_ (((G.padHost C.pads Q).bundle_le x.val y.val).trans hm)
  exact card_le_card_of_injOn (fun a : ↥(ground C G Q) => a.val.val)
    (fun _ ha => (mem_filter.mp ha).2) (fun _ _ _ _ eq => Subtype.ext (Subtype.ext eq))

variable {C G} [DecidableEq V] (B : Packing C G μ d θ) (Q : G.PadGraphs C.pads N d)

theorem star_live (reg : ∀ x, (G.padHost C.pads Q).deg x = d)
    (O : Finset ↥(G.activePad P C.K C.opp Q))
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (x : ↥T) (hx : x ∈ live C G N d) :
    ((expanded C G Q).star (reserved C G Q O) x).card =
      (((C.support G Q reg).graph B).star O (B.project x.val)).card := by
  rw [star_card G (activeGraph C G Q) T (orig C G N d)]
  apply congrArg Finset.card
  ext e
  rw [Graph.mem_star,Graph.mem_star,mem_keepSet]
  have off := ((mem_live C G N d x).mp hx).2
  constructor
  · rintro ⟨⟨he,_⟩,inc⟩
    exact ⟨he,inc.imp (congrArg B.project) (congrArg B.project)⟩
  · rintro ⟨he,inc⟩
    have raw : (activeGraph C G Q).Inc x.val e := inc.imp (B.isolated off _) (B.isolated off _)
    exact ⟨⟨he,stays Q pads x hx e raw⟩,raw⟩

variable {B Q} [Fintype J] {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}

theorem regular (h : Entry.Reserved R.frame O k N j z)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (x : ↥T) (hx : x ∈ live C G N d) :
    ((expanded C G Q).star (reserved C G Q O) x).card = k ∨
      ((expanded C G Q).star (reserved C G Q O) x).card = k-1 := by
  rw [star_live B Q reg O pads x hx]
  apply h.regular
  simpa only [Setup.regularSet,mem_union] using
    (R.regular_iff _).mpr (Physical.regular B N x hx)

end
end MultiTotal.Rows
