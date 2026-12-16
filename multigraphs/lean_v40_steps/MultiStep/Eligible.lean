import MultiStep.Stable

/-! Eligibility of the classes supplied before selecting the initial
matchings. Only the initial reserve is used here. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L : ℝ} {F R : Finset (G.padHost P Q).EdgeType}
    {X : Finset (G.PadVertex P N d)} {A B : K → Finset (↥X)} {S : Finset (↥X)}
    {D : (↥X) → ℝ} {e : (↥X) → Option K}

local notation "H" => G.padHost P Q
local notation "H₀" => induced (H) X
local notation "R₀" => narrow (H) X R

theorem eligible {ε : ℝ} (p : ReserveData (H₀) (R₀) D A B S d N γ η u t l)
    (ss : S.map (put X) = live G P N d) (sides : Sides G P X A B)
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (ep : 0 < ε) (room : 4 * η * d / ε ≤ d) (q : ℕ) :
    let m := coreMass (H₀) (R₀) A B u
    let Y := classes G P N d (liftClass (put X) (assign S m ε))
    (∀ i, (Y i).card ≤ d) ∧ (∀ x, (univ.filter fun i => x ∈ Y i).card ≤ d^q) ∧
      (∀ i, ∀ x ∈ Y i, x ∉ (G.pruneLayout pads).short) := by
  let m := coreMass (H₀) (R₀) A B u
  let Y := classes G P N d (liftClass (put X) (assign S m ε))
  have eq (i : K) : Y i = (S.filter fun x => assign S m ε x = some i).map (put X) := by
    rw [map_class, ss]
    rfl
  change (∀ i, (Y i).card ≤ d) ∧ (∀ x, (univ.filter fun i => x ∈ Y i).card ≤ d^q) ∧ _
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [eq, card_map]
    exact Nat.cast_le.mp ((p.class_bound (m := m) (fun _ _ _ => rfl) ep i).trans room)
  · intro x
    have dp : 0 < d := Nat.cast_pos.mp p.scale.dp
    apply le_trans _ (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero q dp.ne'))
    apply card_le_one.mpr
    intro i hi j hj
    have a := (mem_filter.mp (mem_filter.mp hi).2).2
    have b := (mem_filter.mp (mem_filter.mp hj).2).2
    exact Option.some.inj (a.symm.trans b)
  · intro i x hx hs
    change x ∈ Y i at hx
    rw [eq] at hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    have a := (assigned (mem_filter.mp hv).2).2
    have z := short_zero G P Q sides ss pads R u v (mem_filter.mp hv).1 hs i
    exact (lt_irrefl (0:ℝ)) ((ep.trans a).trans_eq z)

end
end MultiTotal.Stage
