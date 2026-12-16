import MultiCut.Pad
import MultiCut.Orbit

/-! Edges restored from the original graph stay within an ordinary
block or one entire paired core. Away from the ordinary region
the restored graph has the original constant degree. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {ε : ℝ}

local notation "R₀" => narrow (H) (X) R
local notation "R₁" => narrow (H) (X) R'
local notation "M₀" => coreMass (H₀) (R₀) A B (k:ℝ)
local notation "Q₁" => Walk.step A B (actual (H₀) (R₁) (k:ℝ))
local notation "E₀" => assign S (M₀) ε

local notation "ι" => original G P N d
local notation "O" => ordinaryZone G P N d
local notation "J" => ambient G P Q
local notation "H'" => fromActive G P Q univ
local notation "K'" => restoredNames G P Q
local notation "W" => fromActive G P Q (R₁)
local notation "Z" => fromActive G P Q (virtualNames G P Q)

omit [Fintype K] in
theorem original_ordinary {x : V} {i : I} (hi : P.opposite i = i)
    (hx : x ∈ P.part i) : (ι) x ∈ (O) :=
  (mem_ordinaryZone G P _).mpr ⟨i,hi,(block_pad G P _ _).mpr (block_original G P N d hx)⟩

variable {G P Q} (s : ReserveSetting G P Q A B S θ η γ t k)
include s

omit [Fintype K] in
theorem ReserveSetting.restored (e : (J).EdgeType) (m : e ∈ (K')) (n : e ∉ (H')) :
    ((J).a e ∈ (O) ∧ (J).b e ∈ (O)) ∨
    ∃ i, (J).a e ∈ A i ∪ B i ∧ (J).b e ∈ A i ∪ B i := by
  obtain ⟨a,rfl,i,ha⟩ := missing_name G P Q m n
  by_cases hi : P.opposite i = i
  · rw [G.retained_ordinary P i hi] at ha
    obtain ⟨_,l,r⟩ := mem_filter.mp ha
    exact .inl ⟨original_ordinary G P hi l, original_ordinary G P hi r⟩
  · obtain ⟨b,hb⟩ := all_orbits G P s.sides s.zones s.live_eq s.nonempty hi
    refine .inr ⟨b,?_⟩
    rw [hb]
    exact ⟨mem_map.mpr ⟨G.a a,mem_union.mpr (G.retained_at P (.inl rfl) ha),rfl⟩,
      mem_map.mpr ⟨G.b a,mem_union.mpr (G.retained_at P (.inr rfl) ha),rfl⟩⟩

omit [Fintype K] in
theorem ReserveSetting.restored_reg (x : ↥(X)) (hx : x ∉ (O)) :
    ((J).star (K') x).card = d := by
  obtain ⟨v,hv⟩ := outside_ordinaryZone G P x hx
  have eq : x = (ι) v := Subtype.ext hv
  rw [eq]
  exact ((restored_copy G P Q).degree v).trans (s.reg v)

end
end MultiTotal.Stage
