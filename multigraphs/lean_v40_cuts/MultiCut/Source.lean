import MultiCut.Restored
import MultiCut.Density

/-! A union of entire paired cores and live singleton vertices
outside the ordinary blocks projects to a test for the extraction.
All its live vertices project to exterior vertices. -/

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

def OriginalDensity (d N : ℕ) (q α : ℝ) : Prop :=
  ∀ U : Finset V, (∀ i, P.opposite i = i → Disjoint U (P.part i)) →
    (∀ i, P.opposite i ≠ i → P.part i ∪ P.part (P.opposite i) ⊆ U ∨
      Disjoint (P.part i ∪ P.part (P.opposite i)) U) →
    U.card ≤ N * d → q * d / 4 ≤ ((U.filter P.exterior).card : ℝ) →
    2 * ((G.inside U).card : ℝ) ≤ (1 - α) * d * U.card

omit [Fintype K] in
theorem recover_set (U : Finset (↥(X))) (away : Disjoint U (O)) :
    ∃ T : Finset V, U = T.map (ι) := by
  refine ⟨univ.filter (fun v => (ι) v ∈ U),subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨v,hv⟩ := outside_ordinaryZone G P x (disjoint_left.mp away hx)
    have eq : x = (ι) v := Subtype.ext hv
    exact mem_map.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,eq ▸ hx⟩,eq.symm⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hv).2

variable {G P Q} (s : ReserveSetting G P Q A B S θ η γ t k)
include s

omit [Fintype K] in
theorem ReserveSetting.test {q α : ℝ} (hd : OriginalDensity G P d N q α)
    (U : Finset (↥(X))) (away : Disjoint U (O))
    (small : U.card ≤ N * d)
    (whole : ∀ i, A i ∪ B i ⊆ U ∨ Disjoint (A i ∪ B i) U)
    (many : q / 4 * d ≤ ((U ∩ S).card : ℝ)) :
    2 * Factor.count (J) (K') U ≤ (1 - α) * d * U.card := by
  obtain ⟨T,rfl⟩ := recover_set G P U away
  have ha (i : I) (hi : P.opposite i = i) : Disjoint T (P.part i) := by
    refine disjoint_left.mpr fun x hx h => ?_
    exact disjoint_left.mp away ((mem_map' (ι)).mpr hx) (original_ordinary G P hi h)
  have hc : T.map (ι) ∩ S ⊆ (T.filter P.exterior).map (ι) := by
    intro x hx
    obtain ⟨m,n⟩ := mem_inter.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp m
    refine mem_map.mpr ⟨v,mem_filter.mpr ⟨hv,?_⟩,rfl⟩
    intro i hi
    by_cases h : P.opposite i = i
    · exact disjoint_left.mp (ha i h) hv hi
    · exact original_live G P s.live_eq h hi n
  have hcard := card_le_card hc
  rw [card_map] at hcard small
  unfold restoredNames
  rw [(restored_copy G P Q).count, card_map]
  apply hd T ha _ small
  · exact le_trans (by linarith : q * d / 4 ≤ ((T.map (ι) ∩ S).card : ℝ))
      (Nat.cast_le.mpr hcard)
  · intro i hi
    obtain ⟨a,eq⟩ := all_orbits G P s.sides s.zones s.live_eq s.nonempty hi
    have wh := whole a
    rw [eq] at wh
    rcases wh with h | h
    · exact .inl fun x hx => (mem_map' (ι)).mp (h ((mem_map' (ι)).mpr hx))
    · exact .inr (disjoint_left.mpr fun x hx ht =>
        disjoint_left.mp h ((mem_map' (ι)).mpr hx) ((mem_map' (ι)).mpr ht))

end
end MultiTotal.Stage
