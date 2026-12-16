import MultiPick.Parity
import MultiMoving.Partners
import MultiTransfer.Discrepancy
import MultiSelected.Inputs
import MultiSelected.Visits

/-! Charges for the second switch at bipartite cores. Each surviving
path pays at most one unit, at its terminal core only. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Oriented TotalColoring.Oriented.System
open scoped Classical
noncomputable section

variable {V E I C J : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {m d : ℕ} {S : Finset V} {T τ δ : ℝ} {X : System C S m T τ}
    {K : Trial V C m → Prop} {H : System.Transfers V C} {A B : I → Finset V}
    {part : J → Finset V}

private theorem terminal_partition (K : Trial V C m → Prop) (Z : Finset V) :
    (∑ c, ((testsAt m c (endsIn Z)).filter K).card) =
      (univ.filter fun p => K p ∧ p.2.2.1 ∈ Z).card := by
  let L := univ.filter fun p => K p ∧ p.2.2.1 ∈ Z
  have eq (c : C) : (testsAt m c (endsIn Z)).filter K = L.filter (fun p => p.1 = c) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hit,kp⟩ := mem_filter.mp hp
      obtain ⟨col,term⟩ := (mem_filter.mp hit).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,kp,term⟩,col⟩
    · intro hp
      obtain ⟨hit,col⟩ := mem_filter.mp hp
      obtain ⟨kp,term⟩ := (mem_filter.mp hit).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,col,term⟩,kp⟩
  simp_rw [eq]
  simpa using sum_card_fiberwise_eq_card_filter L univ (fun p => p.1)

variable [DecidableEq E] [Fintype I] [Fintype E] {G : Graph V E} {Y U : C → Finset E}
    {R : Finset E} {u z γ : ℝ} {μ : ℕ}

local notation "M" => packEdges G R ∅ u (extra A B (remain (actual G R u))) K
local notation "W" => switched G Y (packSites K) (M)

variable (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (pack : X.Pack H K) (agree : ∀ c v, v ∉ H.used c → G.star (Y c) v = G.star (U c) v)
    (zones : Zones A B S)

include spec pack agree zones

theorem PathEstimates.pack_cost (data : SwitchData G Y (packSites K) (M))
    (k : I) (pair : (B k).Nonempty) (c : C) :
    |discrepancy G ((W) c) (A k) (B k) - discrepancy G (Y c) (A k) (B k)| ≤
      (((testsAt m c (endsIn (A k ∪ B k))).filter K).card : ℝ) := by
  rw [discrepancy_signed, discrepancy_signed, spec.pack_delta pack agree data zones
    (sign (A k) (B k)) (fun _ _ _ l => Shortcut.sign_cancel zones l k pair)
    k (fun x => sign_outside _ _ x) c]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s := (testsAt m c (endsIn (A k ∪ B k))).filter K)
    (fun p _ => sign_small (A k) (B k) p.2.2.1)

theorem PathEstimates.pack_discrepancy (data : SwitchData G Y (packSites K) (M))
    (counts : VisitCounts (partSites I part) (coreSites J A B) (coreSize J A B d) δ d K)
    (terminal : ∀ i c, ((testsAt m c (endsIn (A i ∪ B i))).filter K).card ≤
      ⌈width (A i) (B i) / d⌉₊) :
    (∀ i, (B i).Nonempty → ∀ c, |discrepancy G ((W) c) (A i) (B i) - discrepancy G (Y c) (A i) (B i)| ≤
      (⌈width (A i) (B i) / d⌉₊ : ℝ)) ∧
    ∀ i, (B i).Nonempty → (∑ c, |discrepancy G ((W) c) (A i) (B i) - discrepancy G (Y c) (A i) (B i)|) <
      4*δ*width (A i) (B i) := by
  have cost := spec.pack_cost pack agree zones data
  refine ⟨fun i pair c => (cost i pair c).trans (Nat.cast_le.mpr (terminal i c)),?_⟩
  intro i pair
  refine lt_of_le_of_lt (sum_le_sum fun c _ => cost i pair c) ?_
  rw [← Nat.cast_sum, terminal_partition]
  exact counts.total (.inr i)

end
end MultiTotal.Shortcut
