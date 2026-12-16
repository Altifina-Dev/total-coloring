import MultiRecolor.Old
import MultiSelected.Inputs
import MultiSelected.Visits

/-! Discrepancy on an opposite pair after the second switch.
A retained path starts live, so only its terminal vertex contributes.
The color classes partition the set of retained paths ending in the pair. -/

namespace MultiTotal.Walk

open Finset TotalColoring.Oriented TotalColoring.Oriented.System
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

variable [DecidableEq E] {G : Graph V E} {Y added : C → Finset E}
    (data : SwitchData G Y (packSites K) added) (pack : X.Pack H K) (zones : Zones A B S)
    (old : ∀ k c, (∑ v ∈ packSites K c,
      if ¬(G.star (Y c) v).Nonempty then sign (A k) (B k) v else 0) = 0)
    (fresh : ∀ k p, K p → (∑ v ∈ visits p,
      if ¬(G.star (added p.1) v).Nonempty then sign (A k) (B k) v else 0) =
        sign (A k) (B k) p.2.1 + sign (A k) (B k) p.2.2.1)

local notation "W" => switched G Y (packSites K) added

include data pack zones old fresh

theorem SwitchData.pack_change (k : I) (c : C) :
    discrepancy G ((W) c) (A k) (B k) - discrepancy G (Y c) (A k) (B k) =
      ∑ p ∈ (testsAt m c (endsIn (A k ∪ B k))).filter K, sign (A k) (B k) p.2.2.1 := by
  let f (v : V) := if ¬(G.star ((W) c) v).Nonempty then sign (A k) (B k) v else 0
  let g (v : V) := if ¬(G.star (Y c) v).Nonempty then sign (A k) (B k) v else 0
  let L := univ.filter (fun p => K p ∧ p.1 = c)
  rw [discrepancy_signed, discrepancy_signed, ← sum_sub_distrib]
  calc
    _ = ∑ v ∈ packSites K c, (f v - g v) := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro v _ out
      simp only [f,g,data.outside out,sub_self]
    _ = ∑ v ∈ packSites K c, f v := by
      rw [sum_sub_distrib, show ∑ v ∈ packSites K c, g v = 0 from old k c, sub_zero]
    _ = ∑ p ∈ L, sign (A k) (B k) p.2.2.1 := by
      rw [packSites_sum pack]
      refine sum_congr rfl ?_
      intro p hp
      obtain ⟨kp,col⟩ := (mem_filter.mp hp).2
      have live : p.2.1 ∈ S := by
        have pos := (pack.allowed p kp).2
        unfold TotalColoring.Oriented.full at pos
        split at pos
        next kept => exact kept.1
        next => exact (lt_irrefl _ pos).elim
      have value := fresh k p kp
      rw [col, sign_outside _ _ _ (zones.out _ live k), zero_add] at value
      refine Eq.trans (sum_congr rfl ?_) value
      intro v hv
      unfold f
      rw [data.inside (mem_packSites.mpr ⟨p,kp,col,hv⟩)]
    _ = _ := by
      symm
      refine sum_subset ?_ ?_
      · intro p hp
        obtain ⟨test,kp⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_univ _,kp,(mem_filter.mp test).2.1⟩
      intro p hp out
      obtain ⟨kp,col⟩ := (mem_filter.mp hp).2
      exact sign_outside _ _ _ (fun hit =>
        out (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,col,hit⟩,kp⟩))

theorem SwitchData.pack_cost (k : I) (c : C) :
    |discrepancy G ((W) c) (A k) (B k) - discrepancy G (Y c) (A k) (B k)| ≤
      (((testsAt m c (endsIn (A k ∪ B k))).filter K).card : ℝ) := by
  rw [data.pack_change pack zones old fresh k c]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s := (testsAt m c (endsIn (A k ∪ B k))).filter K)
    (fun p _ => sign_small (A k) (B k) p.2.2.1)

theorem SwitchData.pack_discrepancy
    (counts : VisitCounts (partSites I part) (coreSites J A B) (coreSize J A B d) δ d K)
    (terminal : ∀ i c, ((testsAt m c (endsIn (A i ∪ B i))).filter K).card ≤
      ⌈width (A i) (B i) / d⌉₊) :
    (∀ i c, |discrepancy G ((W) c) (A i) (B i) - discrepancy G (Y c) (A i) (B i)| ≤
      (⌈width (A i) (B i) / d⌉₊ : ℝ)) ∧
    ∀ i, (∑ c, |discrepancy G ((W) c) (A i) (B i) - discrepancy G (Y c) (A i) (B i)|) <
      4*δ*width (A i) (B i) := by
  have cost := data.pack_cost pack zones old fresh
  refine ⟨fun i c => (cost i c).trans (Nat.cast_le.mpr (terminal i c)),?_⟩
  intro i
  refine lt_of_le_of_lt (sum_le_sum fun c _ => cost i c) ?_
  rw [← Nat.cast_sum, terminal_partition]
  exact counts.total (.inr i)

end
end MultiTotal.Walk
