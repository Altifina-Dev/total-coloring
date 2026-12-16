import MultiMain.ProjectPairs
import MultiMain.ProjectSums
import MultiMain.ProjectLoad
import MultiMain.CrossMiss
import MultiMain.OneStage

/-! Join the actual matchings selected at this stage to the projected
later colors. The allowance for dropped joins is precisely the
unpaired deficit, and every new pair avoids the forbidden graph. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Split TotalColoring.Restore
open TotalColoring.Round TotalColoring.Stages
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {F : SimpleGraph V} {T : Finset (Finset V)} {L Z : I → Finset V}
    {a : I → ℝ} {D K : Finset E} {J : SimpleGraph V} [DecidableRel J.Adj] {q : V → ℕ}
    {d N r s j n t : ℕ} [NeZero d] {γ : ℝ} {Q : V → Finset E} {M : Fin (2^j) → Finset E}
    {U : Fin s → SimpleGraph (Copies d × V)} {b : Copies d × V → ℕ}

theorem Step.combine (step : Step G D F T L Z a d N j t γ M Q K J q)
    (reg : ∀ x, (G.star univ x).card = t) (td : t ≤ d)
    (dis : ∀ k, Disjoint (L k) (Z k)) (sub : G.view univ ≤ F)
    (later : Projected (successor G (erasedSet (univ \ univ.biUnion M) Q) K (simpleNames J) q d)
      (clone (Copies d) F ⊔ (successor G (erasedSet (univ \ univ.biUnion M) Q) K (simpleNames J) q d).view univ)
      (layers (Copies d) T) (parts (Copies d) L) (parts (Copies d) Z) (fun z => a z.2)
      U b d N n γ) (i : Copies d) :
    ∃ (M' : Fin (2^j+s) → SimpleGraph V) (b' : V → ℕ),
      Projected G F T L Z a M' b' d N (n+1) γ := by
  let C := erasedSet (univ \ univ.biUnion M) Q
  let W := repaired G C K (simpleNames J)
  let H := W.restored (d := d) q
  let first := fun k => G.view (M k)
  let out := joined i first U
  have eq := step.erase.degrees (step.pick.degrees le_rfl reg)
  have low (x) : q x ≤ d := (Nat.le_add_left _ _).trans
    ((step.exchange.degree eq x).le.trans ((Nat.sub_le _ _).trans td))
  have crossCap := crossing_capacity W later
  have crossing : ∀ k x y, (U k).Adj x y → x.1 ≠ y.1 → (H.view univ).Adj x y :=
    fun _ x y h ne => bundle_edge _ _ ((times_pos h).trans_le (crossCap x y ne))
  have once : ∀ x y, x.1 ≠ y.1 → times U x y ≤ 1 :=
    fun x y ne => (crossCap x y ne).trans (external_capacity W q x y ne)
  let b' (x : V) := b (i,x) + (requests (restrict i ∘ U) x - requests U (i,x))
  have upper (x) : b' x ≤ b (i,x) + q x := by
    have le := Stage.restrict_requests_le i U (H.view univ) crossing once x
    have bound := join_bound W q low i x
    change ((H.view univ).neighborFinset (i,x) |>.filter fun z => i ≠ z.1).card ≤ q x at bound
    unfold b'
    omega
  have net (x) : (requests out x : ℝ) - b' x =
      Round.missed G M x + ((requests U (i,x) : ℝ) - b (i,x)) := by
    unfold out first b'
    rw [requests_joined, requests_view, Nat.cast_add, Nat.cast_add,
      Nat.cast_sub (requests_le_restrict i U x)]
    ring
  have test (S) (hs : S ∈ T) :
      (∑ x ∈ S, (q x:ℝ)) ≤ pointRate d N (2^j) γ * S.card + err d :=
    (sum_le_sum (fun x _ => Nat.cast_le.mpr ((step.extra x).trans
      (card_le_card sdiff_subset)))).trans (step.incoming_bound S hs)
  have pad (k) : (∑ x ∈ L k ∪ Z k, (q x:ℝ)) ≤ sideError d N (2^j) (a k) γ :=
    (both_sides (dis k) (step.sides k).1 (step.sides k).2).trans_le (step.imbalance k)
  obtain ⟨near,test',block⟩ := projected_sums step.pick later i out b' upper net test pad
  refine ⟨out,b',?_,project_pairs step.pick sub (C := C) sdiff_subset step.safe later i,
    ?_,?_,near,test',block⟩
  · intro k
    rcases joined_mem i first U k with ⟨z,h⟩ | ⟨z,h⟩
    · rw [show out k = first z from h]
      exact G.view_thin (step.pick.good z).2
    · rw [show out k = restrict i (U z) from h]
      exact restrict_thin i (U z) (later.thin z)
  · have cost := step.exchange.cost (NeZero.pos d) step.erase.bound
    refine projected_load U later.load i out ?_ (added_cost G C K J q low cost)
    rintro x y ⟨k,adj⟩
    rcases joined_mem i first U k with ⟨z,h⟩ | ⟨z,h⟩
    · rw [show out k = first z from h] at adj
      exact Or.inl (G.view_mono (subset_univ _) adj)
    · rw [show out k = restrict i (U z) from h] at adj
      exact Or.inr ⟨z,adj⟩
  · intro x
    unfold out b'
    rw [requests_joined]
    have := later.paid (i,x)
    have := requests_le_restrict i U x
    omega

end
end MultiTotal.Stage
