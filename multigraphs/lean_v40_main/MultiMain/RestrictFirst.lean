import MultiMain.ProjectPairs
import MultiMain.CrossMiss

/-!
## Returning to the original vertex set after restoration

Restriction preserves the capacity for each pair and can only decrease
the number of new neighbors. At a vertex, the additional misses count
colors using one of its joining edges to other copies.
-/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Split TotalColoring.Restore
open TotalColoring.Round TotalColoring.Stages
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] {d N r n : ℕ}

private theorem present (G : Graph V E) {x y : V} (h : (G.view univ).Adj x y) :
    0 < (G.bundle x y).card := by
  obtain ⟨e, he, hj⟩ := h
  refine card_pos.mpr ⟨e, mem_filter.mpr ⟨he, ?_⟩⟩
  have ne := G.ne e
  unfold Joins at hj
  unfold Inc
  grind

variable [Fintype V] [DecidableEq V] [NeZero d] (G : Graph V E)
    {F : SimpleGraph V} {T : Finset (Finset V)} {L Z : I → Finset V}
    {a : I → ℝ} {M : Fin r → SimpleGraph (Copies d × V)} {b : Copies d × V → ℕ}
    {γ : ℝ} {q : V → ℕ}

private theorem restored_load (q : V → ℕ) (i : Copies d) (x : V) :
    added (G.view univ) (restrict i ∘ M) x ≤
      added ((G.restored (d := d) q).view univ) M (i,x) := by
  let H := G.restored (d := d) q
  unfold added excess
  apply card_le_card_of_injOn (Prod.mk i)
  · intro y hy
    obtain ⟨edge, extra⟩ := mem_sdiff.mp hy
    obtain ⟨j, h⟩ := ((selected (restrict i ∘ M)).mem_neighborFinset x y).mp edge
    refine mem_sdiff.mpr ⟨((selected M).mem_neighborFinset _ _).mpr ⟨j, h⟩, ?_⟩
    intro hit
    have pos := present H (((H.view univ).mem_neighborFinset _ _).mp hit)
    exact extra (((G.view univ).mem_neighborFinset x y).mpr
      (bundle_edge x y (pos.trans_le (internal_capacity G q i x y))))
  · exact fun _ _ _ _ eq => congrArg Prod.snd eq

theorem restrict_first (low : ∀ x, q x ≤ d)
    (later : Projected (G.restored (d := d) q)
      (clone (Copies d) F ⊔ (G.restored (d := d) q).view univ)
      (layers (Copies d) T) (parts (Copies d) L) (parts (Copies d) Z) (fun z => a z.2)
      M b d N n γ) (i : Copies d) :
    ∃ (U : Fin r → SimpleGraph V) (w : V → ℕ), (∀ j, Thin (U j)) ∧
      (∀ x y, times U x y ≤ (G.bundle x y).card ∨ (times U x y ≤ 1 ∧ NewPair F L Z x y)) ∧
      (∀ x, (added (G.view univ) U x : ℝ) ≤ n * (3 * err d)) ∧
      ∀ x, requests U x = requests M (i,x) + w x ∧ w x ≤ q x := by
  refine ⟨restrict i ∘ M, fun x => requests (restrict i ∘ M) x - requests M (i,x),
    fun j => restrict_thin i (M j) (later.thin j), ?_, ?_, ?_⟩
  · intro x y
    change times M (i,x) (i,y) ≤ _ ∨ (times M (i,x) (i,y) ≤ 1 ∧ _)
    rcases later.pairs (i,x) (i,y) with old | ⟨one,new⟩
    · exact .inl (old.trans (internal_capacity G q i x y))
    · exact .inr ⟨one, (project_pair new).2⟩
  · intro x
    exact (Nat.cast_le.mpr (restored_load G (M := M) q i x)).trans (later.load (i,x))
  · intro x
    have cap := crossing_capacity G later
    have upper := Stage.restrict_requests_le i M ((G.restored (d := d) q).view univ)
      (fun _ y z adj ne => bundle_edge y z ((times_pos adj).trans_le (cap y z ne)))
      (fun y z ne => (cap y z ne).trans (external_capacity G q y z ne)) x
    have le := upper.trans (Nat.add_le_add_left (join_bound G q low i x) (requests M (i,x)))
    exact ⟨(Nat.add_sub_of_le (requests_le_restrict i M x)).symm, by dsimp only; omega⟩

end
end MultiTotal.Stage
