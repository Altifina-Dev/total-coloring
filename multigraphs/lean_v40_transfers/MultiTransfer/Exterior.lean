import MultiCut.Origin
import MultiTotalNext.Joint
import MultiTotalNext.SelectedWalks

/-! The exterior after absorption embeds into the live set. Its
contact bounds hold for the first family together with the tested
enlarged parts, and in particular for the first family alone. -/

namespace MultiTotal

open Finset TotalColoring.Host Protect Walk
open scoped Classical
noncomputable section

namespace Stage

theorem original_exterior {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    (G : Graph V E) (P : Parts I V) (N d : ℕ) {S : Finset (↥(active G P N d))}
    (ss : S.map (put (active G P N d)) = live G P N d) (x : V) (hx : P.exterior x) :
    original G P N d x ∈ S := by
  rw [← mem_map' (put (active G P N d)), ss]
  change Sum.inl x ∈ live G P N d
  refine (mem_live G P).mpr ?_
  intro i hi
  exact (hx i ((block_iff G P N d x i).mp ((block_pad G P _ _).mp hi))).elim

end Stage

namespace Graph.Extraction

open Selection

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ z a : ℝ} (X : G.Extraction D n N J α z a β γ)
    (c : Cutoffs N n)

local notation "Z" => X.later.absorb (X.later.tests c)
local notation "P" => X.later.hostParts (X.later.tests c) X.bound X.positive X.first

theorem exterior_contacts (rate : 3 * Selection.rate N n ≤ 100 * z) :
    First.Contacts G.underlying D z ((Z).exterior G D) ((Z).targets G D X.A) ∧
    ∀ x ∈ (Z).exterior G D, (P).exterior x := by
  let T := X.later.tests c
  exact ⟨(Z).contacts X.bound X.positive X.first (X.outside T) X.old (X.later.budget T) rate,
    fun x => ((Z).hostParts_exterior X.bound X.positive X.first
      (X.later.host_away T) (X.later.host_exterior T) x).mpr⟩

theorem first_exterior_contacts (rate : 3 * Selection.rate N n ≤ 100 * z) :
    First.Contacts G.underlying D z ((Z).exterior G D) X.A ∧
    ∀ x ∈ (Z).exterior G D, (P).exterior x := by
  obtain ⟨full,out⟩ := X.exterior_contacts c rate
  have sub : X.A ⊆ (Z).targets G D X.A := subset_union_left
  exact ⟨⟨full.degrees, fun _ hs _ ht ne => full.separate (sub hs) (sub ht) ne,
    fun s hs => full.away s (sub hs), fun s hs => full.bound s (sub hs), full.sparse⟩,out⟩

end Graph.Extraction
end
end MultiTotal
