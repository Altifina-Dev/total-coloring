import MultiResidual.Remaining
import MultiResidual.Projection
import MultiResidual.Grouped

/-! The three types of vertex give all degree bounds before
the replacement of exposed cores. -/

namespace MultiTotal.Residual

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p k j : ℕ} {θ z : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} [Fintype J]

variable {Q : G.PadGraphs C.pads N d} {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}

local notation "H" => Support.graph (C.support G Q reg) B

local notation "G₀" => expanded C G Q
local notation "T" => vertices C G N d
local notation "K" => ground C G Q

variable {r late : ℕ}

local notation "W" => regularSet C G N d
local notation "S" => live C G N d
local notation "a" => orig C G N d

omit [Fintype J] in
theorem apart (v : ↥T) (hv : v ∈ W) (off : v ∉ S) :
    ∃ i : ↥C.K, C.pads.opposite i ≠ i ∧ ∃ x ∈ P.part i.val, v = (a) x := by
  rcases classify C G N d v with hl | ⟨i,hi,x,hx,rfl⟩ | paired
  · exact (off hl).elim
  · obtain ⟨j,hj⟩ := C.small_index hx hi
    exact ((mem_regular _).mp hv ⟨j,x,hj,rfl⟩).elim
  exact paired

omit [Fintype J] in
theorem in_group (v : ↥T) (hv : v ∉ W) :
    ∃ i : I, i ∉ C.K ∧ ∃ x ∈ P.part i, v = (a) x := by
  rcases classify C G N d v with hl | gr | ⟨i,_,x,hx,rfl⟩
  · exact (hv ((mem_regular _).mpr ((mem_live C G N d v).mp hl).2)).elim
  · exact gr
  exact (hv ((mem_regular _).mpr (part_off i hx))).elim

theorem full_reserve (res : Entry.Reserved R.frame O k N j z)
    (v : ↥T) (hv : v ∈ W) :
    (k:ℝ)-1 ≤ ((H).star O (B.project v.val)).card := by
  have ok : B.ix (B.project v.val) = none := by
    rw [B.outside ((mem_regular _).mp hv)]
    rfl
  have count := res.regular _ (by
    simpa only [Setup.regularSet,mem_union] using (R.regular_iff _).mpr ok)
  have size : k ≤ ((H).star O (B.project v.val)).card + 1 := by omega
  have real : (k:ℝ) ≤ ((H).star O (B.project v.val)).card + (1:ℝ) := by exact_mod_cast size
  exact sub_le_iff_le_add.mpr real

variable [DecidableEq E]

set_option maxHeartbeats 1200000 in
theorem combine (res : Entry.Reserved R.frame O k N j z)
    (Y : Fin r → Finset (↥K ⊕ E))
    (hm : (G.padHost C.pads Q).mu ≤ μ) (mp : 0 < μ) (lp : 2 ≤ late)
    (small : 2*(θ*d) ≤ 1/(10*(μ:ℝ))*late/100)
    (cap : ∀ i ∉ C.K, ∀ x ∈ P.part i, ((G.star (G.keptEdges P) x).card:ℝ) ≤ 2*(θ*d))
    (low : ∀ v ∈ S, ((G₀).star (left C G Q Y) v).card ≤ late - 1)
    (pair : ∀ i : ↥C.K, C.pads.opposite i ≠ i → ∀ x ∈ P.part i.val,
      (((G₀).star (left C G Q Y) ((a) x)).card:ℝ) ≤ (late:ℝ)-late/10)
    (paid : ∀ v ∈ W, (((H).star O (B.project v.val)).card:ℝ) - 6*(d:ℝ)^((7:ℝ)/8) ≤
      (late:ℝ) - ((G₀).star (left C G Q Y) v).card +
        ((G₀).star (reserved C G Q O ∩ left C G Q Y) v).card) :
    Remaining (G₀) (left C G Q Y) (reserved C G Q O ∩ left C G Q Y)
      (W) (S) late d μ k R.frame.n R.frame.g := by
  have tiny (v : ↥T) (hv : v ∉ W) :
      (((G₀).star (left C G Q Y) v).card:ℝ) ≤ 1/(10*(μ:ℝ))*late/100 := by
    obtain ⟨i,hi,x,hx,rfl⟩ := in_group v hv
    exact grouped_small C G Q Y i hi x hx (cap i hi x hx) small
  have spare (v : ↥T) (hv : v ∈ W) (off : v ∉ S) :
      (((G₀).star (left C G Q Y) v).card:ℝ) ≤ (late:ℝ)-late/10 := by
    obtain ⟨i,hi,x,hx,rfl⟩ := apart v hv off
    exact pair i hi x hx
  refine ⟨inter_subset_right,?_,?_,tiny,spare,?_,?_⟩
  · intro x y
    exact (card_le_card (inter_subset_inter sdiff_subset (Subset.refl _))).trans
      (Rows.bundle C G Q hm univ x y)
  · intro v
    by_cases h : v ∈ S
    · have := low v h
      omega
    by_cases reg₀ : v ∈ W
    · exact degree_bound mp lp (.inr (spare v reg₀ h))
    exact degree_bound mp lp (.inl (tiny v reg₀))
  · intro v hv
    exact (sub_le_sub (full_reserve R res v hv) le_rfl).trans (paid v hv)
  · intro U hu few
    exact gap R res hu inter_subset_left few

end
end MultiTotal.Residual
