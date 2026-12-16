import MultiResidual.Allowed
import MultiPhysical.Paired

/-! A grouped part has no padding of its own. Every active name
there is an original edge, so its late degree is bounded by the
original kept degree, independently of the early matchings. -/

namespace MultiTotal.Residual

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E]
    {d N μ r late : ℕ} {θ : ℝ} (C : Grouping P J) (G : Graph V E)
    (Q : G.PadGraphs C.pads N d)

local notation "T" => vertices C G N d
local notation "H" => expanded C G Q
local notation "v₀" => orig C G N d

theorem classify [DecidableEq V] (N d : ℕ) (v : ↥(vertices C G N d)) :
    v ∈ live C G N d ∨
    (∃ i : I, i ∉ C.K ∧ ∃ x ∈ P.part i, v = orig C G N d x) ∨
    ∃ i : ↥C.K, C.pads.opposite i ≠ i ∧ ∃ x ∈ P.part i.val, v = orig C G N d x := by
  rcases v with ⟨x | a,hx⟩
  · by_cases s : orig C G N d x ∈ live C G N d
    · exact .inl s
    have off := mt (orig_live_iff C G N d x).mpr s
    push Not at off
    obtain ⟨i,hi,out⟩ := off
    by_cases mem : i ∈ C.K
    · exact .inr (.inr ⟨⟨i,mem⟩,fun eq => out (mem_filter.mpr
        ⟨mem,congrArg Subtype.val eq⟩),x,hi,rfl⟩)
    exact .inr (.inl ⟨i,mem,x,hi,rfl⟩)
  · refine .inl ((mem_live C G N d _).mpr ⟨?_,?_⟩)
    · exact ((mem_vertices C G N d _).mp hx).resolve_right (by simp)
    rintro ⟨_,_,_,eq⟩
    contradiction

theorem grouped_actual (U : Finset ↥(G.activePad P C.K C.opp Q))
    (i : I) (hi : i ∉ C.K) (x : V) (hx : x ∈ P.part i) :
    (G.star (Accounting.actualNames C G Q U) x).card =
      ((H).star (reserved C G Q U) (v₀ x)).card := by
  rw [star_card G (activeGraph C G Q) T v₀,orig_val,
    Accounting.actualNames,Graph.star,filter_map,card_map]
  apply card_bij (fun e _ => G.activeOriginal P C.K C.opp Q e)
  · intro a ha
    simp only [mem_filter] at ha
    obtain ⟨⟨_,mem⟩,inc⟩ := ha
    have old : G.activeOriginal P C.K C.opp Q a ∈ base C G Q :=
      mem_map.mpr ⟨a,mem_univ _,rfl⟩
    exact (activeGraph C G Q).mem_star.mpr
      ⟨(mem_keepSet _ _ _ _).mpr ⟨mem,base_sub C G Q old⟩,
        (G.activeOriginal_inc P C.K C.opp Q x a).mpr inc⟩
  · exact fun _ _ _ _ eq => (G.activeOriginal P C.K C.opp Q).injective eq
  · intro e he
    obtain ⟨mem,inc⟩ := (activeGraph C G Q).mem_star.mp he
    have hit := ((mem_keepSet _ _ _ _).mp mem).1
    obtain ⟨a,ha,eq⟩ := G.activePad_incident P C.K C.opp Q hi hx
      ((G.padHost C.pads Q).mem_star.mpr ⟨e.property,inc⟩)
    have same : G.activeOriginal P C.K C.opp Q a = e := Subtype.ext eq.symm
    exact ⟨a,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,same.symm ▸ hit⟩,ha⟩,same⟩

variable [DecidableEq E] [DecidableEq (G.padHost C.pads Q).EdgeType]
    (Y : Fin r → Finset (expanded C G Q).EdgeType)

set_option maxHeartbeats 1500000 in
theorem grouped_le (i : I) (hi : i ∉ C.K) (x : V) (hx : x ∈ P.part i) :
    ((H).star (left C G Q (r := r) Y) (v₀ x)).card ≤ (G.star (G.keptEdges P) x).card := by
  have sub : left C G Q (r := r) Y ⊆ reserved C G Q univ := sdiff_subset
  have less : (H).star (left C G Q (r := r) Y) (v₀ x) ⊆ (H).star (reserved C G Q univ) (v₀ x) :=
    filter_subset_filter _ sub
  refine le_trans (card_le_card less) ?_
  rw [← grouped_actual C G Q univ i hi x hx]
  apply card_le_card
  intro e he
  obtain ⟨mem,inc⟩ := G.mem_star.mp he
  obtain ⟨kept,_⟩ := (Accounting.mem_actualNames C G Q univ e).mp mem
  exact G.mem_star.mpr ⟨kept,inc⟩

set_option maxHeartbeats 1500000 in
theorem grouped_degree (i : I) (hi : i ∉ C.K) (x : V) (hx : x ∈ P.part i)
    (cap : ((G.star (G.keptEdges P) x).card:ℝ) ≤ 2*(θ*d)) :
    (((H).star (left C G Q (r := r) Y) (v₀ x)).card:ℝ) ≤ 2*(θ*d) :=
  (Nat.cast_le.mpr (grouped_le C G Q Y i hi x hx)).trans cap

set_option maxHeartbeats 1500000 in
theorem grouped_small (i : I) (hi : i ∉ C.K) (x : V) (hx : x ∈ P.part i)
    (cap : ((G.star (G.keptEdges P) x).card:ℝ) ≤ 2*(θ*d))
    (small : 2*(θ*d) ≤ 1/(10*(μ:ℝ))*late/100) :
    (((H).star (left C G Q (r := r) Y) (v₀ x)).card:ℝ) ≤ 1/(10*(μ:ℝ))*late/100 :=
  (grouped_degree C G Q Y i hi x hx cap).trans small

end
end MultiTotal.Residual
