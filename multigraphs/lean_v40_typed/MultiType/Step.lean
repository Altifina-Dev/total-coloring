import MultiType.Geometry
import MultiType.Bipartite
import MultiType.Ordinary
import MultiType.Ready

/-! One step of the sequence, including all conflicts with the
current labels at vertices outside this core. -/

namespace MultiTotal.Typed

open Finset Slots TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I C L : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableRel G.underlying.Adj] [Fintype C] [Fintype L]
    {N n d : ℕ} {a q z ρ : ℝ} (H : Parts I V) (i : I)

omit [Fintype V] [DecidableRel G.underlying.Adj] in
theorem side_of_degree [DecidableEq C] (P : (G.spanning (G.keptEdges H)).Painting C)
    (g : V → C) (size : 0.49*d ≤ ((H.part i).card:ℝ) ∧ ((H.part i).card:ℝ) ≤ ((N:ℝ)+2)*d)
    (degree : ∀ x ∈ H.part i, ((G.star (G.keptEdges H) x).card:ℝ) ≤ a*d)
    (col : ∀ c, (P.coverage (H.part i) c:ℝ) ≤ q*d) :
    Side P (H.part i) (blocked G P g) N d a q := by
  refine ⟨size.1,size.2,degree,col,fun _ _ _ hit => blocked_hit G P g hit,fun x hx => ?_⟩
  have bd := (Nat.cast_le (α := ℝ)).mpr (blocked_card G P g x)
  rw [Nat.cast_mul,Nat.cast_ofNat] at bd
  linarith only [bd,degree x hx]

set_option maxHeartbeats 3200000 in
theorem step [DecidableEq C] [DecidableEq L]
    (P : (G.spanning (G.keptEdges H)).Painting (C ⊕ L))
    (sc : Small N a q (z^2) ρ) (sz : Size N d (z^2) ρ)
    (card : Fintype.card (C ⊕ L) = d+2) (reg : ∀ x, G.deg x = d) (mu : G.mu ≤ 2)
    (geo : Geometry G H i d n N z ρ) (np : 1/(n:ℝ) ≤ ρ/400)
    (degA : ∀ x ∈ H.part i, ((G.star (G.keptEdges H) x).card:ℝ) ≤ a*d)
    (degB : ∀ x ∈ H.part (H.opposite i), ((G.star (G.keptEdges H) x).card:ℝ) ≤ a*d)
    (colA : ∀ c, (P.coverage (H.part i) c:ℝ) ≤ q*d)
    (colB : ∀ c, (P.coverage (H.part (H.opposite i)) c:ℝ) ≤ q*d)
    (trade : H.opposite i ≠ i →
      Trade.bounds (P.offset (H.part i) (H.part (H.opposite i)) (Stage.difference H i))
        d (max ((H.part i).card:ℝ) (H.part (H.opposite i)).card) (10^8))
    (g : V → C ⊕ L) :
    ∃ f u : V → C ⊕ L, Ready H P i (q*d+limit N (z^2)) f u ∧
      (∀ x ∈ region H i, ∀ y ∈ region H i, G.underlying.Adj x y → f x ≠ f y) ∧
      ∀ x ∈ region H i, ∀ y ∉ region H i, G.underlying.Adj x y → f x ≠ g y := by
  have left := side_of_degree H i P g geo.left degA colA
  by_cases fixed : H.opposite i = i
  · obtain ⟨f,u,allowed,proper,valid,even,count⟩ :=
      ordinary H P i fixed sc sz card reg mu left np (geo.degree fixed) (geo.ordinary fixed) geo.sparse
    have eq : region H i = H.part i := by rw [region,fixed,union_idempotent]
    have free (x) (hx : x ∈ H.part i) : ¬ P.hit (f x) x :=
      fun hit => allowed x hx (blocked_hit G P g hit)
    have all : ∀ x ∈ region H i, f x ∉ blocked G P g x := by rwa [eq]
    refine ⟨f,u,⟨?_,fun _ => even,fun h => (h fixed).elim,?_⟩,by rwa [eq],outside all⟩
    · rw [eq]
      exact fun x hx => ⟨free x hx,valid x hx⟩
    · intro S hs
      have same : S = H.part i := by simpa [fixed] using hs
      rw [same]
      exact omissions free valid count
  have right := side_of_degree H (H.opposite i) P g geo.right degB colB
  have flip : H.opposite (H.opposite i) ≠ H.opposite i := by rw [H.inv]; exact Ne.symm fixed
  have dp : 0 < d := lt_of_lt_of_le (by decide : 0 < 1000) sz.big
  obtain ⟨point,mass⟩ := trade_limit dp (max_le geo.left.2 geo.right.2) (trade fixed)
  obtain ⟨f,u,allowed,proper,valid,same,count⟩ := bipartite P _ _ (H.disjoint _ _ (Ne.symm fixed))
    sc sz card left right
    (fun x hx => (Nat.cast_le.mpr (same_side G H fixed hx)).trans (degA x hx))
    (fun x hx => (Nat.cast_le.mpr (same_side G H flip hx)).trans (degB x hx))
    geo.diff (geo.paired fixed) (signed_total G H P reg card i) point mass
  have free (x) (hx : x ∈ region H i) : ¬ P.hit (f x) x :=
    fun hit => allowed x hx (blocked_hit G P g hit)
  refine ⟨f,u,⟨fun x hx => ⟨free x hx,valid x hx⟩,fun h => (fixed h).elim,fun _ => same,?_⟩,
    proper,outside (H := H) (i := i) allowed⟩
  intro S hs
  have sub : S ⊆ region H i := by
    rcases mem_insert.mp hs with eq | eq
    · rw [eq]
      exact subset_union_left
    rw [mem_singleton.mp eq]
    exact subset_union_right
  exact omissions (fun x hx => free x (sub hx)) (fun x hx => valid x (sub hx)) (count S hs)

end
end MultiTotal.Typed
