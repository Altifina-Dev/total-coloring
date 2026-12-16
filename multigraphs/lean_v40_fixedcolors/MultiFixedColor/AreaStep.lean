import MultiFixedColor.AreaGeometry
import MultiFixedColor.AreaMenu
import MultiFixedColor.Short
import MultiFixedColor.Bipartite

/-! Assign both labels throughout a core of type j. Including
the current exterior labels in each forbidden set prevents
conflicts with the other cores already assigned. -/

namespace MultiTotal.FixedColor

open Finset Slots TotalColoring.Host
open Typed (blocked blocked_card blocked_hit Ready region limit omissions outside same_side)
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableRel G.underlying.Adj] [Fintype C]
    {N d p r : ℕ} {a q z ρ t : ℝ} (H : Parts I V) (i : I)

omit [Fintype V] [DecidableRel G.underlying.Adj] in
theorem side_of_degree [DecidableEq C] (P : (G.spanning (G.keptEdges H)).Painting C)
    (g : V → C) (size : 7*t*d ≤ ((H.part i).card:ℝ) ∧ ((H.part i).card:ℝ) ≤ ((N:ℝ)+2)*d)
    (degree : ∀ x ∈ H.part i, ((G.star (G.keptEdges H) x).card:ℝ) ≤ a*d)
    (col : ∀ c, (P.coverage (H.part i) c:ℝ) ≤ q*d) :
    Side P (H.part i) (blocked G P g) N d a q t := by
  refine ⟨size.1,size.2,degree,col,fun _ _ _ hit => blocked_hit G P g hit,fun x hx => ?_⟩
  have bd := (Nat.cast_le (α := ℝ)).mpr (blocked_card G P g x)
  rw [Nat.cast_mul,Nat.cast_ofNat] at bd
  linarith only [bd,degree x hx]

set_option maxHeartbeats 3200000 in
theorem step (P : (G.spanning (G.keptEdges H)).Painting (Fin r ⊕ Fin p))
    (sc : Typed.Small N a q (z^2) ρ) (sz : Typed.Size N d (z^2) ρ)
    (card : Fintype.card (Fin r ⊕ Fin p) = d+2) (reg : ∀ x, G.deg x = d)
    (geo : AreaGeometry G H i d N z ρ t)
    (tp : 0 < t) (ts : t ≤ 1/40) (rho : ρ ≤ t/100)
    (pair : 10^6*((N:ℝ)+5)^2*(Typed.cap N:ℝ)*a ≤ ρ*t)
    (tiny : 10000*((N:ℝ)+5)*a ≤ ρ*t) (fee : q ≤ t/10)
    (tail : limit N (z^2) ≤ t*d/10)
    (degA : ∀ x ∈ H.part i, ((G.star (G.keptEdges H) x).card:ℝ) ≤ a*d)
    (degB : ∀ x ∈ H.part (H.opposite i), ((G.star (G.keptEdges H) x).card:ℝ) ≤ a*d)
    (colA : ∀ c, (P.coverage (H.part i) c:ℝ) ≤ q*d)
    (colB : ∀ c, (P.coverage (H.part (H.opposite i)) c:ℝ) ≤ q*d)
    (extra : H.opposite i = i →
      ((Ordinary.columns (H.part i).card (P.coverage (H.part i))).card:ℝ) ≤ 1.5*(H.part i).card ∨
      0.52*d ≤ ((H.part i).card:ℝ))
    (flag : Bool)
    (trade : H.opposite i ≠ i →
      FixedTrade.Menu (P.offset (H.part i) (H.part (H.opposite i)) (Stage.difference H i))
        flag d (Walk.width (H.part i) (H.part (H.opposite i))))
    (wide : flag = false → 0.52*d ≤ Walk.width (H.part i) (H.part (H.opposite i)))
    (g : V → Fin r ⊕ Fin p) :
    ∃ f u : V → Fin r ⊕ Fin p, Ready H P i (q*d+limit N (z^2)) f u ∧
      (∀ x ∈ region H i, ∀ y ∈ region H i, G.underlying.Adj x y → f x ≠ f y) ∧
      ∀ x ∈ region H i, ∀ y ∉ region H i, G.underlying.Adj x y → f x ≠ g y := by
  have left := side_of_degree H i P g geo.left degA colA
  by_cases fixed : H.opposite i = i
  · obtain ⟨f,u,allowed,proper,valid,even,count⟩ :=
      ordinary H P i fixed sc sz card reg left tp ts rho tiny fee tail
        (fun _ => extra fixed) (geo.ordinary fixed) geo.sparse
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
  obtain ⟨point,mass⟩ := area_menu dp (max_le geo.left.2 geo.right.2) (trade fixed) wide
  obtain ⟨f,u,allowed,proper,valid,same,count⟩ := bipartite P _ _ (H.disjoint _ _ (Ne.symm fixed))
    sc sz card left right
    (fun x hx => (Nat.cast_le.mpr (same_side G H fixed hx)).trans (degA x hx))
    (fun x hx => (Nat.cast_le.mpr (same_side G H flip hx)).trans (degB x hx))
    geo.diff (geo.paired fixed) (signed_total G H P reg card i) point mass
    tp ts rho pair fee tail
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
end MultiTotal.FixedColor
