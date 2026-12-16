import MultiBalance.Expand
import MultiBalance.Weights

/-! Simultaneous distribution of misses on a named multigraph.
The encoding preserves the hit pattern, so all weights and the
two coverage tests can be read on the original vertex set. -/

namespace MultiTotal.Graph

open Finset Transport
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {r d : ℕ}

theorem Painting.distribute (A : G.Painting (Fin r)) (F : PairedParts V)
    (U : Finset V) (w : V → V → ℝ) (T : Finset (Finset V))
    (out : ∀ x ∈ U, ∀ S ∈ F.blocks, x ∉ S)
    (hd : 1 ≤ d) (half : d ≤ 2*r) (sub : ∀ S ∈ T, S ⊆ U)
    (few : ∀ x, (T.filter fun S => x ∈ S).card ≤ d+1)
    (extra : ∀ S ∈ T, (∑ x ∈ S, (A.freeCount x : ℝ)) * (1 / (d:ℝ)^((1:ℝ)/3)) ≤ 3*d)
    (sym : ∀ x y, w x y = w y x) (rng : ∀ x y, 0 ≤ w x y ∧ w x y ≤ 1)
    (rows : ∀ x ∈ U, 0 < A.freeCount x → (∑ y ∈ U, (A.freeCount y : ℝ) * w x y) ≤ d) :
    ∃ B : G.Painting (Fin r), F.Ready B ∧ F.Balanced B ∧ B.Distributed U w T d := by
  let _ : NeZero r := ⟨by omega⟩
  obtain ⟨W,fin,u,K,M,full,link,back⟩ := A.expand
  have inside : ∀ X ∈ push u T, X ⊆ U.map u := by
    intro X hx
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
    exact map_subset_map.mpr (sub S hs)
  obtain ⟨N,all,sm,dist⟩ := TotalColoring.Spread.simultaneous (group u F.grouping)
    (apart_from u out) full hd (by simpa using half) _ inside (sparse u few)
    (watch u link extra) (fun _ => matrix u w) (fun _ => symmetric u sym)
    (fun _ => valid u rng) (weighted u link rows)
  obtain ⟨B,h⟩ := back N all
  have ok := pull u h sm
  exact ⟨B,ok,F.balanced ok,restrict u h dist⟩

end
end MultiTotal.Graph
