import MultiShortcut.Weight
import MultiWalk.Missed
import MultiGroupBalance.Theorem

/-! The two energy estimates and the exceptional-start count
hold on the very recoloring used for the side constraints. -/

namespace MultiTotal.Shortcut.Data

open Finset Graph Matrix TotalColoring.StoppedWalk Walk GroupBalance
open scoped Classical
noncomputable section

variable {V E I P J : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {A B : I → Finset V} {S : Finset V}
    {γ u L l η a : ℝ} {μ d h N r : ℕ} (p : Data G R A B S d γ u L μ)

local notation "Q" => reserve A B (actual G R u)
local notation "g" => (γ/(μ:ℝ))

include p

set_option maxHeartbeats 850000 in
theorem spread [Fintype P] [Fintype J] (H : Graph V P) {M : Graph V J}
    (Y : M.Painting (Fin r)) (F : PairedParts V) (D : Finset (Finset V)) (E₀ : V → Option I)
    (out : ∀ x ∈ S, ∀ T ∈ F.blocks, x ∉ T)
    (half : d ≤ 2*r) (inside : ∀ T ∈ D, T ⊆ S)
    (host : ∀ x ∈ S, H.deg x ≤ d) (sep : (D : Set (Finset V)).PairwiseDisjoint id)
    (sides : ∀ T ∈ D, (∑ x ∈ T, (Y.freeCount x : ℝ)) ≤ (1100+4100/γ)*d)
    (near : ∀ y, (∑ x ∈ neighbors H S y, (Y.freeCount x : ℝ)) ≤ (100+100/γ)*d/N)
    (np : 0 < N) (large : GroupBalance.Scale N d γ η a)
    (lp : 0 < l) (hp : 0 < h) (big : 1000*μ*(1+l)/γ^2 ≤ N)
    (ret : ∀ x ∈ S, E₀ x = none → ((Q) ^ (2*h)) x x ≤ 1/(l*d))
    (old : ∀ x, ∃ T : Finset V, T ⊆ S ∧ (∀ y ∈ S, actual G R u x y ≠ 0 → y ∈ T) ∧
      (∑ y ∈ T, (Y.freeCount y:ℝ)) ≤ (100+100/γ)*d/N)
    (exceptional : ∀ i, ∑ y ∈ S.filter (fun y => E₀ y = some i), (Y.freeCount y:ℝ) ≤ d) :
    ∃ Z : M.Painting (Fin r),
      Balanced H S D Y F (importance (Q) E₀ d h g l) d γ η a Z ∧
        ∀ j, Energy (Q) (S.filter fun x => ¬ Z.hit j x ∧ E₀ x = none) h d (10^8) g l ∧
          ∀ i, ((S.filter fun x => ¬ Z.hit j x ∧ E₀ x = some i).card:ℝ) ≤ 2*10^8 := by
  have test := p.weight_test Y.freeCount E₀ lp hp big ret old exceptional
  obtain ⟨Z,good⟩ := lemma_14_6 H S D Y F _ out half inside host sep sides near np p.gp large test
  refine ⟨Z,good,?_⟩
  have gp := div_pos p.gp (Nat.cast_pos (α := ℝ) |>.mpr p.mp)
  intro j
  refine ⟨missed_energy p.rows.1 large.pos gp lp good.spread j _ ?_ ?_,
    missed_count p.rows.1 gp lp good.spread j⟩
  · intro x hx
    obtain ⟨mem,miss,_⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem,miss⟩
  · intro x hx
    exact (mem_filter.mp hx).2.2

end
end MultiTotal.Shortcut.Data
