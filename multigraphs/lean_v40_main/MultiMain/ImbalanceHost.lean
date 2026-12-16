import MultiMain.Imbalance
import MultiTotalNext.PadBuild
import MultiTotalNext.PadTests

/-!
## Checking the side hypotheses on the padded host

For each padding block take its long side first. Its order minus the
short-side order is at most the offset used in the padding construction.
The two tests charge all nonvirtual names, including the port matching.
-/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

section

variable {V E I : Type} {X Z : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Z i)]
    (A : ∀ i, (X i ⊕ Z i) ↪ V)

private theorem side_mem (sep : Separate A) (i j : I) (b : Bool) (x : X j ⊕ Z j) :
    A j x ∈ padSide A (i, b) ↔ j = i ∧ x.isLeft = b := by
  constructor
  · intro h
    obtain ⟨y, hy, eq⟩ := mem_map.mp h
    have same := sep j i x y eq.symm
    subst i
    have a : A j y = A j x := eq
    obtain rfl := (A j).injective a
    exact ⟨rfl, (mem_filter.mp hy).2⟩
  · rintro ⟨rfl, h⟩
    exact mem_map.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

theorem side_sizes (i : I) :
    (padSide A (i, true)).card = Fintype.card (X i) ∧
    (padSide A (i, false)).card = Fintype.card (Z i) := by
  constructor <;> rw [padSide, card_map, card_filter, Fintype.sum_sum_type] <;> simp

theorem padded_opposite (G : Graph V E) (J : ∀ i, SimpleGraph (X i ⊕ Z i))
    {d N : ℕ} {h : ∀ i, X i → ℕ} (sep : Separate A)
    (pads : ∀ i, PadSpec N d (h i) (J i)) (i : I)
    {D B : Finset (E ⊕ (TotalColoring.Host.join A J).edgeSet)}
    (cover : ∀ e ∈ D, e.isLeft → e ∈ B) :
    Opposite (G.padded A J) D B (padSide A (i, true)) (padSide A (i, false)) := by
  rintro (e | e) hd out
  · exact (out (cover _ hd rfl)).elim
  let K := TotalColoring.Host.join A J
  obtain ⟨j, x, y, hx, hy, adj⟩ := simpleNames_adj K e
  change ((simpleNames K).a e ∈ _ ↔ (simpleNames K).b e ∈ _) ∧
    ((simpleNames K).a e ∈ _ ↔ (simpleNames K).b e ∈ _)
  rw [← hx, ← hy]
  have cross := (pads j).bipartite.mem_of_adj adj
  rcases x with x | x <;> rcases y with y | y <;> simp [side_mem A sep] at cross ⊢

end

variable {V E I : Type} [Fintype E] {G : Graph V E} {P : Parts I V} {d N : ℕ} {β : ℝ}

theorem offset_bound (reg : ∀ x, G.deg x = d) (dp : 0 < d)
    (i : I) (load : (G.partLoad P i : ℝ) ≤ β * d ^ 2) :
    (G.padOffset P d i : ℝ) ≤ β * d + 2 := by
  have up : (G.padOffset P d i : ℝ) * d < (G.partLoad P i : ℝ) + 2 * d := by
    exact_mod_cast (G.padOffset_bounds P reg dp i).2
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr dp : (0 : ℝ) < d)
  linarith only [up, load]

theorem pad_side_difference (r : Ready N d) (bounds : G.PadBounds P N d)
    (reg : ∀ x, G.deg x = d) (i : I) (load : (G.partLoad P i : ℝ) ≤ β * d ^ 2) :
    let L := padSide (G.padEmbed P N d) (i, true)
    let Z := padSide (G.padEmbed P N d) (i, false)
    Z.card ≤ L.card ∧ (L.card : ℝ) - Z.card ≤ β * d + 2 := by
  obtain ⟨l, s⟩ := side_sizes (G.padEmbed P N d) i
  dsimp only
  have short : Fintype.card (G.PadShort P N d i) =
      1000 * N * d - G.padOffset P d i := Fintype.card_fin _
  rw [l, s, G.padLong_size P r bounds, short]
  refine ⟨Nat.sub_le _ _, le_trans ?_ (offset_bound reg r.pos i load)⟩
  rw [sub_le_iff_le_add]
  exact_mod_cast (show 1000 * N * d ≤ G.padOffset P d i +
    (1000 * N * d - G.padOffset P d i) by omega)

end
end MultiTotal.Stage
