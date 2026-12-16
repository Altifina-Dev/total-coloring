import MultiSwitch.Artificial
import MultiSwitch.Result

/-! Charges for all previously issued names and the new artificial
edges, and a multiplicity bound that also counts unused slots. -/

namespace MultiTotal.Switch

open Finset Layers TotalColoring.Split
open TotalColoring.Restore (Copies)
open scoped Classical

variable {V E : Type} [Fintype V]

theorem past_charge [DecidableEq E] (G : Graph V E) (d : ℕ) [NeZero d]
    (A W U : Finset E) (r : V → ℕ) [DecidableEq ((Copies d × E) ⊕ JoinName d r)]
    {a : ℝ} (low : ∀ x, r x ≤ d) (past : ∀ x, ((G.star (W \ A) x).card:ℝ) ≤ a)
    (cost : ∀ x, ((G.star U x).card:ℝ) + r x ≤ 22*err d+2) :
    ∀ y, (((graph G (artificial d r)).star
      (active (Copies d) (W ∪ U) univ \ copies (Copies d) (JoinName d r) A) y).card:ℝ) ≤
        a + (22*err d+2) := by
  have eq : active (Copies d) (W ∪ U) univ \ copies (Copies d) (JoinName d r) A =
      active (Copies d) ((W ∪ U) \ A) univ := by
    ext e
    rcases e with ⟨k,e⟩ | e <;> simp
  rintro ⟨k,x⟩
  have sub : G.star ((W ∪ U) \ A) x ⊆ G.star (W \ A) x ∪ G.star U x := by
    intro e he
    obtain ⟨hit,inc⟩ := G.mem_star.mp he
    obtain ⟨hu,out⟩ := mem_sdiff.mp hit
    rcases mem_union.mp hu with hw | hu
    · exact mem_union_left _ (G.mem_star.mpr ⟨mem_sdiff.mpr ⟨hw,out⟩,inc⟩)
    · exact mem_union_right _ (G.mem_star.mpr ⟨hu,inc⟩)
  have pay := Nat.cast_le (α := ℝ) |>.mpr
    ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.cast_add] at pay
  rw [eq,artificial_star G d _ r low,Nat.cast_add]
  linarith only [pay,past x,cost x]

theorem full_mult [Fintype E] (G : Graph V E) (d : ℕ) [NeZero d] (r : V → ℕ)
    (R : Finset V) {μ : ℕ} (mp : 0 < μ)
    (old : ∀ x ∈ R, ∀ y ∈ R, (G.bundle x y).card ≤ μ)
    (x : Copies d × V) (hx : x.2 ∈ R) (y : Copies d × V) (hy : y.2 ∈ R) :
    ((graph G (artificial d r)).bundle x y).card ≤ μ := by
  have all : active (Copies d) (univ : Finset E) (univ : Finset (JoinName d r)) = univ := by
    ext e
    rcases e with ⟨k,e⟩ | e <;> simp
  have added (u v) : ((artificial d r).bundle u v ∩ univ).card ≤ μ := by
    rw [inter_univ]
    exact ((artificial d r).bundle_le u v).trans ((artificial_simple d r).trans mp)
  have bound := active_mult G (artificial d r) univ univ R μ
    (by simpa only [inter_univ] using old) (fun f _ => artificial_cross d r f) added x hx y hy
  rwa [all,inter_univ] at bound

end MultiTotal.Switch
