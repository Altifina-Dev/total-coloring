import TotalColoring.RoundChange
import TotalColoring.RoundDelta
import TotalColoring.RoundTouch
import TotalColoring.RoundMissTests

/-! Merge all pairs with one sign per connected component. Both
error estimates use the same outcome, for all tests at once. -/

namespace TotalColoring.Round

open Finset Split
open scoped Classical
noncomputable section

def JoinAt (d p : ℕ) (C : ℝ) :=
  ∀ {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (A B : SimpleGraph (I × V)) (k : ℕ) (T : Finset (Finset (I × V))),
    0 < k → Layered A → Layered B → Thin A → Thin B →
    2 * Fintype.card I ≤ d → (∀ x y, load A B x y ≤ k) →
    (∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p) →
    (∀ S ∈ T, losses A S + losses B S ≤ C * d) →
    (∀ c : (chain A B).ConnectedComponent,
      (univ.filter fun z => mark A B z = c).card ≤ d ^ 9) →
    ∃ M : SimpleGraph (I × V), M ≤ chain A B ∧ Thin M ∧
      (∀ S ∈ T, |losses M S - (losses A S + losses B S) / 2| ≤ err d) ∧
      ∀ S : Finset V, |2 * volume M S - volume A S - volume B S| ≤
        (Real.sqrt (2 * d) + Real.sqrt (S.card * (k * err d))) * S.card

theorem joining (p : ℕ) (C : ℝ) (hc : 8 ≤ C) :
    ∃ D : ℕ, ∀ d ≥ D, JoinAt d p C := by
  obtain ⟨D, ready⟩ := signs (p + 9) C hc
  refine ⟨max D 2, ?_⟩
  intro d hd I V _ _ _ _ A B k T pos a b ha hb count entry few cap size
  obtain ⟨large, two⟩ := max_le_iff.mp hd
  have data : MatrixBounds (delta A B) d (p + 9) k := by
    refine ⟨delta_symm A B, delta_row A B a b ha hb, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      exact (delta_total A B ha hb x).trans (by exact_mod_cast count)
    · intro f x y
      exact (delta_entry A B f x y).trans (Nat.cast_le.mpr (entry x y))
    · exact fun x => (delta_degree A B ha hb x).trans count
    · exact fun x => (delta_local A B x).trans (by omega)
    · exact fun c => (delta_support A B c).trans
        ((size c).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have few' (x) : (T.filter fun S => x ∈ S).card ≤ d ^ (p + 3) :=
    (few x).trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨U, ok⟩ := loss_tests A B ha hb T few' size (by linarith : 2 ≤ C) cap
  rw [show p + 3 + 9 = p + 9 + 3 by omega] at ok
  obtain ⟨f, good, edges⟩ := ready d large (Nat.cast_pos.mpr pos) data ok
  refine ⟨merge A B f, ?_, merge_thin A B ha hb f, ?_, ?_⟩
  · intro x y he
    change A.Adj x y ∨ B.Adj x y
    change (if f (mark A B x) then A.Adj x y else B.Adj x y) at he
    split at he <;> tauto
  · intro S hs
    simpa only [mean_losses] using good S hs
  · intro S
    simpa only [delta_volume] using edges S

end
end TotalColoring.Round
