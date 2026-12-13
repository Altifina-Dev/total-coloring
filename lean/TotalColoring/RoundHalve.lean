import TotalColoring.RoundJoining
import TotalColoring.RoundVolume
import TotalColoring.RoundSparse
import TotalColoring.RoundDrop

/-! One halving for a family of paired matchings, including deletions.
The cardinality parameter d is the original degree bound times
the length k of each list. -/

namespace TotalColoring.Round

open Finset Split
open scoped Classical
noncomputable section

def HalfAt (d p : ℕ) :=
  ∀ {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (A B : SimpleGraph (I × V)) (k : ℕ) (T : Finset (Finset (I × V))),
    0 < k → Layered A → Layered B → Thin A → Thin B →
    2 * Fintype.card I ≤ d → (∀ x y, load A B x y ≤ k) →
    (∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p) →
    (∀ S ∈ T, losses A S + losses B S ≤ 2000 * d) →
    (∀ S ∈ T, 3 * S.card ≤ d ^ 3) → (∀ x, univ ×ˢ ({x} : Finset V) ∈ T) →
    ∃ M : SimpleGraph (I × V), M ≤ chain A B ∧ Thin M ∧
      (∀ S ∈ T, |2 * losses M S - (losses A S + losses B S)| ≤ 2 * (err d + cost p)) ∧
      ∀ S : Finset V, |2 * volume M S - volume A S - volume B S| ≤
        (Real.sqrt (2 * d) + Real.sqrt (S.card * (k * err d)) + 2 * cost p) * S.card

theorem halving (p : ℕ) : ∃ D : ℕ, ∀ d ≥ D, HalfAt d p := by
  obtain ⟨D, sparse⟩ := cut p
  obtain ⟨E, join⟩ := joining p 2002 (by norm_num)
  refine ⟨max (max D E) (max 6 (cost p)), ?_⟩
  intro d hd I V _ _ _ _ A B k T pos a b ha hb count entry few cap small singles
  obtain ⟨de, limit⟩ := max_le_iff.mp hd
  obtain ⟨six, low⟩ := max_le_iff.mp limit
  have enough : (cost p : ℝ) ≤ d := by exact_mod_cast low
  obtain ⟨U, hit, bounds⟩ := sparse d (le_max_left _ _ |>.trans de) (chain A B)
    (chain_low A B ha hb) T small few
  let F := dropSites A U
  let G := dropSites B U
  have sub : chain F G ≤ chain A B := sup_le_sup
    (show F ≤ A from fun _ _ h => h.1) (show G ≤ B from fun _ _ h => h.1)
  have short (c : (chain F G).ConnectedComponent) :
      (univ.filter fun z => mark F G z = c).card ≤ d ^ 9 := by
    refine (drop_size A B U (show 1 ≤ 6 * d ^ 8 by
      have := Nat.one_le_pow 8 d (by omega)
      omega) bounds c).trans ?_
    rw [show 9 = 8 + 1 by rfl, pow_succ, mul_comm 6]
    exact Nat.mul_le_mul_left _ six
  have smaller (x y) : load F G x y ≤ k := by
    refine le_trans (card_le_card ?_) (entry x y)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, sub (mem_filter.mp hi).2⟩
  have extra (S) (hs : S ∈ T) :
      0 ≤ losses F S + losses G S - (losses A S + losses B S) ∧
      losses F S + losses G S - (losses A S + losses B S) ≤ 2 * cost p := by
    have e := drop_losses A B U S
    have g := drop_losses B A U S
    rw [show chain B A = chain A B from sup_comm _ _] at g
    have h := (Nat.cast_le (α := ℝ)).mpr (hit S hs)
    unfold F G
    constructor <;> linarith only [e.1, e.2, g.1, g.2, h]
  have budget (S) (hs : S ∈ T) : losses F S + losses G S ≤ 2002 * d := by
    linarith only [(extra S hs).2, enough, cap S hs]
  obtain ⟨M, contained, thin, miss, vol⟩ :=
    join d ((le_max_right _ _).trans de) F G k T pos
      (fun _ _ h => a h.1) (fun _ _ h => b h.1) (drop_thin A U ha) (drop_thin B U hb)
      count smaller few budget short
  refine ⟨M, contained.trans sub, thin, ?_, ?_⟩
  · intro S hs
    have e := extra S hs
    have z := abs_le.mp (miss S hs)
    apply abs_le.mpr
    constructor <;> linarith only [e.1, e.2, z.1, z.2, Nat.cast_nonneg (α := ℝ) (cost p)]
  · intro S
    have single (x : V) := hit _ (singles x)
    have va := abs_le.mp (volume_loss A (chain A B) U ha le_sup_left single S)
    have vb := abs_le.mp (volume_loss B (chain A B) U hb le_sup_right single S)
    have old := abs_le.mp (vol S)
    unfold F G at old
    apply abs_le.mpr
    constructor <;> linarith only [va.1, va.2, vb.1, vb.2, old.1, old.2]

end
end TotalColoring.Round
