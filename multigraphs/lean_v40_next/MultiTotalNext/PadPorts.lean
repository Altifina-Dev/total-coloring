import MultiTotalNext.PadParts

/-!
## Choosing the auxiliary matching

Write the number of retained copies as a quotient times the target
degree plus a remainder. A unit of remainder contributes one new port
on each side of a paired core, or two in a single ordinary part. The
involution pairs ports into the auxiliary matching.
-/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] (G : Graph V E) (P : Parts I V) {d N : ℕ}

def padOffset (d : ℕ) (i : I) := (P.part i).card - P.factor i * ((G.retainedPart P i).card / d)

abbrev PadPort (d : ℕ) (i : I) := Fin (P.factor i) × Fin ((G.retainedPart P i).card % d)
abbrev PadEnd (d : ℕ) := Σ i, G.PadPort P d i

def padPeer (p : G.PadEnd P d) : G.PadEnd P d :=
  ⟨P.opposite p.1, ⟨⟨p.2.1.rev.val, by rw [P.factor_opposite]; exact p.2.1.rev.isLt⟩,
    ⟨p.2.2.val, by rw [G.retained_opposite]; exact p.2.2.isLt⟩⟩⟩

theorem padPeer_ne (p : G.PadEnd P d) : G.padPeer P p ≠ p := by
  intro eq
  have fixed : P.opposite p.1 = p.1 := congrArg Sigma.fst eq
  have val : p.2.1.rev.val = p.2.1.val := congrArg (fun q : G.PadEnd P d => q.2.1.val) eq
  have small := p.2.1.isLt
  rw [Fin.val_rev] at val
  have two : P.factor p.1 = 2 := by simp [Parts.factor, fixed]
  omega

private theorem padEnd_ext {p q : G.PadEnd P d} (idx : p.1 = q.1)
    (a : p.2.1.val = q.2.1.val) (b : p.2.2.val = q.2.2.val) : p = q := by
  rcases p with ⟨i, p⟩
  rcases q with ⟨j, q⟩
  change i = j at idx
  subst j
  exact congrArg (Sigma.mk i) (Prod.ext (Fin.ext a) (Fin.ext b))

theorem padPeer_involutive : Function.Involutive (G.padPeer P (d := d)) := by
  intro p
  refine G.padEnd_ext P (p := G.padPeer P (G.padPeer P p)) (q := p) (P.inv _) ?_ rfl
  change P.factor (P.opposite p.1) - (p.2.1.rev.val + 1) = p.2.1.val
  rw [P.factor_opposite, ← Fin.val_rev, Fin.rev_rev]

theorem ports_few (hd : 0 < d) (i : I) : Fintype.card (G.PadPort P d i) < 2 * d := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have lt := Nat.mod_lt (G.retainedPart P i).card hd
  unfold Parts.factor
  split <;> omega

theorem load_ports (reg : ∀ x, G.deg x = d) (i : I) :
    G.partLoad P i + Fintype.card (G.PadPort P d i) = G.padOffset P d i * d := by
  have decomp : G.partLoad P i + Fintype.card (G.PadPort P d i) +
      P.factor i * ((G.retainedPart P i).card / d) * d = (P.part i).card * d := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← G.load_balance P reg i]
    conv => rhs; rw [← Nat.mod_add_div (G.retainedPart P i).card d]
    ring
  rw [padOffset, Nat.sub_mul]
  omega

theorem padOffset_bounds (reg : ∀ x, G.deg x = d) (hd : 0 < d) (i : I) :
    G.partLoad P i ≤ G.padOffset P d i * d ∧
      G.padOffset P d i * d < G.partLoad P i + 2 * d := by
  rw [← G.load_ports P reg]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (G.ports_few P hd i) _⟩

abbrev PadBlank (N d : ℕ) (i : I) := Fin (1000 * N * d -
  ((P.part i).card + Fintype.card (G.PadPort P d i)))

abbrev PadLong (N d : ℕ) (i : I) :=
  (P.part i) ⊕ G.PadPort P d i ⊕ G.PadBlank P N d i

abbrev PadShort (N d : ℕ) (i : I) := Fin (1000 * N * d - G.padOffset P d i)

abbrev PadBlock (N d : ℕ) (i : I) := G.PadLong P N d i ⊕ G.PadShort P N d i

def padDemand (N d : ℕ) (i : I) : G.PadLong P N d i → ℕ
  | .inl x => (G.star (G.keptEdges P) x.val).card
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

theorem padLong_size (r : Ready N d) (bounds : G.PadBounds P N d) (i : I) :
    Fintype.card (G.PadLong P N d i) = 1000 * N * d := by
  have hN : 1 ≤ N := by exact_mod_cast r.scale
  have room : (P.part i).card + 2 * d ≤ 1000 * N * d := by
    calc
      _ ≤ (N + 2) * d + 2 * d := Nat.add_le_add_right (bounds.size i) _
      _ ≤ _ := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right d (by omega)
  have few := G.ports_few P r.pos i
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  omega

theorem padDemand_cap (reg : ∀ x, G.deg x = d) (bounds : G.PadBounds P N d)
    (i : I) (x : G.PadLong P N d i) : (G.padDemand P N d i x : ℝ) ≤ d / 10000 + 1 := by
  rcases x with x | p | b
  · exact (G.kept_cap P reg bounds x.property).trans (le_add_of_nonneg_right (by norm_num))
  · simp [padDemand]
    positivity
  · simp [padDemand]
    positivity

theorem padDemand_total (reg : ∀ x, G.deg x = d) (i : I) :
    (∑ x, G.padDemand P N d i x) = G.padOffset P d i * d := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← G.load_ports P reg i]
  simp [padDemand, partLoad]
  exact sum_attach (P.part i) (fun x => (G.star (G.keptEdges P) x).card)

theorem padBlocks (r : Ready N d) (reg : ∀ x, G.deg x = d) (bounds : G.PadBounds P N d) :
    ∃ J : ∀ i, SimpleGraph (G.PadBlock P N d i), ∀ i, PadSpec N d (G.padDemand P N d i) (J i) := by
  apply Classical.axiomOfChoice
  intro i
  refine pad_ready r (G.padLong_size P r bounds i) (G.padDemand_cap P reg bounds i)
    (G.padDemand_total P reg i) ?_
  rw [G.padLong_size P r bounds i, Fintype.card_fin]

end
end MultiTotal.Graph
