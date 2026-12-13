import TotalColoring.HostBoundary

/-!
# Fillers and connectors

Divide the number of retained edges in the core by the degree. Each
unit of the remainder supplies two new incidences in an ordinary core
and one on each side in a paired core. Reversing the first coordinate
pairs the two incidences in an ordinary core. A paired core uses the
same remainder on the opposite side.
-/

namespace TotalColoring.Host.Parts

open SimpleGraph Finset Extraction
open scoped Classical

noncomputable section

variable {I V : Type} (P : Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj]

def offset (d : ℕ) (i : I) := (P.part i).card - P.factor i * (P.retained G i / d)

abbrev Port (d : ℕ) (i : I) :=
  Fin (P.factor i) × Fin (P.retained G i % d)

abbrev End (d : ℕ) := Σ i, P.Port G d i

variable {d : ℕ}

/-- The other end of the unique auxiliary matching edge. -/
def peer (p : P.End G d) : P.End G d :=
  ⟨P.opposite p.1, ⟨⟨p.2.1.rev.val, by rw [P.factor_opposite]; exact p.2.1.rev.isLt⟩,
    ⟨p.2.2.val, by rw [P.retained_opposite]; exact p.2.2.isLt⟩⟩⟩

theorem peer_ne (p : P.End G d) : P.peer G p ≠ p := by
  intro eq
  have fixed : P.opposite p.1 = p.1 := congrArg Sigma.fst eq
  have val : p.2.1.rev.val = p.2.1.val := congrArg (fun q : P.End G d => q.2.1.val) eq
  have small := p.2.1.isLt
  rw [Fin.val_rev] at val
  have two : P.factor p.1 = 2 := by simp [factor, fixed]
  omega

theorem end_ext {p q : P.End G d} (idx : p.1 = q.1)
    (a : p.2.1.val = q.2.1.val) (b : p.2.2.val = q.2.2.val) : p = q := by
  rcases p with ⟨i, p⟩
  rcases q with ⟨j, q⟩
  change i = j at idx
  subst j
  exact congrArg (Sigma.mk i) (Prod.ext (Fin.ext a) (Fin.ext b))

theorem peer_involutive : Function.Involutive (P.peer G (d := d)) := by
  intro p
  refine P.end_ext G (p := P.peer G (P.peer G p)) (q := p) (P.inv _) ?_ rfl
  change P.factor (P.opposite p.1) - (p.2.1.rev.val + 1) = p.2.1.val
  rw [P.factor_opposite, ← Fin.val_rev, Fin.rev_rev]

theorem ports_few (hd : 0 < d) (i : I) : Fintype.card (P.Port G d i) < 2 * d := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have lt := Nat.mod_lt (P.retained G i) hd
  unfold factor
  split <;> omega

variable [Fintype V]

theorem removed_le (reg : G.IsRegularOfDegree d) (hd : 0 < d) (i : I) :
    P.factor i * (P.retained G i / d) ≤ (P.part i).card := by
  apply le_of_mul_le_mul_right _ hd
  calc
    _ = P.factor i * (d * (P.retained G i / d)) := by ring
    _ ≤ P.factor i * P.retained G i := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ ≤ _ := by rw [← P.balance_eq G reg i]; exact Nat.le_add_left _ _

theorem paired_offset (reg : G.IsRegularOfDegree d) (hd : 0 < d) (i : I) :
    P.offset G d i + (P.part (P.opposite i)).card =
      P.offset G d (P.opposite i) + (P.part i).card := by
  have hl := P.removed_le G reg hd i
  have hr := P.removed_le G reg hd (P.opposite i)
  rw [P.factor_opposite, P.retained_opposite] at hr
  simp only [offset, P.factor_opposite, P.retained_opposite]
  omega

theorem load_ports (reg : G.IsRegularOfDegree d) (i : I) :
    P.load G i + Fintype.card (P.Port G d i) = P.offset G d i * d := by
  have decomp : P.load G i + Fintype.card (P.Port G d i) +
      P.factor i * (P.retained G i / d) * d = (P.part i).card * d := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← P.balance_eq G reg i]
    conv => rhs; rw [← Nat.mod_add_div (P.retained G i) d]
    ring
  rw [offset, Nat.sub_mul]
  omega

end

end TotalColoring.Host.Parts
