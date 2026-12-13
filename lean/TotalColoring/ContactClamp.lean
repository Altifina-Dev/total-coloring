import TotalColoring.ContactForce

/-!
# Realizing a forced trial by changing one bit

Pair runs differing only at the specified trial. Their combined mass
is independent of the rate at that trial. Under the forced law all of
this mass is on the successful member of the pair, even when the
unforced trial has rate zero.
-/

namespace TotalColoring.Selection.BitTable

open Finset
noncomputable section

variable {P : Type} [DecidableEq P] {R : ℕ} (p : P) (i : Fin R)

private def setTrial (x : Run P R) (b : Bool) : Run P R :=
  fun q => (fun j => if q = p ∧ j = i then b else (x q).1 j, (x q).2)

def clamp (x : Run P R) : Run P R := setTrial p i x true

theorem clamp_other (x : Run P R) (q : P) (hne : q ≠ p) : clamp p i x q = x q := by
  simp [clamp, setTrial, hne]

theorem clamp_trial (x : Run P R) (j : Fin R) (hne : j ≠ i) :
    (clamp p i x p).1 j = (x p).1 j := by
  simp [clamp, setTrial, hne]

theorem clamp_coin (x : Run P R) (q : P) : (clamp p i x q).2 = (x q).2 := rfl

theorem clamp_live (x : Run P R) : openBefore R (clamp p i x p) :=
  ⟨i, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, by simp [clamp, setTrial]⟩

private theorem set_same (x : Run P R) : setTrial p i x ((x p).1 i) = x := by
  funext q
  apply Prod.ext
  · funext j
    by_cases h : q = p ∧ j = i
    · simp [setTrial, h.1, h.2]
    · simp [setTrial, h]
  · rfl

private theorem set_twice (x : Run P R) (a b : Bool) :
    setTrial p i (setTrial p i x a) b = setTrial p i x b := by
  funext q
  apply Prod.ext
  · funext j
    by_cases h : q = p ∧ j = i <;> simp [setTrial, h]
  · rfl

private def toggle (x : Run P R) := setTrial p i x (!(x p).1 i)

private theorem toggle_twice : Function.Involutive (toggle p i) := by
  intro x
  have bit : (toggle p i x p).1 i = !(x p).1 i := by simp [toggle, setTrial]
  change setTrial p i (toggle p i x) (!(toggle p i x p).1 i) = x
  rw [bit, Bool.not_not, toggle, set_twice, set_same]

variable [Fintype P]

private theorem pair_sum (f : Run P R → ℝ) :
    (∑ x : Run P R, (f (setTrial p i x true) + f (setTrial p i x false))) =
      2 * ∑ x, f x := by
  have eq (x : Run P R) :
      f (setTrial p i x true) + f (setTrial p i x false) = f x + f (toggle p i x) := by
    have same := set_same p i x
    unfold toggle
    cases bit : (x p).1 i <;> rw [bit] at same
    · rw [same, add_comm]
      rfl
    · rw [same]
      rfl
  have perm : (∑ x, f (toggle p i x)) = ∑ x, f x := by
    apply sum_bij' (fun x _ => toggle p i x) (fun x _ => toggle p i x)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (fun x _ => toggle_twice p i x) (fun x _ => toggle_twice p i x)
    exact fun _ _ => rfl
  simp_rw [eq]
  rw [sum_add_distrib, perm, two_mul]

variable (B : BitTable P R)

private def rest (x : Run P R) :=
  ((∏ j ∈ univ.erase i, bitMass (B.rate p j) ((x p).1 j)) *
    ∏ j, bitMass (B.keep p j) ((x p).2 j)) *
    ∏ q ∈ univ.erase p, B.source.atom q (x q)

private theorem set_mass (x : Run P R) (b : Bool) :
    B.source.law.mass (setTrial p i x b) = bitMass (B.rate p i) b * B.rest p i x := by
  have rows : (∏ q ∈ univ.erase p, B.source.atom q (setTrial p i x b q)) =
      ∏ q ∈ univ.erase p, B.source.atom q (x q) := by
    apply prod_congr rfl
    intro q hq
    simp [setTrial, (mem_erase.mp hq).1]
  have bits : (∏ j ∈ univ.erase i, bitMass (B.rate p j) ((setTrial p i x b p).1 j)) =
      ∏ j ∈ univ.erase i, bitMass (B.rate p j) ((x p).1 j) := by
    apply prod_congr rfl
    intro j hj
    simp [setTrial, (mem_erase.mp hj).1]
  have bit : (setTrial p i x b p).1 i = b := by simp [setTrial]
  change (∏ q, B.source.atom q (setTrial p i x b q)) = _
  rw [← mul_prod_erase _ (fun q => B.source.atom q (setTrial p i x b q)) (mem_univ p), rows]
  change ((∏ j, bitMass (B.rate p j) ((setTrial p i x b p).1 j)) *
    ∏ j, bitMass (B.keep p j) ((x p).2 j)) * _ = _
  rw [← mul_prod_erase _ (fun j => bitMass (B.rate p j) ((setTrial p i x b p).1 j))
    (mem_univ i), bits, bit, rest]
  ring

private theorem force_rest (x : Run P R) : (B.force p i).rest p i x = B.rest p i x := by
  have rows : (∏ q ∈ univ.erase p, (B.force p i).source.atom q (x q)) =
      ∏ q ∈ univ.erase p, B.source.atom q (x q) :=
    prod_congr rfl fun q hq => B.force_else p i (mem_erase.mp hq).1 _
  have bits : (∏ j ∈ univ.erase i, bitMass ((B.force p i).rate p j) ((x p).1 j)) =
      ∏ j ∈ univ.erase i, bitMass (B.rate p j) ((x p).1 j) := by
    apply prod_congr rfl
    intro j hj
    simp [force, clampRate, (mem_erase.mp hj).1]
  rw [rest, rest, rows, bits]
  rfl

theorem clamp_avg (B : BitTable P R) (p : P) (i : Fin R) (f : Run P R → ℝ) :
    (B.force p i).source.law.avg f = B.source.law.avg (fun x => f (clamp p i x)) := by
  let F (x : Run P R) := (B.force p i).source.law.mass x * f x
  let H (x : Run P R) := B.source.law.mass x * f (clamp p i x)
  change (∑ x, F x) = ∑ x, H x
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [← pair_sum p i F, ← pair_sum p i H]
  apply sum_congr rfl
  intro x _
  have forced : (B.force p i).rate p i = 1 := by simp [force, clampRate]
  simp only [F, H, clamp, set_twice, set_mass, force_rest, forced, bitMass,
    Bool.false_eq_true, ↓reduceIte]
  ring

end
end TotalColoring.Selection.BitTable
