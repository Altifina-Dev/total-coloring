import MultiTotalNext.RoundReserve

/-! A class and its complement in the same factor. Before trimming
is charged, their errors are negatives of one another, since the total
degree of the selected piece is the exact dyadic share. Trimming can
increase the deficit but cannot increase the upper error. -/

namespace MultiTotal.Factor

open Finset TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I : Type} [DecidableEq I] {G : Graph V E}
    {lab : V → E → I} {A T R : Finset E} {t j k N : ℕ}

def flag (lab : V → E → I) (q : I) (x : V) (e : E) := decide (lab x e = q)

theorem flag_class (G : Graph V E) (lab : V → E → I) (q : I) (A : Finset E) (x : V) :
    classCount G (flag lab q) A x true = classCount G lab A x q := by
  simp [classCount, flag]

theorem flag_sum (G : Graph V E) (lab : V → E → I) (q : I) (A : Finset E) (x : V) :
    (classCount G (flag lab q) A x false : ℝ) + classCount G (flag lab q) A x true =
      (G.star A x).card := by
  rw [← Nat.cast_add, Nat.cast_inj]
  simpa [classCount] using card_filter_add_card_filter_not
    (s := G.star A x) (fun e => flag lab q x e = false)

def Sharp (G : Graph V E) (A R : Finset E) (lab : V → E → I) (j : ℕ) : Prop :=
  ∀ q x b,
    let δ := (classCount G (flag lab q) R x b : ℝ) - share j * classCount G (flag lab q) A x b
    (-4 ≤ δ ∧ δ ≤ 2)

theorem Sharp.abs (s : Sharp G A R lab j) (q : I) (x : V) (b : Bool) :
    |(classCount G (flag lab q) R x b : ℝ) - share j * classCount G (flag lab q) A x b| ≤ 4 :=
  abs_le.mpr ⟨(s q x b).1, (s q x b).2.trans (by norm_num)⟩

theorem Sharp.classes (s : Sharp G A R lab j) (x : V) (q : I) :
    |(classCount G lab R x q : ℝ) - share j * classCount G lab A x q| ≤ 4 := by
  simpa only [flag_class] using s.abs q x true

theorem Sharp.upper (s : Sharp G A R lab j) (x : V) (q : I) :
    (classCount G lab R x q : ℝ) - share j * classCount G lab A x q ≤ 2 := by
  simpa only [flag_class] using (s q x true).2

variable [Fintype E] [DecidableEq E]

theorem Piece.flags (p : Piece G lab T R j k N)
    (rt : ∀ x, (G.star T x).card = 2^j*k) (q : I) (x : V) (b : Bool) :
    |(classCount G (flag lab q) R x b : ℝ) - share j * classCount G (flag lab q) T x b| ≤ 2 := by
  have one : |(classCount G (flag lab q) R x true : ℝ) -
      share j * classCount G (flag lab q) T x true| ≤ 2 := by
    simpa only [flag_class, share, div_eq_mul_inv, one_mul, mul_comm] using p.classes x q
  cases b
  · have eq : ((G.star R x).card : ℝ) = share j * (G.star T x).card := by
      rw [p.reg, rt, share]
      push_cast
      field_simp
    rw [← flag_sum G lab q R x, ← flag_sum G lab q T x] at eq
    obtain ⟨lo,hi⟩ := abs_le.mp one
    exact abs_le.mpr ⟨by linarith only [lo,hi,eq],by linarith only [lo,hi,eq]⟩
  · exact one

theorem Piece.sharp (p : Piece G lab T R j k N) (sub : T ⊆ A)
    (reg : ∀ x, (G.star A x).card = t) (rt : ∀ x, (G.star T x).card = 2^j*k)
    (hi : t < 2^j*(k+2)) : Sharp G A R lab j := by
  intro q x b
  obtain ⟨sm,bound⟩ := class_sub G sub (flag lab q) x b
  have cap : classCount G (flag lab q) A x b ≤ classCount G (flag lab q) T x b + 2*2^j := by
    rw [reg, rt] at bound
    rw [Nat.mul_add] at hi
    omega
  have wide : (classCount G (flag lab q) A x b : ℝ) ≤
      classCount G (flag lab q) T x b + 2*2^j := by exact_mod_cast cap
  have sp : 0 ≤ share j := by unfold share; positivity
  have lo := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr sm) sp
  have up := mul_le_mul_of_nonneg_left wide sp
  have cost : share j * (2 * 2 ^ j) = 2 := by unfold share; field_simp
  obtain ⟨a,c⟩ := abs_le.mp (p.flags rt q x b)
  constructor <;> linarith only [lo,up,cost,a,c]

end
end MultiTotal.Factor
