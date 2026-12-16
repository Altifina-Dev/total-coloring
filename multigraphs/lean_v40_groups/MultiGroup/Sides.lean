import MultiGroup.Slack

/-!
The signed late incidence count prescribes the difference of the
two side slacks. Its parity fixes the two halves without rounding.
-/

namespace MultiTotal.Group

structure Sides (p z τ : ℕ) (sF : ℤ) (zA zB τA τB : ℕ) : Prop where
  degree : zA + zB = z
  near : |(zA : ℤ) - zB| ≤ 1
  sum : τA + τB = τ
  difference : (τA : ℤ) - τB = -sF - zA + zB
  lowerA : (τ : ℤ) - |sF| - 1 ≤ 2 * (τA : ℤ)
  lowerB : (τ : ℤ) - |sF| - 1 ≤ 2 * (τB : ℤ)
  bigA : p ≤ 5 * τA
  bigB : p ≤ 5 * τB

private theorem halves {τ : ℕ} {a : ℤ} (par : ((τ : ℤ) + a) % 2 = 0)
    (lo : -(τ : ℤ) ≤ a) (hi : a ≤ τ) :
    ∃ x y : ℕ, x + y = τ ∧ (x : ℤ) - y = a := by
  let x := (((τ : ℤ) + a) / 2).toNat
  refine ⟨x,τ - x,?_,?_⟩ <;> unfold x <;> omega

variable {p bA bB z τ zA zB τA τB : ℕ} {θ : ℝ} {s sF : ℤ}

theorem Slack.sides (h : Slack p (bA + bB) θ z τ) (even : Even p)
    (signed : sF = bA - bB - (p : ℤ) * s) (small : 100 * |sF| ≤ p) :
    ∃ zA zB τA τB : ℕ, Sides p z τ sF zA zB τA τB := by
  let a := z / 2
  let b := z - a
  have split : a + b = z := by unfold b a; omega
  have near : |(a : ℤ) - b| ≤ 1 := by rw [abs_le]; unfold b a; omega
  have par : ((τ : ℤ) + (-sF - a + b)) % 2 = 0 := by
    obtain ⟨k,hk⟩ := even
    have mul : (p : ℤ) * s = k * s + k * s := by rw [hk,Nat.cast_add,add_mul]
    have eq := Nat.even_iff.mp h.parity
    omega
  have min : 2 * (p : ℤ) ≤ 5 * ((τ : ℤ) - |sF| - 1) := by
    have big := h.large
    omega
  have left : -(τ : ℤ) ≤ -sF - a + b := by
    have := le_abs_self sF
    obtain ⟨_,bound⟩ := abs_le.mp near
    omega
  have right : -sF - a + b ≤ τ := by
    have := neg_le_abs sF
    obtain ⟨bound,_⟩ := abs_le.mp near
    omega
  obtain ⟨x,y,total,diff⟩ := halves par left right
  have lx : (τ : ℤ) - |sF| - 1 ≤ 2 * (x : ℤ) := by
    have := le_abs_self sF
    obtain ⟨_,bound⟩ := abs_le.mp near
    omega
  have ly : (τ : ℤ) - |sF| - 1 ≤ 2 * (y : ℤ) := by
    have := neg_le_abs sF
    obtain ⟨bound,_⟩ := abs_le.mp near
    omega
  exact ⟨a,b,x,y,split,near,total,diff,lx,ly,by omega,by omega⟩

theorem Sides.remaining (h : Sides p z τ sF zA zB τA τB) {kA kB : ℕ}
    (sizes : (kA : ℤ) - kB = s) (signed : sF = bA - bB - (p : ℤ) * s) :
    kA * p - bA - zA - τA = kB * p - bB - zB - τB := by
  have mul : (p : ℤ) * s = ((kA * p : ℕ) : ℤ) - ((kB * p : ℕ) : ℤ) := by
    rw [← sizes,mul_sub,Nat.cast_mul,Nat.cast_mul,mul_comm (p : ℤ),mul_comm (p : ℤ)]
  have eq := h.difference
  omega

theorem Sides.many (h : Sides p z τ sF zA zB τA τB) {k : ℕ}
    (size : 100 * k ≤ p) : k ≤ τA ∧ k ≤ τB := by
  have a := h.bigA
  have b := h.bigB
  omega

end MultiTotal.Group
