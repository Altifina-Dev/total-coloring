import TotalColoring.HostVirtual

/-!
# Replacement size and the uniform padding theorem

The long side has order `⌈1000 L d⌉`. The bound on nonvirtual degrees
forces the short side to have at least `900 L d` vertices. The same
threshold works for every part of every input graph.
-/

namespace TotalColoring.Host

open SimpleGraph Finset Extraction
open scoped Classical

noncomputable section

def sideOrder (L : ℝ) (d : ℕ) : ℕ := ⌈1000 * L * d⌉₊

variable {L : ℝ} {d : ℕ}

/-- The degree conditions used by all parts at the same scale. -/
structure Ready (L : ℝ) (d : ℕ) : Prop where
  scale : 1 ≤ L
  large : 10000 ≤ d
  budget : Nonempty (Budget (1001 * L) d)

theorem eventually_ready (hL : 1 ≤ L) :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d → Ready L d := by
  obtain ⟨D, hD⟩ := budget_exists (M := 1001 * L) (by linarith)
  exact ⟨max D 10000, fun d hd =>
    ⟨hL, (le_max_right _ _).trans hd, hD d ((le_max_left _ _).trans hd)⟩⟩

theorem Ready.degree (r : Ready L d) : (10000 : ℝ) ≤ d := by
  exact_mod_cast r.large

theorem Ready.pos (r : Ready L d) : 0 < d := lt_of_lt_of_le (by decide) r.large

theorem Ready.order_lower (_r : Ready L d) : 1000 * L * d ≤ (sideOrder L d : ℝ) :=
  Nat.le_ceil _

theorem Ready.order_upper (r : Ready L d) : (sideOrder L d : ℝ) ≤ 1000 * L * d + 1 := by
  have pos : 0 < L := by linarith only [r.scale]
  exact (Nat.ceil_lt_add_one (by positivity)).le

theorem Ready.order_cap (r : Ready L d) : (sideOrder L d : ℝ) ≤ 1001 * L * d := by
  linarith only [r.order_upper, r.degree,
    mul_le_mul_of_nonneg_right r.scale (show 0 ≤ (d : ℝ) by positivity)]

theorem Ready.room (r : Ready L d) {m : ℕ} (size : (m : ℝ) ≤ (L + 2) * d) :
    m + 2 * d ≤ sideOrder L d := by
  have le : (m : ℝ) + 2 * d ≤ sideOrder L d := by
    linarith only [size, r.order_lower, r.degree,
      mul_le_mul_of_nonneg_right r.scale (show 0 ≤ (d : ℝ) by positivity)]
  exact_mod_cast le

variable {X Z : Type} [Fintype X] [Fintype Z] {k : X → ℕ} {a : ℕ}

structure Data (L : ℝ) (d a : ℕ) (k : X → ℕ) : Prop where
  long : Fintype.card X = sideOrder L d
  cap : ∀ x, (k x : ℝ) ≤ d / 10000 + 1
  total : ∑ x, k x = a * d

theorem Data.few (h : Data L d a k) (r : Ready L d) :
    (a : ℝ) ≤ (Fintype.card X : ℝ) / 10 := by
  have bound : (a : ℝ) * d ≤ (Fintype.card X : ℝ) * ((d : ℝ) / 10) := by
    calc
      _ = ∑ x, (k x : ℝ) := by exact_mod_cast h.total.symm
      _ ≤ ∑ _x : X, ((d : ℝ) / 10) := sum_le_sum fun x _ => by
        linarith only [h.cap x, r.degree]
      _ = _ := by simp
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < d by linarith only [r.degree])
  linarith only [bound]

theorem Data.le (h : Data L d a k) (r : Ready L d) : a ≤ Fintype.card X := by
  have le : (a : ℝ) ≤ Fintype.card X := by
    linarith only [h.few r, show 0 ≤ (a : ℝ) by positivity]
  exact_mod_cast le

theorem Data.short_lower (h : Data L d a k) (r : Ready L d)
    (short : Fintype.card Z = Fintype.card X - a) :
    900 * L * d ≤ (Fintype.card Z : ℝ) := by
  rw [short, Nat.cast_sub (h.le r)]
  linarith only [h.few r, r.order_lower, congrArg (Nat.cast : ℕ → ℝ) h.long]

theorem Data.order (h : Data L d a k) (r : Ready L d)
    (short : Fintype.card Z = Fintype.card X - a) :
    (Fintype.card (X ⊕ Z) : ℝ) ≤ 2001 * L * d := by
  rw [Fintype.card_sum, Nat.cast_add, short, Nat.cast_sub (h.le r), h.long]
  linarith only [r.order_upper, r.degree, show 0 ≤ (a : ℝ) by positivity,
    mul_le_mul_of_nonneg_right r.scale (show 0 ≤ (d : ℝ) by positivity)]

/-- The padding lemma, including exact virtual degrees and strict sparsity. -/
theorem padding [DecidableEq Z] (r : Ready L d) (h : Data L d a k)
    (short : Fintype.card Z = Fintype.card X - a) :
    ∃ F : X → Finset Z, Padding L d k F := by
  have hl : (Fintype.card X : ℝ) ≤ 1001 * L * d := h.long ▸ r.order_cap
  have hs : (Fintype.card Z : ℝ) ≤ Fintype.card X := by
    rw [short]
    exact_mod_cast Nat.sub_le _ _
  obtain ⟨b⟩ := r.budget
  apply padding_of_sizes k b r.pos r.scale (hs.trans hl) hl (h.short_lower r short)
  · intro x
    have le : (k x : ℝ) ≤ d := by linarith only [r.degree, h.cap x]
    exact_mod_cast le
  · rw [h.total, short, ← Nat.add_mul, Nat.add_sub_of_le (h.le r)]

theorem Padding.minimum {F : X → Finset Z} (p : Padding L d k F) (r : Ready L d)
    (h : Data L d a k) (v : X ⊕ Z) : 9 / 10 * (d : ℝ) ≤ (virtual F).degree v := by
  cases v with
  | inl x =>
    have eq : ((virtual F).degree (.inl x) : ℝ) + k x = d := by exact_mod_cast p.long x
    linarith only [eq, h.cap x, r.degree]
  | inr z =>
    rw [p.short]
    linarith only [r.degree]

end

end TotalColoring.Host
