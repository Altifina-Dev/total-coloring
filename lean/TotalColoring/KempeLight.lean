import TotalColoring.KempeLate
import TotalColoring.KempeBudget

/-! The late palette, with contact weights in their original units. -/

namespace TotalColoring.Kempe

open Finset Oriented.System
open scoped Classical

variable {V C W I : Type} [Fintype W] [DecidableEq C]
    (J : SimpleGraph W) [DecidableRel J.Adj] (weight : I → W → ℝ)
    [Fintype V] [Fintype C] [Fintype I] {G : SimpleGraph V}
    (parts : Finset (Finset V)) (sep : ∀ S ∈ parts, ∀ T ∈ parts, S ≠ T → Disjoint S T)
    (e : W → V) (inj : Function.Injective e) (out : ∀ x S, S ∈ parts → e x ∉ S)

structure Scale (p d k n : ℕ) (β ν θ : ℝ) : Prop where
  size : p = 2 ^ (n + (k + 1) ^ 3)
  hk : 4 * 85 ^ 4 ≤ k
  pos : 0 < ν
  small : ν ≤ 1
  hb : 0 < β
  height : θ ≤ (ν / (k : ℝ)) ^ 2
  tiny : β ≤ (10 : ℝ) ^ (-13 : ℤ) * ν / (512 * 2 ^ ((k + 1) ^ 3))
  palette : (10 : ℝ) ^ (-13 : ℤ) * β * d / 32 ≤ p

include sep inj out in
theorem light {n k d : ℕ} {β ν θ : ℝ} (t : Scale (Fintype.card C) d k n β ν θ)
    (nn : ∀ i x, 0 ≤ weight i x) (rows : ∀ x, ∑ i, weight i x ≤ 1)
    (deg : ∀ x, (J.degree x : ℝ) ≤ β ^ 2 * d)
    (mass : ∀ i, ∑ x, weight i x ≤ 2 * β ^ 2 * d)
    (M : Classes G C) (full : M.covers)
    (two : ∀ x, (univ.filter fun c => M.free c (e x)).card = 2) :
    ∃ (B : Classes G C) (f : W → C), B.covers ∧ Balanced B parts ∧
      (∀ x, B.free (f x) (e x)) ∧ (∀ x y, J.Adj x y → f x ≠ f y) ∧
      ∀ i c, (∑ x, if f x = c then (if weight i x ≤ θ then weight i x else 0)
        else 0) ≤ ν / 2 := by
  have hk : 1 ≤ k := le_trans (by decide) t.hk
  have pal := t.palette
  rw [t.size, Nat.cast_pow, Nat.cast_ofNat] at pal
  obtain ⟨le, lo, row, cap, degree, total⟩ := light_budget J weight k ν θ (n := n)
    hk t.pos t.small t.hb t.height t.tiny pal nn rows deg mass
  obtain ⟨B, f, cover, bal, free, ok, fine⟩ := late J (lightWeight weight k ν θ)
    parts sep e inj out (n := n) t.size t.hk le lo row cap degree total M full two
  exact ⟨B, f, cover, bal, free, ok, fun i c =>
    light_rescale weight k ν θ hk t.pos f i c (fine i c)⟩

end TotalColoring.Kempe
