import TotalColoring.DivideFinish
import TotalColoring.KempeLift
import TotalColoring.KempeScheme

/-! A balanced covering and one missing color per waiting vertex.
The selected colors are proper on the waiting graph. For every
weight test, every selected color has load at most k/2. -/

namespace TotalColoring.Kempe

open Finset Oriented.System Divide
open scoped Classical
noncomputable section

variable {V C W I : Type} [Fintype W] [DecidableEq C]
    (J : SimpleGraph W) [DecidableRel J.Adj] (a : I → W → ℝ)

theorem pick_colors {T : Type} [DecidableEq T] (color : W × Fin 2 → C)
    (addr : C → T) (inj : Function.Injective addr)
    (low : ∀ x, (cells (liftGraph J) (addr ∘ color)).degree x ≤ 1) {r : ℝ}
    (cap : ∀ p, ∑ x, paletteTest (liftWeight a) (addr ∘ color) p x ≤ r)
    (nn : ∀ i x, 0 ≤ a i x) :
    ∃ pick : W → Fin 2, (∀ x y, J.Adj x y → color (x,pick x) ≠ color (y,pick y)) ∧
      ∀ i c, (∑ x, if color (x,pick x) = c then a i x else 0) ≤ r := by
  let L := cells (liftGraph J) (addr ∘ color)
  have one (x y z) (h : L.Adj x y) (g : L.Adj x z) : y = z := by
    have small : (L.neighborFinset x).card ≤ 1 :=
      (L.card_neighborFinset_eq_degree x).trans_le (low x)
    exact card_le_one.mp small y ((L.mem_neighborFinset _ _).mpr h) z
      ((L.mem_neighborFinset _ _).mpr g)
  obtain ⟨pick, ok⟩ := LateChoice.two_slots L.Adj (fun _ _ h => h.symm) (fun _ h => h.ne rfl) one
  refine ⟨pick, fun x y h eq => ok x y ⟨h, congrArg addr eq⟩, ?_⟩
  intro i c
  apply le_trans (lift_finish a color pick nn i c)
  apply le_trans _ (cap (i, addr c))
  exact sum_le_sum fun y _ => by simp only [paletteTest, Function.comp_apply, inj.eq_iff, le_refl]

variable [Fintype V] [Fintype C] [Fintype I] {G : SimpleGraph V}
    (parts : Finset (Finset V)) (sep : ∀ S ∈ parts, ∀ T ∈ parts, S ≠ T → Disjoint S T)
    (e : W → V) (inj : Function.Injective e) (out : ∀ x S, S ∈ parts → e x ∉ S)

include sep inj out in
theorem late {n k : ℕ} (size : Fintype.card C = 2 ^ (n + (k + 1) ^ 3)) (hk : 4 * 85 ^ 4 ≤ k)
    {A : ℝ} (hA : 1 ≤ A) (nn : ∀ i x, 0 ≤ a i x)
    (rows : ∀ x, ∑ i, a i x ≤ A) (cap : ∀ i x, a i x ≤ 1 / A)
    (deg : ∀ x, 2 * (J.degree x : ℝ) ≤ k / 4 * 2 ^ n)
    (mass : ∀ i, 2 * (∑ x, a i x) ≤ (k : ℝ) / 4 * 2 ^ n)
    (M : Classes G C) (full : M.covers)
    (two : ∀ x, (univ.filter fun c => M.free c (e x)).card = 2) :
    ∃ (B : Classes G C) (f : W → C), B.covers ∧ Balanced B parts ∧
      (∀ x, B.free (f x) (e x)) ∧ (∀ x y, J.Adj x y → f x ≠ f y) ∧
      ∀ i c, (∑ x, if f x = c then a i x else 0) ≤ (k : ℝ) / 2 := by
  obtain ⟨z⟩ := initial parts sep e M full two
  obtain ⟨addr, last, D⟩ := divisions (G := G) parts sep e inj out size
  obtain ⟨⟨r,t⟩, hr, low, fit⟩ := D.finish (liftGraph J) (liftWeight a) hk hA
    (fun i x => nn i x.1) (fun x => rows x.1) (fun i x => cap i x.1) (0,z) rfl
    (lift_start J a _ deg nn mass)
  change n + (k + 1) ^ 3 = r at hr
  subst r
  obtain ⟨pick, ok, fine⟩ := pick_colors J a t.slots.color _ last low fit nn
  exact ⟨t.A, fun x => t.slots.color (x, pick x), t.full, t.bal,
    fun x => (t.slots.exact_free _ _).mpr ⟨pick x, rfl⟩, ok, fine⟩

end
end TotalColoring.Kempe
