import MultiDivision.Choice
import MultiTotalNext.FirstContacts
import TotalColoring.KempeMass

/-! The two neighborhood bounds for waiting vertices provide the
degree and contact tests in the binary divisions. -/

namespace MultiTotal.Bits

open Finset Graph TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E Z C : Type} [Fintype V] [Fintype E] [Fintype Z] [Fintype C]
    [DecidableEq C] {G : Graph V E} {H : SimpleGraph Z} [DecidableRel H.Adj]
    {d k n : ℕ} {u β θ ν : ℝ} {O : Finset Z} {L : Finset (Finset Z)}

theorem rows (hd : 0 < d) (hc : First.Contacts H d u O L) (x : Z) :
    ∑ S : L, contactWeight H d L S x ≤ 1 := by
  have pos : 0 < (d : ℝ) := by exact_mod_cast hd
  apply le_of_mul_le_mul_right _ pos
  rw [sum_mul, one_mul]
  simp only [contactWeight, div_mul_cancel₀ _ pos.ne']
  exact (sum_attach L (fun S => degreeTo H S x)).trans_le (hc.row x)

theorem choices (hd : 0 < d) (hc : First.Contacts H d u O L)
    (size : ∀ U ∈ L, U.card ≤ 2*d) (Y : Finset Z)
    (wait : ∀ x, degreeTo H Y x ≤ β^2*d)
    (deg : ∀ x, degreeTo (constraint H d θ O L) Y x ≤ β^2*d)
    (scale : TotalColoring.Kempe.Scale (Fintype.card C) d k n β ν θ)
    (M : G.Painting C) (F : PairedParts V) (e : Z ↪ V)
    (out : ∀ x ∈ Y, ∀ U ∈ F.blocks, e x ∉ U)
    (two : ∀ x ∈ Y, G.deg (e x) + 2 = Fintype.card C) :
    ∃ (B : G.Painting C) (late : ↥Y → C), F.Ready B ∧ F.Balanced B ∧
      (∀ x, ¬ B.hit (late x) (e x.val)) ∧
      (∀ x y, (constraint H d θ O L).Adj x.val y.val → late x ≠ late y) ∧
      ∀ i : L, ∀ c, (∑ x : Y, if late x = c then
        (if degreeTo H i.val x.val / d ≤ θ then degreeTo H i.val x.val / d else 0)
          else 0) ≤ ν / 2 := by
  let J := constraint H d θ O L
  let f (x : Y) := e x.val
  let w (i : L) (x : Y) := contactWeight H d L i x.val
  have inj : Function.Injective f := fun _ _ eq => Subtype.ext (e.injective eq)
  exact light (J.induce (Y : Set Z)) F f inj (fun x => out _ x.property) w scale
    (fun i x => contactWeight_nonneg H d L i x.val) (fun x => rows hd hc x.val)
    (fun x => (induced_degree J Y x).trans_le (deg _))
    (fun i => contactWeight_mass H d L Y i hd (size _ i.property) (sq_nonneg β) (fun v _ => wait v))
    M (fun x => two _ x.property)

end
end MultiTotal.Bits
