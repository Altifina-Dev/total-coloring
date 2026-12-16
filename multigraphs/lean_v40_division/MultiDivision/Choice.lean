import MultiDivision.Scheme
import TotalColoring.KempeLight

/-! Division of the palette with a named multigraph as the
object being recolored. The graph constraining vertex choices
is a separate simple graph on the waiting vertices. -/

namespace MultiTotal.Bits

open Finset Graph TotalColoring
open TotalColoring.Kempe (pick_colors liftGraph liftWeight lightWeight light_budget
  light_rescale lift_start)
open scoped Classical
noncomputable section

variable {V E C W I : Type} [Fintype W] [DecidableEq C]
    (J : SimpleGraph W) [DecidableRel J.Adj] (a : I → W → ℝ)
    [Fintype V] [Fintype E] [Fintype C] [Fintype I] {G : Graph V E}
    (F : PairedParts V) (e : W → V) (inj : Function.Injective e)
    (out : ∀ x S, S ∈ F.blocks → e x ∉ S)

include inj out in
theorem late {n k : ℕ} (size : Fintype.card C = 2 ^ (n + (k + 1) ^ 3)) (hk : 4 * 85 ^ 4 ≤ k)
    {A : ℝ} (hA : 1 ≤ A) (nn : ∀ i x, 0 ≤ a i x)
    (rows : ∀ x, ∑ i, a i x ≤ A) (cap : ∀ i x, a i x ≤ 1 / A)
    (deg : ∀ x, 2 * (J.degree x : ℝ) ≤ k / 4 * 2 ^ n)
    (mass : ∀ i, 2 * (∑ x, a i x) ≤ (k : ℝ) / 4 * 2 ^ n)
    (M : G.Painting C) (two : ∀ x, G.deg (e x) + 2 = Fintype.card C) :
    ∃ (B : G.Painting C) (f : W → C), F.Ready B ∧ F.Balanced B ∧
      (∀ x, ¬ B.hit (f x) (e x)) ∧ (∀ x y, J.Adj x y → f x ≠ f y) ∧
      ∀ i c, (∑ x, if f x = c then a i x else 0) ≤ (k : ℝ) / 2 := by
  obtain ⟨z⟩ := initial F e M two
  obtain ⟨addr, last, D⟩ := divisions (G := G) F e inj out size
  obtain ⟨⟨r,t⟩, hr, low, fit⟩ := D.finish (liftGraph J) (liftWeight a) hk hA
    (fun i x => nn i x.1) (fun x => rows x.1) (fun i x => cap i x.1) (0,z) rfl
    (lift_start J a _ deg nn mass)
  change n + (k + 1) ^ 3 = r at hr
  subst r
  obtain ⟨pick, ok, fine⟩ := pick_colors J a t.slots.color _ last low fit nn
  exact ⟨t.A, fun x => t.slots.color (x, pick x), t.bal, F.balanced t.bal,
    fun x => (t.slots.exact_free _ _).mpr ⟨pick x, rfl⟩, ok, fine⟩

variable (weight : I → W → ℝ)

include inj out in
theorem light {n k d : ℕ} {β ν θ : ℝ} (t : Kempe.Scale (Fintype.card C) d k n β ν θ)
    (nn : ∀ i x, 0 ≤ weight i x) (rows : ∀ x, ∑ i, weight i x ≤ 1)
    (deg : ∀ x, (J.degree x : ℝ) ≤ β ^ 2 * d)
    (mass : ∀ i, ∑ x, weight i x ≤ 2 * β ^ 2 * d)
    (M : G.Painting C) (two : ∀ x, G.deg (e x) + 2 = Fintype.card C) :
    ∃ (B : G.Painting C) (f : W → C), F.Ready B ∧ F.Balanced B ∧
      (∀ x, ¬ B.hit (f x) (e x)) ∧ (∀ x y, J.Adj x y → f x ≠ f y) ∧
      ∀ i c, (∑ x, if f x = c then (if weight i x ≤ θ then weight i x else 0)
        else 0) ≤ ν / 2 := by
  have hk : 1 ≤ k := le_trans (by decide) t.hk
  have pal := t.palette
  rw [t.size, Nat.cast_pow, Nat.cast_ofNat] at pal
  obtain ⟨le, lo, row, cap, degree, total⟩ := light_budget J weight k ν θ (n := n)
    hk t.pos t.small t.hb t.height t.tiny pal nn rows deg mass
  obtain ⟨B, f, ready, bal, free, ok, fine⟩ := late J (lightWeight weight k ν θ)
    F e inj out (n := n) t.size t.hk le lo row cap degree total M two
  exact ⟨B, f, ready, bal, free, ok, fun i c =>
    light_rescale weight k ν θ hk t.pos f i c (fine i c)⟩

end
end MultiTotal.Bits
