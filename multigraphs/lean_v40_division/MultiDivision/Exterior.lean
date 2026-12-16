import MultiDivision.Paint
import TotalColoring.KempeContact

/-! A single balanced painting supports the exterior coloring and
all of the exterior exclusion bounds. -/

namespace MultiTotal.Bits

open Finset Graph TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E Z C B : Type} [Fintype V] [Fintype E] [Fintype Z] [Fintype B]
    [DecidableEq C] [DecidableEq B] {G : Graph V E} {H : SimpleGraph Z} [DecidableRel H.Adj]
    {d k n : ℕ} {u β θ ν : ℝ} {O : Finset Z} {L : Finset (Finset Z)}

structure Extended (H : SimpleGraph Z) [DecidableRel H.Adj] (d : ℕ) (θ ν : ℝ)
    (O : Finset Z) (L : Finset (Finset Z)) (paint : Z → Option C)
    (e : Z ↪ V) (A : G.Painting B) (f : ↥O → C ⊕ B) : Prop where
  proper : ∀ x y, (constraint H d θ O L).Adj x.val y.val → f x ≠ f y
  agree : ∀ x c, f x = .inl c ↔ paint x.val = some c
  free : ∀ x c, f x = .inr c → ¬ A.hit c (e x.val)
  light : ∀ i : L, ∀ c, (∑ x : O, if f x = c then
    (if degreeTo H i.val x.val / d ≤ θ then degreeTo H i.val x.val / d else 0)
      else 0) ≤ 2*ν

theorem exterior (hd : 0 < d) (hc : First.Contacts H d u O L)
    (size : ∀ U ∈ L, U.card ≤ 2*d) (paint : Z → Option C)
    (proper : ∀ x y, (constraint H d θ O L).Adj x y → ∀ c,
      ¬(paint x = some c ∧ paint y = some c))
    (old : ∀ c (i : L), ∑ v ∈ O.filter (fun v => paint v = some c),
        (if degreeTo H i.val v / d ≤ θ then degreeTo H i.val v / d else 0) ≤ 2*ν)
    (wait : ∀ x, degreeTo H (waiting O paint) x ≤ β^2*d)
    (deg : ∀ x, degreeTo (constraint H d θ O L) (waiting O paint) x ≤ β^2*d)
    (scale : TotalColoring.Kempe.Scale (Fintype.card B) d k n β ν θ)
    (M : G.Painting B) (F : PairedParts V) (e : Z ↪ V)
    (out : ∀ x ∈ waiting O paint, ∀ U ∈ F.blocks, e x ∉ U)
    (two : ∀ x ∈ waiting O paint, G.deg (e x) + 2 = Fintype.card B) :
    ∃ (A : G.Painting B) (f : ↥O → C ⊕ B), F.Ready A ∧ F.Balanced A ∧
      Extended H d θ ν O L paint e A f := by
  obtain ⟨A, late, ready, bal, free, ok, fine⟩ :=
    choices hd hc size _ wait deg scale M F e out two
  obtain ⟨f, good, agree, more⟩ := extend_labels paint _ proper late ok
  refine ⟨A, f, ready, bal, good, agree, ?_, ?_⟩
  · intro x c hc
    obtain ⟨hx, rfl⟩ := (more x c).mp hc
    exact free ⟨x.val, hx⟩
  · intro i c
    let w (v : Z) := if degreeTo H i.val v / d ≤ θ then degreeTo H i.val v / d else 0
    cases c with
    | inl c => exact (original_weight paint f agree w c).trans_le (old c i)
    | inr c =>
      exact (color_weight paint late f more w c).trans_le
        ((fine i c).trans (by linarith only [scale.pos]))

variable {paint : Z → Option C} {e : Z ↪ V} {A : G.Painting B} {f : ↥O → C ⊕ B}

omit [Fintype Z] [Fintype V] [Fintype E] [Fintype B] in
theorem Extended.excluded (a : Extended H d θ ν O L paint e A f) (hd : 0 < d)
    {S : Finset Z} (hs : S ∈ L) (c : C ⊕ B) {μ : ℝ} (hμ : μ ≤ 1)
    (per : ∀ x ∈ O, degreeTo H S x ≤ (1 - μ) * d) :
    ((S.filter fun v => ∃ x : O, f x = c ∧ H.Adj v x.val).card : ℝ) ≤
      (1 - μ + 2 * ν) * d :=
  contact_bound H hd f a.proper hs c per hμ (a.light ⟨S, hs⟩ c)

end
end MultiTotal.Bits
