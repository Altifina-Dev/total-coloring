import MultiMain.RestoreLayout
import TotalColoring.SplitError

/-! The four incidence tests of Lemma 7.6. A paired or large block
does not receive any replacements. On a small ordinary block the cost
of the short targets is paid from the reserve budget for that block. -/

namespace MultiTotal.Protect

open Finset TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E B J U K : Type} {G : Graph V E} {D : PadLayout G B}
    {H L : Finset V} {f : V → ℕ} {d N : ℕ} {θ θ₁ γ η : ℝ}
    {Y : J → Finset V} {P : U → Finset V} {X : K → Finset V} {paired small : U → Prop}

structure Conditions (D : PadLayout G B) (H L : Finset V) (f : V → ℕ)
    (d N : ℕ) (θ θ₁ η : ℝ) (Y : J → Finset V) (P : U → Finset V)
    (X : K → Finset V) (paired small : U → Prop) : Prop where
  single : ∀ j, ∃ b, ∀ x ∈ Y j, x ∈ D.short → D.block x = b
  low : ∀ j, ∑ x ∈ (Y j).filter (fun x => x ∉ H ∧ x ∉ L), (f x : ℝ) ≤ 4*θ*d
  under : ∀ j, ∑ x ∈ (Y j).filter (fun x => x ∈ L), (f x : ℝ) ≤ 13*θ₁*d
  clear : ∀ i, paired i ∨ ¬ small i →
    ∀ x ∈ P i, x ∈ D.short → ∀ y ∈ L, D.block y ≠ D.block x
  same : ∀ i, small i → ∃ b, ∀ x ∈ P i, x ∈ D.short → D.block x = b
  tight : ∀ i, paired i ∨ small i → ∑ x ∈ P i, (f x : ℝ) ≤ 6*η*d + err d
  loose : ∀ i, ¬ paired i → ¬ small i → ∑ x ∈ P i, (f x : ℝ) ≤ 7*((N:ℝ)+2)*d
  away : ∀ k, ∀ x ∈ X k, x ∉ D.short
  cap : ∀ k, ∑ x ∈ X k, (f x : ℝ) ≤ 6*(X k).card + err d

structure Bounds (q : V → ℕ) (d N : ℕ) (θ θ₁ γ η : ℝ)
    (Y : J → Finset V) (P : U → Finset V) (X : K → Finset V) (paired : U → Prop) : Prop where
  neighborhood : ∀ j, ∑ x ∈ Y j, (q x : ℝ) ≤ (4*θ+13*θ₁)*d + (24*η*d+10*err d)/(θ*γ)
  paired_pad : ∀ i, paired i → ∑ x ∈ P i, (q x : ℝ) ≤ 6*η*d + err d
  ordinary : ∀ i, ¬ paired i → ∑ x ∈ P i, (q x : ℝ) ≤ 7*((N:ℝ)+2)*d
  exceptional : ∀ k, ∑ x ∈ X k, (q x : ℝ) ≤ 6*(X k).card + err d

def layerTests (T : J → Finset V) (i : Bool) (j : J) :=
  T j ×ˢ ({i} : Finset Bool)

private theorem same_layer (T : J → Finset V) (i : Bool) (j : J)
    (one : ∃ b, ∀ x ∈ T j, x ∈ D.short → D.block x = b) :
    ∃ b, ∀ x ∈ layerTests T i j, x ∈ D.doubled.short → D.doubled.block x = b := by
  obtain ⟨b,hb⟩ := one
  refine ⟨(i,b), ?_⟩
  intro x hx sh
  obtain ⟨hx,hi⟩ := mem_product.mp hx
  exact Prod.ext (mem_singleton.mp hi) (hb _ hx (mem_product.mp sh).1)

theorem Conditions.layer (c : Conditions D H L f d N θ θ₁ η Y P X paired small) (i : Bool) :
    Conditions D.doubled (H ×ˢ univ) (L ×ˢ univ) (fun x => f x.1) d N θ θ₁ η
      (layerTests Y i) (layerTests P i) (layerTests X i) paired small := by
  refine ⟨fun j => same_layer Y i j (c.single j), ?_, ?_, ?_,
    fun j hj => same_layer P i j (c.same j hj), ?_, ?_, ?_, ?_⟩
  · intro j
    simpa [sum_filter, layerTests, sum_product] using c.low j
  · intro j
    simpa [sum_filter, layerTests, sum_product] using c.under j
  · intro j hj x hx sh y hy eq
    exact c.clear j hj x.1 (mem_product.mp hx).1 (mem_product.mp sh).1
      y.1 (mem_product.mp hy).1 (congrArg Prod.snd eq)
  · intro j hj
    simpa [layerTests, sum_product] using c.tight j hj
  · intro j hj big
    simpa [layerTests, sum_product] using c.loose j hj big
  · intro k x hx sh
    exact c.away k x.1 (mem_product.mp hx).1 (mem_product.mp sh).1
  · intro k
    simpa [layerTests, sum_product] using c.cap k

theorem Bounds.project {q : V × Bool → ℕ} {i : Bool}
    (b : Bounds q d N θ θ₁ γ η (layerTests Y i) (layerTests P i) (layerTests X i) paired) :
    Bounds (fun x => q (x,i)) d N θ θ₁ γ η Y P X paired := by
  constructor
  · intro j
    simpa [layerTests, sum_product] using b.neighborhood j
  · intro j hj
    simpa [layerTests, sum_product] using b.paired_pad j hj
  · intro j hj
    simpa [layerTests, sum_product] using b.ordinary j hj
  · intro k
    simpa [layerTests, sum_product] using b.exceptional k

end
end MultiTotal.Protect
