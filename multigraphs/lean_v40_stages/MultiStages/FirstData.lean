import MultiStages.Tests

/-! The subsets in the first step of Lemma 7.6 live in the original
vertex type. Auxiliary short-side vertices make no contribution to f.
For each neighborhood retain its low and undersized portions separately. -/

namespace MultiTotal.Protect

open Finset TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I J B K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
    [Fintype B] [Fintype K]

structure FirstData (G : Graph V E) (I J B K : Type)
    [Fintype I] [Fintype J] [Fintype B] [Fintype K]
    (d N p : ℕ) (θ θ₁ η : ℝ) where
  S : I → Finset V
  high : Finset V
  low : J → Finset V
  under : J → Finset V
  pad : B → Finset V
  small : B → Prop
  X : K → Finset V
  reg : ∀ v, G.deg v = d
  mu : G.mu ≤ 2
  sep : ∀ i j, i ≠ j → Disjoint (S i) (S j)
  big : ∀ i, 49/100*(d:ℝ) ≤ (S i).card
  size : ∀ i, (S i).card ≤ d
  cut : ∀ i, ((G.boundary (S i)).card:ℝ) ≤ η*d^2
  boundary : ∀ i, ∀ x ∈ S i, ((G.star (G.boundary (S i)) x).card:ℝ) ≤ 2*θ₁*d
  out : ∀ x ∈ high, ∀ i, x ∉ S i
  low_size : ∀ j, (low j).card ≤ d
  low_load : ∀ x, (univ.filter fun j => x ∈ low j).card ≤ d
  away : ∀ j, ∀ x ∈ low j, ∀ i, x ∉ S i
  few : ∀ j, ∀ x ∈ low j, G.edgeTo (univ.biUnion S) x ≤ θ*d
  under_size : ∀ j, (under j).card ≤ d
  under_load : ∀ x, (univ.filter fun j => x ∈ under j).card ≤ d
  inside : ∀ j, ∀ x ∈ under j, ∃ i, x ∈ S i
  dis : ∀ i j, i ≠ j → Disjoint (pad i) (pad j)
  compat : ∀ j i, pad j = S i ∨ Disjoint (pad j) (S i)
  pad_size : ∀ j, (pad j).card ≤ (N+2)*d
  pad_cut : ∀ j, small j → ((G.boundary (pad j)).card:ℝ) ≤ η*d^2
  x_size : ∀ j, (X j).card ≤ d
  x_load : ∀ x, (univ.filter fun j => x ∈ X j).card ≤ d^p

variable {G : Graph V E} {d N p : ℕ} {θ θ₁ η : ℝ}

structure FirstData.Protected (D : FirstData G I J B K d N p θ θ₁ η)
    (F : Finset E) (f : V → ℕ) : Prop where
  quota : ∀ i, Graph.quota d (D.S i) ≤ (F ∩ G.boundary (D.S i)).card
  charge : ∀ x, (G.star F x).card ≤ f x
  names : ∀ e ∈ F, ∃ i, e ∈ G.boundary (D.S i)
  single : ∀ x, (f x:ℝ) ≤ 2*(Real.log d)^2
  low : ∀ j, ∑ x ∈ D.low j, (f x:ℝ) ≤ 4*θ*d
  core : ∀ j, ∑ x ∈ D.under j, (f x:ℝ) ≤ 13*θ₁*d
  pad : ∀ j, ∑ x ∈ D.pad j, (f x:ℝ) ≤
    if D.small j then 6*η*d + err d else 7*((N:ℝ)+2)*d
  exceptional : ∀ j, ∑ x ∈ D.X j, (f x:ℝ) ≤ 6*(D.X j).card + err d
  weighted : ∀ i, ∑ x ∈ D.high, G.edgeTo (D.S i) x / d * f x ≤ 3*η*d + err d

end
end MultiTotal.Protect
