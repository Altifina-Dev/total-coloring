import MultiEntry.Odd

/-! A working graph for the first split, with the original
layout, all class identities and the ten comparison bounds
on exactly the same active names. -/

namespace MultiTotal.Entry

open Finset Division Division.Frame
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    {A B D : Finset E}

variable [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    {U F : Type} {H : Graph U F} [Fintype U] [Fintype F] [DecidableRel H.underlying.Adj]
    {n N m : ℕ} {α : ℕ → ℝ} {β γ r a η θ : ℝ} {Y : H.Extraction T.D n N m α r a β γ}
    {L : Y.later.Tests} [Fintype E]

open Layers Prepare TotalColoring.EvenHost

variable {cell : V → Option J} {M D' F' : Finset E}
    {X W : Finset V} {Z : Finset (Finset V)} {c : ℝ}

theorem even_start (lay : T.Layout Y L η θ) (j : ℕ) :
    T.Legal T.A ∧ T.Track T.A T.D j 0 0 :=
  ⟨lay.legal,Division.Frame.initial T (fun x hx => lay.regular x (mem_union.mpr hx))
    j le_rfl le_rfl⟩

def allowance (μ d : ℕ) (η c : ℝ) :=
  (2*η*d + fee μ d η c)/((d-1:ℕ):ℝ)

theorem odd_start (lay : T.Layout Y L η θ) (whole : T.A = univ)
    (mp : 0 < T.μ) (big : 2 ≤ T.D) (small : 8*θ ≤ 1) (en : 0 ≤ η)
    (eq : ∀ x, x ∉ P.W → P.cell x = cell x)
    (bound : ∀ i, (((T.layer T.A T.D).B i).card:ℝ) ≤ c)
    (h : Repair G (P.X ∪ P.W) cell M X Z N T.μ T.D D' F' W) (j : ℕ) :
    ∃ idx : V → Option (Fin p),
      let R := enlarge T (pair V) idx
      let S := active Bool (univ \ (M ∪ D' ∪ F')) W
      R.Layout Y L η θ ∧ R.Legal S ∧
        R.Track S (T.D-1) j (allowance T.μ T.D η c) (5/((T.D-1:ℕ):ℝ)) := by
  let S := univ \ (M ∪ D' ∪ F')
  have sub : S ⊆ T.A := by rw [whole]; exact subset_univ _
  obtain ⟨idx,legal⟩ := enlarge_legal T (pair V) lay mp (lay.legal.mono sub)
  have old := enlarge_layout T (pair V) lay mp idx
  have edit := pair_edit T lay whole en eq bound h idx
  exact ⟨idx,old,legal W (pair_cross W) (fun x y => (pair_mult W x y).trans mp),
    edit.track old small big en j⟩

end
end MultiTotal.Entry
