import MultiProjection.Slice
import MultiProjection.Erased

/-! Regular tests and opposite shores on one copy. Both estimates
charge only artificial incidences at vertices of the tests. -/

namespace MultiTotal.Projection

open Finset Division Division.Frame Layers TotalColoring.Split Iteration
open scoped Classical
noncomputable section

private theorem move_abs {x y z a b : ℝ} (h : |x-z| ≤ a) (lo : 0 ≤ y-x)
    (hi : y-x ≤ b) : |y-z| ≤ a+b := by
  rw [show y-z = x-z+(y-x) by ring]
  exact (abs_add_le _ _).trans (add_le_add h (by rwa [abs_of_nonneg lo]))

private theorem move_diff {x y x' y' u v a b c e : ℝ}
    (h : |(x-u)-(x'-v)| ≤ a) (lo : 0 ≤ y-x) (hi : y-x ≤ b)
    (lo' : 0 ≤ y'-x') (hi' : y'-x' ≤ c) (cost : b+c ≤ e) :
    |(y-u)-(y'-v)| ≤ a+e := by
  rw [show (y-u)-(y'-v) = ((x-u)-(x'-v))+((y-x)-(y'-x')) by ring]
  apply (abs_add_le _ _).trans
  refine add_le_add h ((abs_sub _ _).trans ?_)
  rw [abs_of_nonneg lo,abs_of_nonneg lo']
  exact (add_le_add hi hi').trans cost

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    {t s : ℕ} {δ : ℝ}
    {F K : Type} [Fintype F] [Fintype K] [DecidableEq K]
    [DecidableEq ((K × E) ⊕ F)] {B : Graph (K × V) F} {real : F → Prop}
    {lab : (K × V) → F → Fin p → Bool} {virt : Finset F}
    {M : Fin t → Finset ((K × E) ⊕ F)} {D : Fin t → Finset ((K × V) × (K × V))}
    (h : Result (frame T B real lab virt)
      (fun ki : K × I => (L ki.2).map (put ki.1))
      (fun ki : K × I => (Z ki.2).map (put ki.1))
      (fun ki => w ki.2) (repeatTests K H) (active K A univ) (copies K F S) N s b η δ M D)
    (k : K) {q : ℕ}

include h

theorem regular_slice (Y : Finset V) (hy : Y ∈ H)
    (cost : (∑ x ∈ Y, (B.deg (k,x):ℝ)) ≤ Restore.rate T.D N q T.μ δ*Y.card + err T.D) :
    |missing G (fun c => edgeSlice (M c) k) (fun c => pairSlice (D c) k) Y -
      t*((Y.card:ℝ)/T.n)| ≤ regularCost T.D N T.μ t s Y.card δ +
        (Restore.rate T.D N q T.μ δ*Y.card + err T.D) := by
  obtain ⟨lo,hi⟩ := h.pack.slice_missing k Y
  have bound := h.regular _ (repeat_mem hy k)
  rw [card_map] at bound
  exact move_abs bound lo (hi.trans cost)

theorem side_slice (i : I)
    (cost : (∑ x ∈ L i, (B.deg (k,x):ℝ)) + (∑ x ∈ Z i, (B.deg (k,x):ℝ)) ≤
      Switch.unmatched T.D q δ (w i)) :
    |(missing G (fun c => edgeSlice (M c) k) (fun c => pairSlice (D c) k) (L i) -
        t*(((L i).card:ℝ)/T.n)) -
      (missing G (fun c => edgeSlice (M c) k) (fun c => pairSlice (D c) k) (Z i) -
        t*(((Z i).card:ℝ)/T.n))| ≤ sideCost T.D t s δ (w i) +
          Switch.unmatched T.D q δ (w i) := by
  obtain ⟨lo,hi⟩ := h.pack.slice_missing k (L i)
  obtain ⟨lo',hi'⟩ := h.pack.slice_missing k (Z i)
  have bound := h.side (k,i)
  simp only [card_map] at bound
  exact move_diff bound lo hi lo' hi' cost

end
end MultiTotal.Projection
