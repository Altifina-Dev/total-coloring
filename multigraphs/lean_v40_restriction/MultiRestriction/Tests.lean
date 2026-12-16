import MultiRestriction.Data
import MultiIteration.Regular
import MultiProjection.Slice

/-! The numerical tests on a chosen copy refer to exactly its
mapped sets. Virtual slots remain counted at each of their endpoints. -/

namespace MultiTotal.Restriction

open Finset Division Division.Frame Layers TotalColoring.Split Iteration Projection
open scoped Classical
noncomputable section

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    {t s : ℕ} {δ : ℝ} {M : Fin t → Finset E} {D F : Fin t → Finset (V × V)}

theorem results [DecidableEq E] (h : Result T L Z w H A S N s b η δ M D) :
    Tests T L Z w H N s t b η δ (missing G M D) :=
  ⟨h.regular,h.side,h.total,h.gap⟩

variable {K B : Type} [Fintype K] [DecidableEq K] {J' : Graph (K × V) B}
    {real : B → Prop} {lab : (K × V) → B → Fin p → Bool} {virt : Finset B}

theorem Tests.restrict {u : Finset (K × V) → ℝ}
    (h : Tests (frame T J' real lab virt)
      (fun ki : K × I => (L ki.2).map (put ki.1))
      (fun ki : K × I => (Z ki.2).map (put ki.1))
      (fun ki => w ki.2) (repeatTests K H) N s t b η δ u) (k : K) :
    Tests T L Z w H N s t b η δ (fun Y => u (Y.map (put k))) := by
  constructor
  · intro Y hy
    have e := h.regular _ (repeat_mem hy k)
    rw [card_map] at e
    exact e
  · intro i
    have e := h.side (k,i)
    simp only [card_map] at e
    exact e
  · intro i
    have e := h.total (k,i)
    rw [plan_part,plan_part] at e
    exact e
  · intro i hi
    have e := h.gap (k,i) (by rw [plan_part,map_nonempty]; exact hi)
    rw [plan_part,plan_part] at e
    exact e

omit [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] in
theorem used_vertical [DecidableEq ((K × E) ⊕ B)] [Fintype B]
    (G : Graph V E) (J' : Graph (K × V) B) (R : Fin t → Finset ((K × E) ⊕ B))
    (y : K × V) :
    used (graph G J') R (vertical E univ) y =
      ∑ c, ((J'.star (R c).toRight y).card:ℝ) := by
  refine sum_congr rfl fun c _ => ?_
  have eq : R c ∩ vertical (K := K) E (univ : Finset B) =
      vertical E (R c).toRight := by
    ext e
    cases e <;> simp
  rw [eq,star_vertical]
  simp [vertical]

end
end MultiTotal.Restriction
