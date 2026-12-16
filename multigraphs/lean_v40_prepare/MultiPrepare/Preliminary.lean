import MultiComparison.Theorem
import TotalColoring.EvenHostPowers

/-!
Count only unmatched regular vertices in the preliminary matching.
For a test of size at most D, its contribution from the uniform
miss rate is at most one.
-/

namespace MultiTotal.Prepare

open Finset Division Division.Frame TotalColoring.EvenHost TotalColoring.Split
open scoped Classical

variable {V E J C U B : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    [Fintype U] {H : Graph U B} [Fintype B] [DecidableRel H.underlying.Adj]
    {n N m : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ} [Fintype E] [Fintype J] {j : ℕ} {b η : ℝ}
    {Y : H.Extraction T.D n N m α r a β γ} {L : Y.later.Tests}
    [Fintype C] [DecidableEq C] {θ z : ℝ} {u l : ℕ} {F : Finset (Finset V)}

theorem first (h : T.Layout Y L η θ) (v : T.Values N j b η β)
    (s : Parameters T.μ N j T.g b η θ z β γ)
    (q : StageScale p u T.μ N j T.D l T.g b η θ z β)
    (degree : H.delta = T.D) (reg : ∀ x, H.deg x = T.D) (odd : H.OddCuts)
    (tests : T.Tests u N F ∅ ∅) (size : ∀ S ∈ F, S.card ≤ T.D)
    (sub : ∀ S ∈ F, S ⊆ P.X ∪ P.W) :
    ∃ M ⊆ T.A, ∃ X ⊆ P.X ∪ P.W, G.Matching M ∧
      (∀ x ∈ P.X ∪ P.W, x ∈ X ↔ G.star M x = ∅) ∧
      ∀ S ∈ F, ((X ∩ S).card:ℝ) ≤ 18*error T.D := by
  obtain ⟨M, inside, thin, bound⟩ := h.preliminary v s q degree reg odd tests
  let X := (P.X ∪ P.W).filter fun x => G.star M x = ∅
  have mem (x : V) (hx : x ∈ P.X ∪ P.W) : x ∈ X ↔ G.star M x = ∅ := by
    simp [X, hx]
  refine ⟨M, inside, X, filter_subset _ _, thin, mem, ?_⟩
  intro S hs
  have count : ((X ∩ S).card:ℝ) = TotalColoring.Round.losses (G.view M) S := by
    unfold TotalColoring.Round.losses
    apply congrArg (fun A : Finset V => (A.card:ℝ))
    ext x
    simp only [X, mem_inter, mem_filter, G.view_free]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨sub S hs h.1,h.2⟩,h.1⟩⟩
  have dp := (q.ok T rfl rfl rfl v).1.dp
  have dn : T.D ≤ T.n := (Nat.le_mul_of_pos_left _ s.np).trans_eq v.size.symm
  have small : (S.card:ℝ)/T.n ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (dp.trans_le dn))).mpr (Nat.cast_le.mpr ((size S hs).trans dn))
  have one : 1 ≤ err T.D := by simpa [err] using err_mono dp
  rw [count]
  change _ ≤ 18*err T.D
  linarith only [bound S hs (sub S hs), small, one]

end MultiTotal.Prepare
