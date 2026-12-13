import TotalColoring.ReturnEnergyTriple
import TotalColoring.KernelInput

/-! A row estimate on the vector of miss counts persists
under every further jump. -/

namespace TotalColoring.StoppedWalk.Kernel

open Finset Matrix
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (h : Kernel A)

include h

theorem weighted (S : Finset V) (a : V → ℝ) {u : ℝ} (un : 0 ≤ u)
    (bound : ∀ x, ∑ y ∈ S, A x y * a y ≤ u)
    {k : ℕ} (kp : 1 ≤ k) (x : V) :
    ∑ y ∈ S, (A ^ k) x y * a y ≤ u := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le kp
  rw [add_comm, pow_succ]
  simp only [Matrix.mul_apply, sum_mul]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_of_le_one_left un ((h.power i).row x))
  rw [sum_mul]
  refine sum_le_sum fun z _ => ?_
  simp only [mul_assoc, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (bound z) ((h.power i).nn x z)

theorem weighted_mask (S : Finset V) (a : V → ℝ) (nn : ∀ y, 0 ≤ a y)
    {u : ℝ} (un : 0 ≤ u) (bound : ∀ x, ∑ y ∈ S, A x y * a y ≤ u)
    {k : ℕ} (kp : 1 ≤ k) (x : V) {t : ℝ} (tn : 0 ≤ t)
    (f : V → ℝ) (le : ∀ y, f y ≤ t * (A ^ k) x y) :
    ∑ y ∈ S, f y * a y ≤ t * u := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.weighted S a un bound kp x) tn)
  rw [mul_sum]
  exact sum_le_sum fun y _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le y) (nn y)

end TotalColoring.StoppedWalk.Kernel

namespace TotalColoring.Host.Parts.WalkInput

open Finset Reserve StoppedWalk
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η s : ℝ} {d N j r : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    (h : P.WalkInput G R Q N j γ η)

open Round

variable {T : Finset (Finset (P.Vertex G L d))}
    {J : Fin r → SimpleGraph (P.Vertex G L d)}
    (a : P.Classes G R Q T J γ s)

include h a

theorem jump_requests (x) :
    ∑ y ∈ P.liveZone G L d, P.transition G Q x y * requests J y ≤
      5/(γ*d) * ((3 + 6 / γ) * d / L) := by
  let S := (P.host G R).neighborFinset x
  have gp := h.gp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (a.neighbors x) (by positivity))
  rw [mul_sum]
  have sub : ∑ y ∈ P.liveZone G L d, P.transition G Q x y * requests J y =
      ∑ y ∈ P.liveZone G L d ∩ S, P.transition G Q x y * requests J y := by
    symm
    refine sum_subset inter_subset_left ?_
    intro y hy miss
    have no : ¬ (P.strip G L d Q).Adj y x :=
      fun e => miss (mem_inter.mpr ⟨hy, ((P.host G R).mem_neighborFinset x y).mpr
        (h.jump.sub e.1.symm)⟩)
    rw [h.jump_law.flip x y, transition, Matrix.add_apply, P.extra_live G Q hy,
      P.jump_apply, ite_eq_right no, zero_add, zero_mul]
  rw [sub]
  exact (sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right (h.jump_cap x y)
    (Nat.cast_nonneg (requests J y)))).trans (sum_le_sum_of_subset_of_nonneg
      inter_subset_right fun _ _ _ => by positivity)

end
end TotalColoring.Host.Parts.WalkInput
