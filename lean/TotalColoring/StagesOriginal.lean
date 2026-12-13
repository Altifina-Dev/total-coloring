import TotalColoring.StagesProject
import TotalColoring.ReserveInitial

/-! The selected classes after projection. The counts a and w
separate the costs of restoring intermediate stages and of the
initial odd-degree reduction. -/

namespace TotalColoring.Stages

open Finset Split Round Restore Reserve
open scoped Classical

variable {V K : Type} [Fintype V] [DecidableEq V] {d N t r n : ℕ} {L γ : ℝ}

structure Original (G R : SimpleGraph V) [DecidableRel G.Adj]
    (T A : Finset (Finset V)) (Y Z U : K → Finset V) (X : V → Finset V)
    (J : Fin r → SimpleGraph V) (a w : V → ℕ) (d N n : ℕ) (γ L : ℝ) : Prop where
  thin : ∀ i, Thin (J i)
  sep : Pairwise fun i j => Disjoint (J i) (J j)
  avoid : ∀ i, Disjoint R (J i)
  allowed : ∀ i x y, (J i).Adj x y → G.Adj x y ∨
    (¬ G.Adj x y ∧ ∃ k, across (Y k) (Z k) (x,y))
  load : ∀ x, (added G J x : ℝ) ≤ n * (5 * err d)
  paid : ∀ x, a x + w x ≤ requests J x
  near : ∀ S ∈ A, |(∑ x ∈ S, ((requests J x : ℝ) - a x - w x)) -
    r * (S.card / (N : ℝ))| ≤ n * (17 * err d)
  test : ∀ S ∈ A, (∑ x ∈ S, (a x : ℝ)) ≤ S.card * grant d N r n γ + n * err d
  block : ∀ k, (∑ x ∈ Y k ∪ Z k, (a x : ℝ)) ≤
    r * slope (Y k) (Z k) (U k) X N (γ*d/3) + n * toll (U k) d (γ*d/3)
  one : ∀ x, w x ≤ 1
  sample : ∀ S ∈ T, (∑ x ∈ S, (w x : ℝ)) ≤ 2003 * L * eighth d

theorem original {G R : SimpleGraph V} [DecidableRel G.Adj]
    {P H : SimpleGraph (Bool × V)} [DecidableRel P.Adj] [DecidableRel H.Adj]
    {A T : Finset (Finset V)} {Y Z U : K → Finset V} {X : V → Finset V}
    {M : Fin r → SimpleGraph (Bool × V)} {a : Bool × V → ℕ}
    (i : Bool) (start : Doubled G P T d t L)
    (sub : H ≤ P) (avoid : ∀ x y, R.Adj x y → ¬ H.Adj (i,x) (i,y)) (res : R ≤ G)
    (later : Output H (clone Bool G ⊔ P) (layers Bool A)
      (parts Bool Y) (parts Bool Z) (parts Bool U) (parts Bool X) M a d N n γ) :
    ∃ (J : Fin r → SimpleGraph V) (b w : V → ℕ), Original G R T A Y Z U X J b w d N n γ L := by
  obtain ⟨thin, sep, clean, allowed, load, w, eq⟩ :=
    project_output i sub (start.sub i) le_sup_left avoid res later
  refine ⟨restrict i ∘ M, fun x => a (i,x), w, thin, sep, clean, allowed,
    fun x => (Nat.cast_le.mpr (load x)).trans (later.load _), ?_, ?_, ?_, ?_,
    fun x => (eq x).2.trans (start.one i x), ?_⟩
  · intro x
    rw [(eq x).1]
    exact Nat.add_le_add_right (later.paid _) _
  · intro S hs
    have old := later.near _ (layer_mem_layers i hs)
    rw [sum_layer, card_layer] at old
    have same (x : V) : (requests (restrict i ∘ M) x : ℝ) - a (i,x) - w x =
        requests M (i,x) - (a (i,x) : ℝ) := by
      rw [(eq x).1, Nat.cast_add]
      ring
    simp only [same]
    exact old
  · intro S hs
    simpa only [sum_layer, card_layer] using later.test _ (layer_mem_layers i hs)
  · intro k
    simpa only [parts, ← layer_union, sum_layer, slope_layer, toll_layer] using later.block (i,k)
  · intro S hs
    exact (sum_le_sum (fun x _ => Nat.cast_le.mpr (eq x).2)).trans (start.test i S hs)

end TotalColoring.Stages
