import MultiMain.Capacity
import MultiMain.ImbalanceDS
import MultiMain.StageMeans

/-! The projected matchings may reuse an unordered pair as often as
there are original edge names. An additional pair is used only once,
lies in one paired pad and avoids the initial forbidden graph. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Split TotalColoring.Restore
open TotalColoring.Round TotalColoring.Stages
open scoped Classical
noncomputable section

variable {V E I : Type} {d N r j n t : ℕ} {γ : ℝ}

def incomingCost (d N r n : ℕ) (γ : ℝ) :=
  12*(r:ℝ)/(N*γ*d) + 102*n*err d/(γ*d)

def padCost (d N r n : ℕ) (a γ : ℝ) :=
  26*(r:ℝ)*a/(N*γ) + 500000*N*n*err d/γ

def NewPair (F : SimpleGraph V) (L Z : I → Finset V) (x y : V) :=
  ¬ F.Adj x y ∧ ∃ i, (x ∈ L i ∧ y ∈ Z i) ∨ (y ∈ L i ∧ x ∈ Z i)

variable [Fintype V] [Fintype E] [DecidableEq V]

structure Projected (G : Graph V E) (F : SimpleGraph V) (T : Finset (Finset V))
    (L Z : I → Finset V) (a : I → ℝ) (M : Fin r → SimpleGraph V) (b : V → ℕ)
    (d N n : ℕ) (γ : ℝ) : Prop where
  thin : ∀ i, Thin (M i)
  pairs : ∀ x y, times M x y ≤ (G.bundle x y).card ∨ (times M x y ≤ 1 ∧ NewPair F L Z x y)
  load : ∀ x, (added (G.view univ) M x : ℝ) ≤ n * (3 * err d)
  paid : ∀ x, b x ≤ requests M x
  near : ∀ U ∈ T, |(∑ x ∈ U, ((requests M x : ℝ) - b x)) -
    r * (U.card : ℝ) / ((N*d:ℕ):ℝ)| ≤ n * (17 * err d)
  test : ∀ U ∈ T, (∑ x ∈ U, (b x : ℝ)) ≤ incomingCost d N r n γ * U.card + n * err d
  block : ∀ i, (∑ x ∈ L i ∪ Z i, (b x : ℝ)) ≤ padCost d N r n (a i) γ

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem requests_view (G : Graph V E) (M : Fin r → Finset E) (x : V) :
    requests (fun i => G.view (M i)) x = Round.missed G M x := by
  simp only [requests,Round.missed,view_free]

variable {G : Graph V E} {F : SimpleGraph V} {T : Finset (Finset V)}
    {L Z : I → Finset V} {a : I → ℝ} {M : Fin r → Finset E}

theorem Picked.project [DecidableEq E] (pick : Picked G univ T d N j t r γ M)
    (gp : 0 < γ) (pos : ∀ i, 0 ≤ a i) :
    Projected G F T L Z a (fun i => G.view (M i)) (fun _ => 0) d N 1 γ := by
  refine ⟨fun i => G.view_thin (pick.good i).2,?_,?_,fun _ => Nat.zero_le _,?_,?_,?_⟩
  · intro x y
    exact Or.inl ((times_names G pick.sep x y).trans (card_le_card inter_subset_left))
  · intro x
    have sub : (selected (fun i => G.view (M i))).neighborFinset x ⊆
        (G.view univ).neighborFinset x := by
      intro y h
      rw [SimpleGraph.mem_neighborFinset] at h ⊢
      obtain ⟨i,hi⟩ := h
      exact G.view_mono (subset_univ _) hi
    rw [added,excess,sdiff_eq_empty_iff_subset.mpr sub,card_empty,Nat.cast_zero]
    unfold err
    positivity
  · intro U hU
    simp only [requests_view,Nat.cast_zero,sub_zero,Nat.cast_one,one_mul]
    exact pick.misses U hU
  · intro U _
    simp only [Nat.cast_zero,sum_const_zero]
    unfold incomingCost err
    positivity
  · intro i
    simp only [Nat.cast_zero,sum_const_zero]
    have := pos i
    unfold padCost err
    positivity

end
end MultiTotal.Stage
