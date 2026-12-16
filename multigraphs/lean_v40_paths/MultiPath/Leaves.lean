import TotalColoring.RouteMenu

/-! Extend any graph on the physical vertex set and any family of
part weights to the incidence system. Distinct paths ending outside
the live set have distinct isolated ends. -/

namespace MultiTotal.Walk

open Finset TotalColoring.Oriented
open scoped Classical
noncomputable section

variable {V C I K : Type} (J : SimpleGraph V) (w : K → V → ℝ)

def siteWeight (i : K) : Node V C I → ℝ := Sum.elim (w i) (fun _ => 0)

theorem real_site (x y : V) (i : K) :
    ((J.map (embed V C I)).Adj (.inl x) (.inl y) ↔ J.Adj x y) ∧
    siteWeight (C := C) (I := I) w i (.inl x) = w i x :=
  ⟨SimpleGraph.map_adj_apply (f := embed V C I), rfl⟩

theorem private_leaf [DecidableEq V] (S : Finset V) (q : Path V C I) (h : q.2.2.1 ∉ S) :
    last S q = .inr q ∧ (∀ p : Path V C I, last S p = last S q → p = q) ∧
    (∀ y, ¬ (J.map (embed V C I)).Adj (last S q) y) ∧
    ∀ i, siteWeight w i (last S q) = 0 := by
  have eq : last S q = .inr q := ite_eq_right h
  refine ⟨eq,?_,?_,?_⟩
  · intro p hp
    rw [eq, last] at hp
    split at hp
    · contradiction
    exact Sum.inr.inj hp
  · intro y hy
    rw [eq, SimpleGraph.map_adj] at hy
    obtain ⟨_,_,_,bad,_⟩ := hy
    cases bad
  · intro i
    rw [eq]
    rfl

end
end MultiTotal.Walk
