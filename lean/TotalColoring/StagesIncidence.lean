import TotalColoring.StagesIncidenceLoad

/-! In the difference between the two coverage totals, each edge
joining the two sides cancels. An edge internal to the first side
still contributes at both ends. -/

namespace TotalColoring.Stages

open Finset Split Round Restore Extraction
open scoped Classical
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] {r : ℕ}

def outside (M : SimpleGraph V) (Y Z : Finset V) : ℝ :=
  ∑ x ∈ Y, ((M.neighborFinset x \ Z).card : ℝ)

private theorem outside_add (M : SimpleGraph V) (Y Z : Finset V)
    (pure : ∀ z ∈ Z, M.neighborFinset z ⊆ Y) :
    outside M Y Z + (∑ z ∈ Z, (M.degree z : ℝ)) = ∑ x ∈ Y, (M.degree x : ℝ) := by
  have inside : (∑ z ∈ Z, degreeTo M Y z) = ∑ z ∈ Z, (M.degree z : ℝ) := by
    apply sum_congr rfl
    intro z hz
    have eq : Y.filter (M.Adj z) = M.neighborFinset z := by
      ext y
      rw [mem_filter, M.mem_neighborFinset]
      exact ⟨And.right, fun e => ⟨pure z hz ((M.mem_neighborFinset z y).mpr e), e⟩⟩
    rw [degreeTo, eq, M.card_neighborFinset_eq_degree]
  rw [← inside, ← sum_degreeTo_comm, outside, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have eq : Z.filter (M.Adj x) = M.neighborFinset x ∩ Z := by
    ext z
    simp [and_comm]
  rw [degreeTo, eq, ← Nat.cast_add, card_sdiff_add_card_inter, M.card_neighborFinset_eq_degree]

omit [DecidableEq V] in
private theorem total_degree (J : Fin r → SimpleGraph V) (thin : ∀ i, Thin (J i))
    (S : Finset V) :
    (∑ i, ∑ x ∈ S, ((J i).degree x : ℝ)) + (∑ x ∈ S, (requests J x : ℝ)) = (r : ℝ) * S.card := by
  rw [sum_comm, ← sum_add_distrib]
  have at_vertex (x : V) :
      (∑ i, ((J i).degree x : ℝ)) + (requests J x : ℝ) = r := by
    have h := matched_degree J thin x
    rwa [← requests_eq, sum_singleton, Fintype.card_fin] at h
  simp only [at_vertex, sum_const, nsmul_eq_mul, mul_comm]

theorem outside_sum (J : Fin r → SimpleGraph V) (thin : ∀ i, Thin (J i)) (Y Z : Finset V)
    (pure : ∀ i, ∀ z ∈ Z, (J i).neighborFinset z ⊆ Y) :
    (∑ i, outside (J i) Y Z) =
      (r : ℝ) * ((Y.card : ℝ) - Z.card) - (∑ x ∈ Y, (requests J x : ℝ)) +
        (∑ z ∈ Z, (requests J z : ℝ)) := by
  have eq := sum_congr (s₁ := univ) rfl (fun i _ => outside_add (J i) Y Z (pure i))
  rw [sum_add_distrib] at eq
  linarith only [eq, total_degree J thin Y, total_degree J thin Z]

variable {G R : SimpleGraph V} [DecidableRel G.Adj]
    {T A : Finset (Finset V)} {Y Z U : K → Finset V} {X : V → Finset V}
    {J : Fin r → SimpleGraph V} {a w : V → ℕ} {d N n p : ℕ} {γ L : ℝ}

theorem Original.pure (h : Original G R T A Y Z U X J a w d N n γ L)
    (sides : Sides Y Z) (pure : ∀ k, ∀ z ∈ Z k, G.neighborFinset z ⊆ Y k)
    (k : K) (i : Fin r) (z : V) (hz : z ∈ Z k) : (J i).neighborFinset z ⊆ Y k := by
  intro y hy
  rcases h.allowed i z y (((J i).mem_neighborFinset z y).mp hy) with e | ⟨_, j, alt⟩
  · exact pure k z hz ((G.mem_neighborFinset z y).mpr e)
  rcases alt with left | right
  · exact (disjoint_left.mp (sides.sep j k) left.1 hz).elim
  · have eq : j = k := by_contra fun ne => disjoint_left.mp (sides.right ne) right.1 hz
    subst j
    exact right.2

theorem Original.outside_sum (h : Original G R T A Y Z U X J a w d N n γ L)
    (layout : Layout G A Y Z U X d p N γ) (k : K) :
    (∑ i, outside (J i) (Y k) (Z k)) =
      (r : ℝ) * (((Y k).card : ℝ) - (Z k).card) - (∑ x ∈ Y k, (requests J x : ℝ)) +
        (∑ z ∈ Z k, (requests J z : ℝ)) :=
  Stages.outside_sum J h.thin (Y k) (Z k) (h.pure layout.sides layout.pure k)

end
end TotalColoring.Stages
