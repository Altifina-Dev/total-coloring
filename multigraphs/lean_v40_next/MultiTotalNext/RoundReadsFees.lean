import MultiTotalNext.RoundReads
import MultiTotalNext.ProtectFees

/-!
# Reads for the two selections of Lemma 7.6

Boundary names can occur at two parts. At the second selection, an
available name is eligible at just one high vertex.
-/

namespace MultiTotal.Protect

open Finset Graph
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    {d : ℕ} (S : I → Finset V)

omit [Fintype V] in
theorem boundary_overlap (sep : Pairwise fun i j => Disjoint (S i) (S j)) (e : E) :
    (univ.filter fun i => e ∈ G.boundary (S i)).card ≤ 2 := by
  let row (x : V) := univ.filter fun i => x ∈ S i
  have one (x : V) : (row x).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra ne
    exact disjoint_left.mp (sep ne) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have sub : (univ.filter fun i => e ∈ G.boundary (S i)) ⊆ row (G.a e) ∪ row (G.b e) := by
    intro i hi
    have h := (mem_filter.mp (mem_filter.mp hi).2).2
    by_cases a : G.a e ∈ S i
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, a⟩)
    · have b : G.b e ∈ S i := by tauto
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, b⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (one _) (one _)))

omit [Fintype V] in
theorem boundary_trials (hd : 2 ≤ d) (reg : ∀ x, G.deg x = d)
    (sep : Pairwise fun i j => Disjoint (S i) (S j)) (size : ∀ i, (S i).card ≤ d) :
    (∀ i, (G.boundary (S i)).card ≤ d ^ 2) ∧
    ∀ x, (incidentTrials G (fun i => G.boundary (S i)) x).card ≤ d ^ 2 := by
  constructor
  · intro i
    have eq := G.sum_inside (S i)
    simp_rw [reg] at eq
    rw [sum_const, smul_eq_mul] at eq
    rw [sq]
    exact (le_trans (Nat.le_add_left _ _) eq.ge).trans (Nat.mul_le_mul_right _ (size i))
  · intro x
    refine (incident_bound G (fun i => G.boundary (S i)) (boundary_overlap G S sep) x).trans ?_
    rw [reg, sq]
    exact Nat.mul_le_mul_left _ hd

omit [Fintype V] [Fintype I] in
theorem available_trials (R F : Finset E) (H L : Finset V) (sep : Disjoint H L)
    (reg : ∀ x, G.deg x = d) :
    (∀ i, (available G R F H L i).card ≤ d) ∧
    ∀ x, (incidentTrials G (available G R F H L) x).card ≤ d := by
  constructor
  · intro i
    rw [← reg i.val]
    exact card_le_card ((filter_subset _ _).trans (filter_subset_filter _ (subset_univ _)))
  · intro x
    rw [← reg x]
    apply incident_disjoint
    intro i j ne
    apply disjoint_left.mpr
    intro e hi hj
    have inc := (G.mem_star.mp (mem_filter.mp hi).1).2
    have hit := (G.mem_star.mp (mem_filter.mp hj).1).2
    have diff : j.val ≠ i.val := fun h => ne (Subtype.ext h.symm)
    have same : j.val = G.other i.val e := by
      unfold Graph.other
      split <;> grind [Graph.Inc]
    exact disjoint_left.mp sep j.property (same.symm ▸ (mem_filter.mp hi).2)

theorem choose_fees_sparse (p : ℕ) (C : ℝ) (cp : 1 ≤ C) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀,
      ∀ {V E I J : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq J]
        (G : Graph V E) (S : I → Finset V), (∀ v, G.deg v = d) → G.mu ≤ 2 →
        (∀ i, 49/100*(d:ℝ) ≤ (S i).card) →
        (Pairwise fun i j => Disjoint (S i) (S j)) → (∀ i, (S i).card ≤ d) →
        ∀ (tests : Finset J) (w : J → V → ℝ) (sing : J → Prop) (m : J → ℝ),
        (∀ j ∈ tests, (univ.filter fun x => w j x ≠ 0).card ≤ d^p) →
        (∀ x, (tests.filter fun j => w j x ≠ 0).card ≤ d^p) →
        (∀ j ∈ tests, ∀ x, 0 ≤ w j x ∧ w j x ≤ 1) →
        (∀ j ∈ tests, (3/(d:ℝ)) * (∑ x, w j x * fees G (fun i => G.boundary (S i)) x) ≤ m j) →
        (∀ j ∈ tests, m j ≤ if sing j then 6 else C*d) →
        ∃ L : I → Finset E, (∀ i, L i ⊆ G.boundary (S i) ∧ (L i).card = quota d (S i)) ∧
          (∀ W : Finset E, ∀ x, lost G W (univ.biUnion L) x ≤ fees G L x) ∧
          ∀ j ∈ tests, ∑ x, w j x * fees G L x ≤ m j + error d (sing j) := by
  obtain ⟨D, go⟩ := choose_fees (2 * max p 2 + 1) C cp
  refine ⟨max D 2, ?_⟩
  intro d hd V E I J _ _ _ _ G S reg mult size sep small tests w sing m support inc wt avg cap
  obtain ⟨big, two⟩ := max_le_iff.mp hd
  obtain ⟨a,b⟩ := boundary_trials G S two reg sep small
  have pos : 0 < d := by omega
  have lower : d^2 ≤ d ^ max p 2 := Nat.pow_le_pow_right pos (le_max_right _ _)
  have upper : d^p ≤ d ^ max p 2 := Nat.pow_le_pow_right pos (le_max_left _ _)
  obtain ⟨read, affected, ok⟩ := sparse_reads G (fun i => G.boundary (S i)) tests w two
    (fun i => (a i).trans lower) (fun x => (b x).trans lower)
    (fun j hj => (support j hj).trans upper) (fun x => (inc x).trans upper)
  exact go d big G S reg mult size tests _ w sing m read affected ok wt avg cap

end
end MultiTotal.Protect
