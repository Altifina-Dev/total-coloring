import MultiTotalNext.FirstLinks

/-! Lemma 7.6, the initial protected-edge choices. Partition a subset
of the boundary into disjoint blocks of m edges. Independent choices of
one edge from each block have the required upper marginal 1/m, so the
upper-tail argument also works with independent trials. -/

namespace MultiTotal.Graph

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] {G : Graph V E} {D : ℕ}

def quota (D : ℕ) (S : Finset V) := D + 2 - 2*S.card

variable [Fintype V]

theorem quota_fits (reg : ∀ x, G.deg x = D) (mu : G.mu ≤ 2) (S : Finset V) :
    quota D S * S.card ≤ (G.boundary S).card := by
  have b := G.sum_inside S
  simp_rw [reg] at b
  rw [sum_const, smul_eq_mul] at b
  have h := G.inside_le_mu S mu
  by_cases z : S.card = 0
  · simp [z]
  unfold quota
  by_cases lo : 2*S.card ≤ D+2
  · have one : S.card - 1 + 1 = S.card := by omega
    rw [Nat.sub_mul,Nat.sub_le_iff_le_add]
    have bal : S.card * (S.card-1) + S.card = S.card*S.card := by
      have eq := congrArg (fun z => S.card * z) one
      simpa only [mul_add,mul_one] using eq
    nlinarith only [bal,b,h]
  · rw [Nat.sub_eq_zero_of_le (by omega),zero_mul]
    exact Nat.zero_le _

theorem quota_small (S : Finset V) {η : ℝ} (reg : ∀ x, G.deg x = D) (mu : G.mu ≤ 2)
    (dp : 0 < D) (size : 49/100*(D:ℝ) ≤ S.card)
    (cut : ((G.boundary S).card:ℝ) ≤ η*D^2) :
    (quota D S:ℝ) ≤ 3*η*D ∧ 1/(S.card:ℝ) ≤ 3/(D:ℝ) := by
  have dp' : (0:ℝ) < D := by positivity
  have pos : 0 < (S.card:ℝ) := by linarith
  have fits : (quota D S:ℝ)*S.card ≤ (G.boundary S).card := by
    exact_mod_cast quota_fits reg mu S
  constructor
  · apply le_of_mul_le_mul_right _ dp'
    nlinarith only [fits,cut,mul_le_mul_of_nonneg_left size
      (Nat.cast_nonneg (quota D S) (α := ℝ)),mul_nonneg (Nat.cast_nonneg (quota D S)) dp'.le]
  · exact (div_le_div_iff₀ pos dp').mpr (by linarith)

/-- No two blocks at the same core can select the same name. An edge
joining two different cores can be selected at both, as allowed in v40. -/
theorem quota_blocks (reg : ∀ x, G.deg x = D) (mu : G.mu ≤ 2) (S : Finset V) :
    ∃ B : Fin (quota D S) → Finset E,
      (∀ i, B i ⊆ G.boundary S ∧ (B i).card = S.card) ∧
      ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
  have h : Fintype.card (Fin (quota D S) × Fin S.card) ≤ Fintype.card ↥(G.boundary S) := by
    simpa using quota_fits reg mu S
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let f (i : Fin (quota D S)) : Fin S.card ↪ E :=
    ⟨fun j => (e (i,j)).val, fun _ _ he => congrArg Prod.snd (e.injective (Subtype.ext he))⟩
  refine ⟨fun i => univ.map (f i),?_,?_⟩
  · intro i
    refine ⟨?_,by simp⟩
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    exact (e (i,j)).property
  · intro i j ne
    refine disjoint_left.mpr fun x hx hy => ne ?_
    obtain ⟨k,_,rfl⟩ := mem_map.mp hx
    obtain ⟨l,_,eq⟩ := mem_map.mp hy
    exact congrArg Prod.fst (e.injective (Subtype.ext (show (e (i,k)).val = (e (j,l)).val from eq.symm)))

end
end MultiTotal.Graph
