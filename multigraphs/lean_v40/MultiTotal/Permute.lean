import MultiTotal.Density

/-! Extend prescribed colors on a star by successive transpositions. The
first round fixes the boundary. The second keeps it fixed and prescribes
the vertex tokens that were assigned colors outside that boundary. -/

namespace MultiTotal

open Finset
open scoped Classical

private theorem swap_mem {P : Finset ℕ} {a b x : ℕ} (ha : a ∈ P) (hb : b ∈ P)
    (hx : x ∈ P) : Equiv.swap a b x ∈ P := by
  by_cases h : x = a
  · simpa [h] using hb
  by_cases g : x = b
  · simpa [g] using ha
  rwa [Equiv.swap_apply_of_ne_of_ne h g]

private theorem align {I : Type} {q : ℕ} {P : Finset ℕ}
    (f : Equiv.Perm ℕ) (hf : ∀ i < q, f i ∈ P)
    (X : Finset I) (a b : I → ℕ) (ha : ∀ x ∈ X, a x < q) (hb : ∀ x ∈ X, b x ∈ P)
    (ia : Set.InjOn a ↑X) (ib : Set.InjOn b ↑X) :
    ∃ g : Equiv.Perm ℕ, (∀ i < q, g i ∈ P) ∧ (∀ x ∈ X, g (a x) = b x) ∧
      ∀ i, (∀ x ∈ X, i ≠ a x) → (∀ x ∈ X, f i ≠ b x) → g i = f i := by
  induction X using Finset.induction_on with
  | empty => exact ⟨f, hf, by simp⟩
  | @insert x X hx ih =>
    have sub : X ⊆ insert x X := subset_insert _ _
    have one : x ∈ insert x X := mem_insert_self _ _
    obtain ⟨g, hg, agree, keep⟩ := ih (fun i hi => ha i (sub hi)) (fun i hi => hb i (sub hi))
      (ia.mono sub) (ib.mono sub)
    refine ⟨g.trans (Equiv.swap (g (a x)) (b x)), fun i hi =>
      swap_mem (hg _ (ha x one)) (hb x one) (hg i hi), ?_, ?_⟩
    · intro y hy
      change Equiv.swap _ _ (g (a y)) = _
      rcases mem_insert.mp hy with rfl | hy'
      · exact Equiv.swap_apply_left _ _
      have ne : y ≠ x := fun e => hx (e ▸ hy')
      rw [Equiv.swap_apply_of_ne_of_ne (fun h => ne (ia hy one (g.injective h)))
        (fun h => ne (ib hy one ((agree y hy').symm.trans h)))]
      exact agree y hy'
    · intro i ai bi
      have e := keep i (fun y hy => ai y (sub hy)) (fun y hy => bi y (sub hy))
      change Equiv.swap _ _ (g i) = _
      rw [Equiv.swap_apply_of_ne_of_ne (fun h => ai x one (g.injective h))
        (fun h => bi x one (e.symm.trans h))]
      exact e

namespace Graph

variable {V E : Type} [Fintype E] {G : Graph V E} {S A : Finset V}
  {q k z : ℕ} {u w u' : V → ℕ} {c c' : E → ℕ}

/-- An interior coloring agreeing with the assigned colors at every
vertex of A. Boundary colors are represented by their original names. -/
structure Interior (G : Graph V E) (S A : Finset V) (P : Finset ℕ)
    (w : V → ℕ) (c d : E → ℕ) : Prop where
  mem : ∀ e ∈ G.inside S, d e ∈ P
  proper : G.Proper (G.inside S) d
  avoid : ∀ e ∈ G.inside S, ∀ v ∈ A, G.Inc v e → d e ≠ w v
  cross : ∀ e ∈ G.inside S, ∀ b ∈ G.boundary S,
    ∀ v, G.Inc v e → G.Inc v b → d e ≠ c b

theorem Represent.prescribe (rep : G.Represent S q u' c') (ext : G.Exterior S k z u c)
    (ass : G.Assigned S k u c w) (sub : A ⊆ S) (sep : ∀ v ∈ A, ∀ e ∈ G.boundary S, w v ≠ c e)
    {P : Finset ℕ} (hb : ∀ e ∈ G.boundary S, c e ∈ P) (hw : ∀ v ∈ A, w v ∈ P)
    (f : Equiv.Perm ℕ) (hf : ∀ i < q, f i ∈ P) :
    ∃ d, G.Interior S A P w c d := by
  obtain ⟨g, hg, bg, _⟩ := align f hf (G.boundary S) c' c
    (fun e he => rep.edge e (mem_union_right _ he)) hb rep.binj ext.inj
  obtain ⟨j, hj, vj, keep⟩ := align g hg A u' w
    (fun v hv => rep.vert v (sub hv)) hw (rep.vinj.mono sub) (ass.inj.mono sub)
  have bj (b : E) (hb' : b ∈ G.boundary S) : j (c' b) = c b := by
    refine (keep _ (fun v hv => (rep.sep _ (sub hv) _ hb').symm) ?_).trans (bg b hb')
    intro v hv
    rw [bg b hb']
    exact (sep v hv b hb').symm
  refine ⟨fun e => j (c' e), fun e he => hj _ (rep.edge _ (mem_union_left _ he)), ?_, ?_, ?_⟩
  · intro v e he b hbe eq
    obtain ⟨he', ev⟩ := G.mem_star.mp he
    obtain ⟨hb', bv⟩ := G.mem_star.mp hbe
    exact rep.proper v (G.mem_star.mpr ⟨mem_union_left _ he', ev⟩)
      (G.mem_star.mpr ⟨mem_union_left _ hb', bv⟩) (j.injective eq)
  · intro e he v hv ev eq
    exact rep.avoid v (sub hv) e he ev (j.injective (eq.trans (vj v hv).symm))
  · intro e he b hb' v ev bv eq
    have same := rep.proper v (G.mem_star.mpr ⟨mem_union_left _ he, ev⟩)
      (G.mem_star.mpr ⟨mem_union_right _ hb', bv⟩) (j.injective (eq.trans (bj b hb').symm))
    obtain ⟨_, a, b'⟩ := mem_filter.mp he
    subst b
    exact (mem_filter.mp hb').2 (iff_of_true a b')

end Graph
end MultiTotal
