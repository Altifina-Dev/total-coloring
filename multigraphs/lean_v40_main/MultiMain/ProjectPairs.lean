import MultiMain.Projected

/-! Projection to one copy accounts for the multiplicity in a
retained bundle separately from a new virtual edge. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Split TotalColoring.Restore
open TotalColoring.Round TotalColoring.Stages
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {F : SimpleGraph V} {T : Finset (Finset V)} {L Z : I → Finset V}
    {a : I → ℝ} {C K : Finset E} {J : SimpleGraph V} [DecidableRel J.Adj] {q : V → ℕ}
    {d N r s j n t : ℕ} [NeZero d] {γ : ℝ} {M : Fin r → Finset E}
    {U : Fin s → SimpleGraph (Copies d × V)} {b : Copies d × V → ℕ}

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem bundle_edge (x y : V) (pos : 0 < (G.bundle x y).card) : (G.view univ).Adj x y := by
  obtain ⟨e,he⟩ := card_pos.mp pos
  obtain ⟨_,ne,u,v⟩ := mem_filter.mp he
  refine ⟨e,mem_univ _,?_⟩
  unfold Inc at u v
  unfold Joins
  grind

omit [Fintype V] [DecidableEq V] [NeZero d] in
theorem times_pos {x y : Copies d × V} {k : Fin s} (h : (U k).Adj x y) :
    0 < times U x y :=
  card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,h⟩⟩

omit [Fintype V] [DecidableEq V] [NeZero d] in
theorem project_pair {x y : Copies d × V} {H : SimpleGraph (Copies d × V)}
    (h : NewPair (clone (Copies d) F ⊔ H) (parts (Copies d) L) (parts (Copies d) Z) x y) :
    x.1 = y.1 ∧ NewPair F L Z x.2 y.2 := by
  obtain ⟨avoid,i,hit⟩ := h
  simp only [parts,mem_layer] at hit
  have eq : x.1 = y.1 := by grind
  refine ⟨eq,fun e => avoid (.inl ⟨eq,e⟩),i.2,?_⟩
  tauto

theorem crossing_capacity {P : Type} [Fintype P] (A : Graph V P) (h : Projected
    (A.restored (d := d) q) (clone (Copies d) F ⊔ (A.restored (d := d) q).view univ)
    (layers (Copies d) T) (parts (Copies d) L) (parts (Copies d) Z) (fun z => a z.2)
    U b d N n γ) (x y : Copies d × V) (ne : x.1 ≠ y.1) :
    times U x y ≤ ((A.restored (d := d) q).bundle x y).card :=
  (h.pairs x y).resolve_right (fun k => ne (project_pair k.2).1)

private theorem simple_bound {A : Type} (R : SimpleGraph A) [DecidableRel R.Adj]
    [Fintype R.edgeSet] (x y : A) :
    ((simpleNames R).bundle x y).card ≤ if R.Adj x y then 1 else 0 := by
  have unique (e : R.edgeSet) (he : e ∈ (simpleNames R).bundle x y) : e.val = s(x,y) := by
    rw [← simpleNames_pair R e,Sym2.eq_iff]
    obtain ⟨_,ne,u,v⟩ := mem_filter.mp he
    unfold Inc at u v
    grind
  split
  · exact card_le_one.mpr fun e he f hf => Subtype.ext ((unique e he).trans (unique f hf).symm)
  next miss =>
    exact (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun e he =>
      miss (R.mem_edgeSet.mp ((unique e he) ▸ e.property)))).le

theorem project_pairs (pick : Picked G univ T d N j t r γ M)
    (sub : G.view univ ≤ F) (keep : C ⊆ univ \ univ.biUnion M)
    (safe : ∀ x y, J.Adj x y → NewPair F L Z x y)
    (later : Projected (successor G C K (simpleNames J) q d)
      (clone (Copies d) F ⊔ (successor G C K (simpleNames J) q d).view univ)
      (layers (Copies d) T) (parts (Copies d) L) (parts (Copies d) Z) (fun z => a z.2)
      U b d N n γ) (i : Copies d) (x y : V) :
    let A := joined i (fun k => G.view (M k)) U
    times A x y ≤ (G.bundle x y).card ∨ (times A x y ≤ 1 ∧ NewPair F L Z x y) := by
  have cap := names_remaining G pick.sep (C \ K) (sdiff_subset.trans keep) x y
  have off (h : ¬ F.Adj x y) : (G.bundle x y).card = 0 :=
    Nat.eq_zero_of_not_pos fun pos => h (sub (bundle_edge x y pos))
  dsimp only
  rw [times_joined]
  rcases later.pairs (i,x) (i,y) with old | ⟨one,new⟩
  · have le := old.trans (internal_capacity (repaired G C K (simpleNames J)) q i x y)
    rw [repaired,overlay_bundle] at le
    have bound := le.trans (Nat.add_le_add_left (simple_bound J x y) _)
    split at bound
    next edge =>
      have valid := safe x y edge
      rw [off valid.1] at cap
      exact Or.inr ⟨by omega,valid⟩
    next => exact Or.inl (by omega)
  · have valid : NewPair F L Z x y := (project_pair new).2
    rw [off valid.1] at cap
    exact Or.inr ⟨by omega,valid⟩

end
end MultiTotal.Stage
