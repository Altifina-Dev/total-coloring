import MultiPick.Result

/-! Proposition 14.7. Count visits before comparing the initial and
final matchings. A reserved name present after either switch can be
charged to a visit at the switch where that name first appears. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Flow TotalColoring.Oriented TotalColoring.Oriented.System
open scoped Classical
noncomputable section

private theorem twice {T : Type} [DecidableEq T] {P A B : Finset T}
    {a : ℝ} (left : (A.card:ℝ) ≤ a) (right : (B.card:ℝ) ≤ a) (sub : P ⊆ A ∪ B) :
    (P.card:ℝ) ≤ 2*a := by
  refine (Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le A B))).trans ?_
  rw [Nat.cast_add,two_mul]
  exact add_le_add left right

variable {V E C : Type} [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U Y Y' : C → Finset E}

private theorem incident_le (hm : ∀ c, G.Matching (Y c)) (v : V) (D : Finset C) :
    (D.biUnion fun c => G.star (Y c) v).card ≤ D.card := by
  refine card_biUnion_le.trans ?_
  simpa only [sum_const,smul_eq_mul,mul_one] using sum_le_sum (s := D) (fun c _ => hm c v)

variable [Fintype C]

private theorem reserve_union (hm : ∀ c, G.Matching (Y c)) (hm' : ∀ c, G.Matching (Y' c))
    (avoid : ∀ c, Disjoint (U c) R) (v : V) (D F : Finset C)
    (first : ∀ c, c ∉ D → G.star (Y c) v = G.star (U c) v)
    (second : ∀ c, c ∉ F → G.star (Y' c) v = G.star (Y c) v) :
    (G.star (R ∩ (univ.biUnion Y ∪ univ.biUnion Y')) v).card ≤ D.card + F.card := by
  have old {e : E} (res : e ∈ R) (c : C) (hit : e ∈ G.star (Y c) v) :
      e ∈ D.biUnion fun i => G.star (Y i) v := by
    refine mem_biUnion.mpr ⟨c,?_,hit⟩
    by_contra miss
    rw [first c miss] at hit
    exact disjoint_left.mp (avoid c) (G.mem_star.mp hit).1 res
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans
    (Nat.add_le_add (incident_le hm v D) (incident_le hm' v F)))
  intro e he
  obtain ⟨hit,inc⟩ := G.mem_star.mp he
  obtain ⟨res,used⟩ := mem_inter.mp hit
  rcases mem_union.mp used with left | right
  · obtain ⟨c,_,hy⟩ := mem_biUnion.mp left
    exact mem_union_left _ (old res c (G.mem_star.mpr ⟨hy,inc⟩))
  obtain ⟨c,_,hy⟩ := mem_biUnion.mp right
  have atV := G.mem_star.mpr ⟨hy,inc⟩
  by_cases hc : c ∈ F
  · exact mem_union_right _ (mem_biUnion.mpr ⟨c,hc,atV⟩)
  rw [second c hc] at atV
  exact mem_union_left _ (old res c atV)

variable {I J Z : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq C]
    [Fintype I]
    {S : Finset V} {A B : I → Finset V}
    {m d n : ℕ} {u κ g θ δ ε ν : ℝ} {x : Index (misses G U S) → Pick V n}
    {H : SimpleGraph Z} [DecidableRel H.Adj] {O : Finset Z} {L : Finset (Finset Z)}
    {j : Z ↪ V} {part : J → Finset V} {K : Trial V C m → Prop} {paint : V → Option C}
    {W : Finset (Finset V)}

theorem touched
    (swaps : Shortcut.Swaps G R U S A B u x Y d κ g)
    (sets : ∀ c, ∀ Z ∈ W, ((Z ∩ used x c).card:ℝ) ≤ (d:ℝ)^((7:ℝ)/8))
    (sites : ∀ v, ((univ.filter fun c => v ∈ used x c).card:ℝ) ≤ (d:ℝ)^((7:ℝ)/8))
    (counts : VisitCounts (partSites I part) (coreSites J A B) (coreSize J A B d) δ d K)
    (final : Shortcut.Painted G R U Y Y' S A B u H O L j part d θ δ ε ν K paint)
    (partWatch : ∀ i, ∃ Z ∈ W, part i ⊆ Z)
    (scale : (((2*m+4)*⌊(Real.log d)^2⌋₊ : ℕ):ℝ) ≤ (d:ℝ)^((7:ℝ)/8))
    (logBound : (Real.log d)^2 ≤ (d:ℝ)^((7:ℝ)/8))
    (avoid : ∀ c, Disjoint (U c) R) :
    (∀ v, ((univ.filter fun c => v ∈ used x c ∨ changed K c v).card:ℝ) ≤ 2*(d:ℝ)^((7:ℝ)/8)) ∧
    (∀ i c, (((part i).filter fun v => v ∈ used x c ∨ changed K c v).card:ℝ) ≤ 2*(d:ℝ)^((7:ℝ)/8)) ∧
    ∀ v, ((G.star (R ∩ (univ.biUnion Y ∪ univ.biUnion Y')) v).card:ℝ) ≤ 2*(d:ℝ)^((7:ℝ)/8) := by
  have after (v : V) := (counts.colors v).trans logBound
  refine ⟨?_,?_,?_⟩
  · intro v
    refine twice (sites v) (after v) ?_
    intro c hc
    obtain ⟨mem,hit⟩ := mem_filter.mp hc
    exact mem_union.mpr (hit.imp (fun h => mem_filter.mpr ⟨mem,h⟩)
      (fun h => mem_filter.mpr ⟨mem,h⟩))
  · intro i c
    obtain ⟨Z,hZ,sub⟩ := partWatch i
    have later : (((part i).filter (changed K c)).card:ℝ) ≤ (d:ℝ)^((7:ℝ)/8) :=
      (Nat.cast_le.mpr (counts.vertices (.inl i) c).le).trans scale
    refine twice (sets c Z hZ) later ?_
    intro v hv
    obtain ⟨mem,hit⟩ := mem_filter.mp hv
    exact mem_union.mpr (hit.imp (fun h => mem_inter.mpr ⟨sub mem,h⟩)
      (fun h => mem_filter.mpr ⟨mem,h⟩))
  · intro v
    have bound := reserve_union swaps.matchings final.matchings avoid v
      (univ.filter fun c => v ∈ used x c) (univ.filter fun c => changed K c v)
      (fun c hc => swaps.outside c v fun h => hc (mem_filter.mpr ⟨mem_univ _,h⟩))
      (fun c hc => final.outside c v fun h => hc (mem_filter.mpr ⟨mem_univ _,h⟩))
    refine (Nat.cast_le.mpr bound).trans ?_
    rw [Nat.cast_add,two_mul]
    exact add_le_add (sites v) (after v)

theorem changes
    (swaps : Shortcut.Swaps G R U S A B u x Y d κ g)
    (sets : ∀ c, ∀ Z ∈ W, ((Z ∩ used x c).card:ℝ) ≤ (d:ℝ)^((7:ℝ)/8))
    (sites : ∀ v, ((univ.filter fun c => v ∈ used x c).card:ℝ) ≤ (d:ℝ)^((7:ℝ)/8))
    (counts : VisitCounts (partSites I part) (coreSites J A B) (coreSize J A B d) δ d K)
    (final : Shortcut.Painted G R U Y Y' S A B u H O L j part d θ δ ε ν K paint)
    (partWatch : ∀ i, ∃ Z ∈ W, part i ⊆ Z)
    (scale : (((2*m+4)*⌊(Real.log d)^2⌋₊ : ℕ):ℝ) ≤ (d:ℝ)^((7:ℝ)/8))
    (logBound : (Real.log d)^2 ≤ (d:ℝ)^((7:ℝ)/8))
    (avoid : ∀ c, Disjoint (U c) R) :
    (∀ v, ((univ.filter fun c => G.star (Y' c) v ≠ G.star (U c) v).card:ℝ) ≤ 2*(d:ℝ)^((7:ℝ)/8)) ∧
    (∀ i c, (((part i).filter fun v => G.star (Y' c) v ≠ G.star (U c) v).card:ℝ) ≤ 2*(d:ℝ)^((7:ℝ)/8)) ∧
    ∀ v, ((G.star (R ∩ univ.biUnion Y') v).card:ℝ) ≤ 3*(d:ℝ)^((7:ℝ)/8) := by
  obtain ⟨colors,parts,res⟩ := touched swaps sets sites counts final partWatch scale logBound avoid
  have hit (c : C) (v : V) (ne : G.star (Y' c) v ≠ G.star (U c) v) :
      v ∈ used x c ∨ changed K c v := by
    by_contra! h
    exact ne ((final.outside c v h.2).trans (swaps.outside c v h.1))
  refine ⟨?_,?_,?_⟩
  · intro v
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (colors v)
    exact fun c hc => mem_filter.mpr ((mem_filter.mp hc).imp_right (hit c v))
  · intro i c
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (parts i c)
    exact fun v hv => mem_filter.mpr ((mem_filter.mp hv).imp_right (hit c v))
  · intro v
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) ((res v).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
    exact filter_subset_filter _ (inter_subset_inter (Subset.refl _) subset_union_right)

end
end MultiTotal.Shortcut
