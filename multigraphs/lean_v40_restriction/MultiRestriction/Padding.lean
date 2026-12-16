import MultiRestriction.Hits

/-! The two types of virtual names cancel in the same equation
on each padding block. The old names remaining at the long side
are precisely what is needed for the boundary and port totals. -/

namespace MultiTotal.Restriction

open Finset Division Division.Frame Layers TotalColoring.Split Iteration Projection
open scoped Classical
noncomputable section

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    {t s : ℕ} {δ : ℝ} {M : Fin t → Finset E} {D F : Fin t → Finset (V × V)} [Fintype E]

theorem private_off (h : Family T L Z A M D F) {Y : Finset V}
    (hy : Y ⊆ P.X ∪ P.W) : pairHits D Y = 0 := by
  refine sum_eq_zero fun c _ => sum_eq_zero fun x hx => ?_
  rw [pairStar_regular (h.pairs c) x (hy hx),card_empty,Nat.cast_zero]

theorem pad_tally [DecidableEq E] (h : Family T L Z A M D F)
    (Y R : Finset V) (hy : Y ⊆ P.X ∪ P.W) (hr : R ⊆ P.X ∪ P.W)
    (op : Stage.Opposite G A (A \ T.virtual) Y R)
    (empty : ∀ x ∈ R, G.star (A \ T.virtual) x = ∅)
    (sep : ∀ i j, Disjoint (L i) (Z j))
    (fresh : ∀ x y, Switch.pair L Z x y → (x ∈ Y ↔ y ∈ R) ∧ (x ∈ R ↔ y ∈ Y)) :
    hits G (fun c => M c \ T.virtual) Y =
      t*((Y.card:ℝ)-R.card) - (misses G M D F Y - misses G M D F R) := by
  have ne (c : Fin t) (x y : V) (xy : (x,y) ∈ F c) : x ≠ y := by
    rintro rfl
    obtain ⟨i,p⟩ := (h.fresh c x x xy).2
    exact disjoint_left.mp (sep i i) (p.elim id id).1 (p.elim id id).2
  have eq := pair_cancel F Y R ne fun c x y xy => fresh _ _ (h.fresh c x y xy).2
  have balance : hits G (fun c => M c ∩ T.virtual) Y =
      hits G (fun c => M c ∩ T.virtual) R := by
    refine hit_cancel _ _ _ _ fun c e he => ?_
    obtain ⟨hit,virt⟩ := mem_inter.mp he
    exact op e (h.subset c hit) fun no => (mem_sdiff.mp no).2 virt
  have zero : hits G (fun c => M c \ T.virtual) R = 0 := by
    refine sum_eq_zero fun c _ => sum_eq_zero fun x hx => ?_
    have no : G.star (M c \ T.virtual) x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨hit,inc⟩ := G.mem_star.mp he
      obtain ⟨mem,off⟩ := mem_sdiff.mp hit
      have got : e ∈ G.star (A \ T.virtual) x := G.mem_star.mpr
        ⟨mem_sdiff.mpr ⟨h.subset c mem,off⟩,inc⟩
      rw [empty x hx] at got
      exact notMem_empty e got
    rw [no,card_empty,Nat.cast_zero]
  rw [covered,covered,private_off h hy,private_off h hr,eq,hit_split G M Y T.virtual,
    hit_split G M R T.virtual,balance,zero]
  ring

theorem misses_nonneg (h : Family T L Z A M D F) (Y : Finset V) :
    0 ≤ misses G M D F Y := by
  refine sum_nonneg fun c _ => sum_nonneg fun x _ => ?_
  have cap := (Nat.cast_le (α := ℝ)).mpr (h.degree c x)
  push_cast at cap
  linarith only [cap]

end
end MultiTotal.Restriction
