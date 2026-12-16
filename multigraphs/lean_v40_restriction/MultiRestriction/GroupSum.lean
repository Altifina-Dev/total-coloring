import MultiRestriction.Hits
import MultiRestriction.Bounds

/-! Private pairs cancel between the two parts of a grouped
bipartite core. Fresh virtual pairs meet neither part. -/

namespace MultiTotal.Restriction

open Finset Division Division.Frame Layers TotalColoring.Split Iteration Projection
open scoped Classical
noncomputable section

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    {t s : ℕ} {δ : ℝ} {M : Fin t → Finset E} {D F : Fin t → Finset (V × V)}
    [Fintype E] {W : Finset V} {a₀ : ℝ}

omit [Fintype E] in
theorem auxiliary_balance (T : Frame P C) (i : J) (ne : (part P i false).Nonempty)
    {x y : V} (hv : ValidPair T x y) :
    (x ∈ part P i true ↔ y ∈ part P i false) ∧
    (x ∈ part P i false ↔ y ∈ part P i true) := by
  obtain ⟨_,u,xu,yu,opp⟩ := hv
  obtain ⟨hx,cx⟩ := (T.mem_B u x).mp xu
  obtain ⟨hy,cy⟩ := (T.mem_B u y).mp yu
  by_cases eq : u = i
  · subst u
    have q := opp ne
    simp only [part,mem_filter,mem_univ,true_and,hx,hy,not_false_eq_true,cx,cy] at q ⊢
    rcases q with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [a,b]
  · simp [part,cx,cy,eq]

theorem fresh_off (h : Family T L Z A M D F)
    (left : ∀ i, L i ⊆ P.X ∪ P.W) (right : ∀ i, Z i ⊆ P.X ∪ P.W)
    (i : J) (b : Bool) : pairHits F (part P i b) = 0 := by
  refine sum_eq_zero fun c _ => sum_eq_zero fun x hx => ?_
  have off : x ∉ P.X ∪ P.W := by
    obtain ⟨_,out,cell,_⟩ := mem_filter.mp hx
    exact Transition.reps_out T i x ((T.mem_B i x).mpr ⟨out,cell⟩)
  have empty : pairStar (F c) x = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro ⟨a,b⟩ hit
    obtain ⟨mem,inc⟩ := mem_filter.mp hit
    obtain ⟨j,l⟩ := (h.fresh c a b mem).2
    change a = x ∨ b = x at inc
    rcases l with ⟨p,q⟩ | ⟨p,q⟩
    · exact inc.elim (fun e => off (e ▸ left j p)) (fun e => off (e ▸ right j q))
    · exact inc.elim (fun e => off (e ▸ right j q)) (fun e => off (e ▸ left j p))
  rw [empty,card_empty,Nat.cast_zero]

theorem grouped_signed (h : Family T L Z A M D F)
    (r : Bounds T L Z H W N δ η a₀ M D F)
    (left : ∀ i, L i ⊆ P.X ∪ P.W) (right : ∀ i, Z i ⊆ P.X ∪ P.W)
    (i : J) (ne : (part P i false).Nonempty) :
    |hits G M (part P i true) - hits G M (part P i false) -
      t*(((part P i true).card:ℝ)-(part P i false).card)| ≤ 5*a₀*T.D := by
  have eq := pair_cancel D (part P i true) (part P i false)
    (fun c x y xy => (h.pairs c x y xy).1)
    (fun c x y xy => auxiliary_balance T i ne (h.pairs c x y xy))
  have gap := r.gap i ne
  rw [covered,covered,eq,fresh_off h left right,fresh_off h left right] at gap
  rw [abs_le] at gap ⊢
  constructor <;> linarith only [gap.1,gap.2]

end
end MultiTotal.Restriction
