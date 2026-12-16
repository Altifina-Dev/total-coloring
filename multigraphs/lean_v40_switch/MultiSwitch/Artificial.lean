import MultiCopies.Join
import MultiTotalNext.ProtectCopies

/-! Restore the remaining deficits between copies. All vertical names
join two copies of the same regular vertex. The copied unused slots
remain available alongside the new working set. -/

namespace MultiTotal.Switch

open Finset Division Layers
open TotalColoring.Restore (Copies)
open scoped Classical
noncomputable section

variable {V E : Type}

abbrev JoinName (d : ℕ) [NeZero d] (r : V → ℕ) :=
  ↥((Graph.joins (d := d) r).edgeSet)

def artificial (d : ℕ) [NeZero d] (r : V → ℕ) : Graph (Copies d × V) (JoinName d r) :=
  Graph.simpleNames (Graph.joins (d := d) r)

theorem artificial_cross (d : ℕ) [NeZero d] (r : V → ℕ) (e : JoinName d r) :
    ((artificial d r).a e).1 ≠ ((artificial d r).b e).1 := by
  have adj := Graph.simpleNames_adj (Graph.joins (d := d) r) e
  exact fun eq => adj.2.1 (congrArg Prod.fst eq)

theorem artificial_same (d : ℕ) [NeZero d] (r : V → ℕ) (e : JoinName d r) :
    ((artificial d r).a e).2 = ((artificial d r).b e).2 :=
  (Graph.simpleNames_adj (Graph.joins (d := d) r) e).1

variable [Fintype V]

theorem artificial_simple (d : ℕ) [NeZero d] (r : V → ℕ) : (artificial d r).mu ≤ 1 :=
  Graph.simpleNames_mu (Graph.joins (d := d) r)

theorem artificial_degree (d : ℕ) [NeZero d] (r : V → ℕ) (low : ∀ x, r x ≤ d)
    (k : Copies d) (x : V) : (artificial d r).deg (k,x) = r x :=
  Graph.joins_deg r low k x

theorem artificial_star (G : Graph V E) (d : ℕ) [NeZero d] (A : Finset E) (r : V → ℕ)
    (low : ∀ x, r x ≤ d) (k : Copies d) (x : V) :
    ((graph G (artificial d r)).star (active (Copies d) A univ) (k,x)).card =
      (G.star A x).card + r x := by
  rw [active_degree,← Graph.deg,artificial_degree d r low]

variable {J C U B : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype E] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    {H : Graph U B} [Fintype U] [Fintype B] [DecidableRel H.underlying.Adj]
    {n N m : ℕ} {α : ℕ → ℝ} {β γ ρ a η θ : ℝ} {Y : H.Extraction T.D n N m α ρ a β γ}
    {L : Y.later.Tests} {t : ℕ}

theorem restore (d : ℕ) [NeZero d] (A S : Finset E) (r : V → ℕ)
    (lay : T.Layout Y L η θ) (mp : 0 < T.μ) (legal : T.Legal (A ∪ S))
    (reg : ∀ x ∈ P.X ∪ P.W, (G.star A x).card + r x = t)
    (low : ∀ x, r x ≤ d) (off : ∀ x, x ∉ P.X ∪ P.W → r x = 0) :
    ∃ idx : V → Option (Fin p),
      let X := artificial d r
      let Q := plan P X (fun _ => False) (artLab idx)
      let W := active (Copies d) A (univ : Finset (JoinName d r))
      (enlarge T X idx).Layout Y L η θ ∧
        (enlarge T X idx).Legal (W ∪ copies (Copies d) (JoinName d r) S) ∧
        (∀ x ∈ Q.X ∪ Q.W, ((graph G X).star W x).card = t) ∧
        ∀ x, x ∉ Q.X ∪ Q.W → ((graph G X).star W x).card = (G.star A x.2).card := by
  obtain ⟨idx,ok⟩ := enlarge_legal T (artificial d r) lay mp legal
  refine ⟨idx,enlarge_layout T (artificial d r) lay mp idx,?_,?_,?_⟩
  · have eq : active (Copies d) A (univ : Finset (JoinName d r)) ∪
        copies (Copies d) (JoinName d r) S = active (Copies d) (A ∪ S) univ := by
      ext e
      rcases e with ⟨k,e⟩ | e <;> simp
    rw [eq]
    refine ok univ (fun e _ => artificial_cross d r e) ?_
    intro x y
    rw [inter_univ]
    exact ((artificial d r).bundle_le x y).trans ((artificial_simple d r).trans mp)
  · rintro ⟨k,x⟩ hx
    simp only [mem_union,plan_X,plan_W] at hx
    exact (artificial_star G d A r low k x).trans (reg x (mem_union.mpr hx))
  · rintro ⟨k,x⟩ hx
    simp only [mem_union,plan_X,plan_W] at hx
    rw [artificial_star G d A r low,off x (fun h => hx (mem_union.mp h)),Nat.add_zero]

end
end MultiTotal.Switch
