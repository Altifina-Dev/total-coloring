import MultiType.Side
import MultiType.Blocked

/-! Local statements that persist when other cores are colored. -/

namespace MultiTotal.Typed

open Finset Slots TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype E] {G : Graph V E} (H : Parts I V)
    [Fintype C] [DecidableEq C] (P : (G.spanning (G.keptEdges H)).Painting C)

def region (i : I) := H.part i ∪ H.part (H.opposite i)

structure Ready (i : I) (cost : ℝ) (v u : V → C) : Prop where
  free : ∀ x ∈ region H i, ¬P.hit (v x) x ∧ ¬P.hit (u x) x ∧ v x ≠ u x
  ordinary : H.opposite i = i → ∀ c, Even ((H.part i).filter fun x => c ∈ palette P v u x).card
  paired : H.opposite i ≠ i → ∀ c, ((H.part i).filter fun x => c ∈ palette P v u x).card =
    ((H.part (H.opposite i)).filter fun x => c ∈ palette P v u x).card
  missing : ∀ S ∈ ({H.part i,H.part (H.opposite i)} : Finset (Finset V)), ∀ c,
    ((S.filter fun x => c ∉ palette P v u x).card:ℝ) ≤ cost

variable {H P} {i : I} {cost : ℝ} {v u f w : V → C}

theorem Ready.congr (fv : ∀ x ∈ region H i, f x = v x)
    (wu : ∀ x ∈ region H i, w x = u x) (h : Ready H P i cost v u) :
    Ready H P i cost f w := by
  have eq (x) (hx : x ∈ region H i) : palette P f w x = palette P v u x := by
    ext c
    simp only [mem_palette,fv x hx,wu x hx]
  have same (S : Finset V) (hs : S ⊆ region H i) (c : C) :
      S.filter (fun x => c ∈ palette P f w x) = S.filter (fun x => c ∈ palette P v u x) :=
    filter_congr fun x hx => by rw [eq x (hs hx)]
  constructor
  · intro x hx
    rw [fv x hx,wu x hx]
    exact h.free x hx
  · intro fixed c
    rw [same _ subset_union_left]
    exact h.ordinary fixed c
  · intro pair c
    rw [same _ subset_union_left,same _ subset_union_right]
    exact h.paired pair c
  · intro S hs c
    have sub : S ⊆ region H i := by
      rcases mem_insert.mp hs with rfl | last
      · exact subset_union_left
      rw [mem_singleton.mp last]
      exact subset_union_right
    have equal : S.filter (fun x => c ∉ palette P f w x) =
        S.filter (fun x => c ∉ palette P v u x) := filter_congr fun x hx => by rw [eq x (sub hx)]
    rw [equal]
    exact h.missing _ hs c

theorem Ready.flip (h : Ready H P i cost v u) : Ready H P (H.opposite i) cost v u := by
  constructor
  · rw [region,H.inv,union_comm]
    exact h.free
  · intro eq
    rw [H.inv] at eq
    rw [← eq]
    exact h.ordinary eq.symm
  · intro pair c
    rw [H.inv] at pair ⊢
    exact (h.paired (Ne.symm pair) c).symm
  · rw [H.inv,pair_comm]
    exact h.missing

theorem omissions {S : Finset V}
    (free : ∀ x ∈ S, ¬P.hit (v x) x)
    (ok : ∀ x ∈ S, ¬P.hit (u x) x ∧ v x ≠ u x)
    (bd : ∀ c, (loss P S v u c:ℝ) ≤ cost) (c : C) :
    ((S.filter fun x => c ∉ palette P v u x).card:ℝ) ≤ cost := by
  have eq := card_filter_add_card_filter_not (s := S) (fun x => c ∈ palette P v u x)
  rw [support_palette P S v u free ok c] at eq
  have lo := support_bound P S v u free ok c
  apply le_trans _ (bd c)
  apply Nat.cast_le.mpr
  unfold loss
  omega

theorem outside {g : V → C}
    (allowed : ∀ x ∈ region H i, v x ∉ blocked G P g x)
    (x : V) (hx : x ∈ region H i) (y : V) (hy : y ∉ region H i)
    (adj : G.underlying.Adj x y) : v x ≠ g y := by
  intro eq
  apply allowed x hx
  rw [eq]
  rcases mem_union.mp hx with l | r
  · exact blocked_adj G H P g l (fun e => hy (mem_union_right _ e)) adj
  · apply blocked_adj G H P g r _ adj
    rw [H.inv]
    exact fun e => hy (mem_union_left _ e)

end
end MultiTotal.Typed
