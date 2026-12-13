import TotalColoring.BalanceSignalsData
import TotalColoring.KempeSignals

/-! Section 6. Outside the coarse parts a vertex has no pairing
edge. Two free colors at the same vertex give an isolated component.
All other affected elements inject into the two unpaired ends. -/

namespace TotalColoring.Kempe.Doubles

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V C I W : Type} {G : SimpleGraph V} {A : Classes G C}
    {fine coarse : Finset (Finset V)} {flip : V → Prop} {pair : C ≃ I × Bool}
    (D : Doubles A fine coarse flip pair)

theorem signal_cases {i j : I} {x : V} {b : (D.graph i).ConnectedComponent}
    (h : D.signal j x = ⟨i, b⟩) :
    j = i ∧ (D.graph i).connectedComponentMk x = b := by
  have eq : j = i := congrArg Sigma.fst h
  subst j
  exact ⟨rfl, eq_of_heq (Sigma.mk.inj h).2⟩

theorem two_of_free [Fintype V] [Fintype W] (v : W → V) (col : W → C)
    (inj : Function.Injective fun x => (v x, col x)) (free : ∀ x, A.free (col x) (v x))
    (out : ∀ x S, S ∈ coarse → v x ∉ S) (b : D.Signal) :
    (univ.filter fun x => D.signal (pair (col x)).1 (v x) = b).card ≤ 2 := by
  obtain ⟨i, c⟩ := b
  let a := pair.symm (i, false)
  let d := pair.symm (i, true)
  let U := univ.filter fun x => D.signal (pair (col x)).1 (v x) = ⟨i, c⟩
  have hit (x) (hx : x ∈ U) :
      (pair (col x)).1 = i ∧ (D.graph i).connectedComponentMk (v x) = c :=
    D.signal_cases (mem_filter.mp hx).2
  have unpaired (x : W) : ¬∃ y, (D i).outer.R (v x) y := by
    rintro ⟨y, edge⟩
    obtain ⟨S, hs, hx, _⟩ := (D i).outer.inside edge
    exact out x S hs hx
  change U.card ≤ 2
  by_cases both : ∃ x ∈ U, ¬used A a (v x) ∧ ¬used A d (v x)
  · obtain ⟨x, hx, left, right⟩ := both
    have none (z : V) : ¬(D.graph i).Adj (v x) z := by
      rw [trails_adj]
      rintro (ha | hd | h)
      · exact left ⟨z, ha⟩
      · exact right ⟨z, hd⟩
      · exact unpaired x ⟨z, h⟩
    have isolated {z : V} (eq : (D.graph i).connectedComponentMk (v x) =
        (D.graph i).connectedComponentMk z) : v x = z := by
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact eq
      cases p with
      | nil => rfl
      | cons h _ => exact (none _ h).elim
    have same (y) (hy : y ∈ U) : v x = v y :=
      isolated ((hit x hx).2.trans (hit y hy).2.symm)
    refine le_trans (card_le_card_of_injOn (fun y => (pair (col y)).2)
      (t := (univ : Finset Bool)) (fun _ _ => mem_univ _) ?_) (by simp)
    intro y hy z hz eq
    exact inj (Prod.ext ((same y hy).symm.trans (same z hz))
      (pair.injective (Prod.ext ((hit y hy).1.trans (hit z hz).1.symm) eq)))
  have one (x) (hx : x ∈ U) :
      (col x = a ∧ ¬used A a (v x) ∧ used A d (v x)) ∨
      (col x = d ∧ ¬used A d (v x) ∧ used A a (v x)) := by
    have miss := (free_iff_not_used _ _ _).mp (free x)
    have addr : col x = pair.symm (i, (pair (col x)).2) := by
      rw [← (hit x hx).1, Prod.mk.eta, Equiv.symm_apply_apply]
    cases bit : (pair (col x)).2
    · rw [bit] at addr
      rw [addr] at miss
      exact .inl ⟨addr, miss, by_contra fun hd => both ⟨x, hx, miss, hd⟩⟩
    · rw [bit] at addr
      rw [addr] at miss
      exact .inr ⟨addr, miss, by_contra fun ha => both ⟨x, hx, ha, miss⟩⟩
  refine le_trans (card_le_card_of_injOn v ?_ ?_) (trails_ends_le A a d (D i).outer c)
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _, (hit x hx).2, ?_, unpaired x⟩
    rcases one x hx with ⟨_, ha, hd⟩ | ⟨_, hd, ha⟩
    · exact iff_of_false ha (not_not.mpr hd)
    · exact iff_of_true ha hd
  · intro x hx y hy eq
    refine inj (Prod.ext eq ?_)
    have hy' := one y hy
    rw [← eq] at hy'
    rcases one x hx with ⟨h, ha, hd⟩ | ⟨h, hd, ha⟩ <;>
      rcases hy' with ⟨g, ga, gd⟩ | ⟨g, gd, ga⟩
    · exact h.trans g.symm
    · exact (ha ga).elim
    · exact (hd gd).elim
    · exact h.trans g.symm

variable [Fintype C]

theorem two [Fintype V] (U : Finset V) (out : ∀ x ∈ U, ∀ S ∈ coarse, x ∉ S) (b : D.Signal) :
    (univ.filter fun x : ↥(holes A U) => D.signal (pair x.val.2).1 x.val.1 = b).card ≤ 2 :=
  D.two_of_free (fun x : ↥(holes A U) => x.val.1) (fun x => x.val.2)
    Subtype.val_injective (fun x => (mem_holes.mp x.property).2)
    (fun x => out _ (mem_holes.mp x.property).1) b

variable (f : D.Signal → Bool) (U : Finset V)

def move : ↥(holes A U) ≃ ↥(holes (D.altered f) U) := by
  refine (Equiv.prodCongrRight (action pair (D.choice f))).subtypeEquiv ?_
  intro x
  rw [mem_holes, mem_holes]
  exact and_congr_right fun _ =>
    (recolor_free A _ (D.compatible f) x.2 x.1).symm

@[simp] theorem move_vertex (x : ↥(holes A U)) : (D.move f U x).val.1 = x.val.1 := rfl

theorem move_color_eq (x : ↥(holes A U)) :
    (D.move f U x).val.2 = action pair (D.choice f) x.val.1 x.val.2 := rfl

theorem move_color (x : ↥(holes A U)) : pair (D.move f U x).val.2 =
    ((pair x.val.2).1, flipBy (pair x.val.2).2 (f (D.signal (pair x.val.2).1 x.val.1))) :=
  action_apply pair (D.choice f) x.val.1 x.val.2

end
end TotalColoring.Kempe.Doubles
