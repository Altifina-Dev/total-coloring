import TotalColoring.KempeParallel
import TotalColoring.KempeSlots

/-! A sign controls at most two slots. If both colours of the pair
are free at one waiting vertex, it is isolated in the chain graph.
Otherwise the slots inject into the unpaired ends of one component. -/

namespace TotalColoring.Kempe.Pairs

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V C I W : Type} {G : SimpleGraph V} {A : Classes G C}
    {parts : Finset (Finset V)} {pair : C ≃ I × Bool} (H : Pairs A parts pair)

private theorem unpack {i j : I} {x : V} {b : (H.graph i).ConnectedComponent}
    (h : H.signal j x = ⟨i, b⟩) :
    j = i ∧ (H.graph i).connectedComponentMk x = b := by
  have eq : j = i := congrArg Sigma.fst h
  subst j
  exact ⟨rfl, eq_of_heq (Sigma.mk.inj h).2⟩

private theorem isolated {J : SimpleGraph V} {x y : V}
    (none : ∀ z, ¬J.Adj x z) (eq : J.connectedComponentMk x = J.connectedComponentMk y) :
    x = y := by
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact eq
  cases p with
  | nil => rfl
  | cons h _ => exact (none _ h).elim

variable [Fintype W] [Fintype V] {e : W → V}

theorem two (s : Slots A e) (inj : Function.Injective e)
    (out : ∀ x S, S ∈ parts → e x ∉ S) (b : H.Signal) :
    (univ.filter fun x : W × Fin 2 => H.signal (pair (s.color x)).1 (e x.1) = b).card ≤ 2 := by
  obtain ⟨i, c⟩ := b
  let a := pair.symm (i, false)
  let d := pair.symm (i, true)
  let U := univ.filter fun x : W × Fin 2 => H.signal (pair (s.color x)).1 (e x.1) = ⟨i, c⟩
  have hit (x) (hx : x ∈ U) :
      (pair (s.color x)).1 = i ∧ (H.graph i).connectedComponentMk (e x.1) = c :=
    H.unpack (mem_filter.mp hx).2
  have unpaired (x : W) : ¬∃ y, (H i).R (e x) y := by
    rintro ⟨y, edge⟩
    obtain ⟨S, hs, hx, _⟩ := (H i).inside edge
    exact out x S hs hx
  change U.card ≤ 2
  by_cases both : ∃ x ∈ U, ¬used A a (e x.1) ∧ ¬used A d (e x.1)
  · obtain ⟨x, hx, left, right⟩ := both
    have none (z : V) : ¬(H.graph i).Adj (e x.1) z := by
      rw [chains_adj]
      rintro (ha | hd | h)
      · exact left ⟨z, ha⟩
      · exact right ⟨z, hd⟩
      · exact unpaired x.1 ⟨z, h⟩
    have same (y) (hy : y ∈ U) : x.1 = y.1 :=
      inj (isolated none ((hit x hx).2.trans (hit y hy).2.symm))
    refine le_trans (card_le_card_of_injOn Prod.snd (t := (univ : Finset (Fin 2)))
      (fun _ _ => mem_univ _) ?_) (by simp)
    exact fun y hy z hz eq => Prod.ext ((same y hy).symm.trans (same z hz)) eq
  have one (x) (hx : x ∈ U) :
      (s.color x = a ∧ ¬used A a (e x.1) ∧ used A d (e x.1)) ∨
      (s.color x = d ∧ ¬used A d (e x.1) ∧ used A a (e x.1)) := by
    have free : ¬used A (s.color x) (e x.1) :=
      (free_iff_not_used _ _ _).mp ((s.exact_free _ _).mpr ⟨x.2, rfl⟩)
    have addr : s.color x = pair.symm (i, (pair (s.color x)).2) := by
      rw [← (hit x hx).1, Prod.mk.eta, Equiv.symm_apply_apply]
    cases bit : (pair (s.color x)).2
    · rw [bit] at addr
      rw [addr] at free
      exact .inl ⟨addr, free, by_contra fun hd => both ⟨x, hx, free, hd⟩⟩
    · rw [bit] at addr
      rw [addr] at free
      exact .inr ⟨addr, free, by_contra fun ha => both ⟨x, hx, ha, free⟩⟩
  refine le_trans (card_le_card_of_injOn (fun x => e x.1) ?_ ?_) (chains_ends_le A a d (H i) c)
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _, (hit x hx).2, ?_, unpaired x.1⟩
    rcases one x hx with ⟨_, ha, hd⟩ | ⟨_, hd, ha⟩
    · exact iff_of_false ha (not_not.mpr hd)
    · exact iff_of_true ha hd
  · rintro ⟨x, j⟩ hx ⟨y, k⟩ hy eq
    have xy : x = y := inj eq
    subst y
    apply congrArg (Prod.mk x)
    apply s.inj x
    rcases one _ hx with ⟨h, ha, hd⟩ | ⟨h, hd, ha⟩ <;>
      rcases one _ hy with ⟨g, ga, gd⟩ | ⟨g, gd, ga⟩
    · exact h.trans g.symm
    · exact (ha ga).elim
    · exact (hd gd).elim
    · exact h.trans g.symm

end
end TotalColoring.Kempe.Pairs
