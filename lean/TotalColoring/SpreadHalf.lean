import TotalColoring.SpreadMass
import TotalColoring.BalanceLift
import TotalColoring.BalanceSignals

/-! The two child palettes receive exactly the signed partitions
of the multiset of missing colors. -/

namespace TotalColoring.Spread

open Finset Kempe Oriented.System
open scoped Classical
noncomputable section

variable {V C D K : Type} {G : SimpleGraph V} (e : D ↪ C) (pair : D ≃ K × Bool)

def half (b : Bool) : K ↪ C where
  toFun i := e (pair.symm (i,b))
  inj' _ _ h := (Prod.mk.inj (pair.symm.injective (e.injective h))).1

theorem half_mem (b : Bool) (c : C) (hc : c ∈ Set.range (half e pair b)) :
    c ∈ Set.range e :=
  let ⟨i,hi⟩ := hc
  ⟨pair.symm (i,b),hi⟩

theorem half_split (c : C) (hc : c ∈ Set.range e) :
    c ∈ Set.range (half e pair false) ∨ c ∈ Set.range (half e pair true) := by
  obtain ⟨a,rfl⟩ := hc
  obtain ⟨⟨i,b⟩,rfl⟩ := pair.symm.surjective a
  cases b
  · exact .inl ⟨i,rfl⟩
  · exact .inr ⟨i,rfl⟩

theorem half_apart (c : C) (hc : c ∈ Set.range (half e pair false)) :
    c ∉ Set.range (half e pair true) := by
  obtain ⟨a,rfl⟩ := hc
  rintro ⟨b,hb⟩
  have eq : (b,true) = (a,false) := pair.symm.injective (e.injective hb)
  cases eq

variable [Fintype D] [Fintype K] (U : Finset V)

private theorem half_mass (A : Classes G C) (B : Classes G D)
    (link : ∀ a x, A.free (e a) x ↔ B.free a x) (b : Bool) (w : V → ℝ) :
    mass (slice A (half e pair b)) U w =
      ∑ z : ↥(holes B U), if (pair z.val.2).2 = b then w z.val.1 else 0 := by
  rw [mass_eq, sum_coe_sort (holes B U) (fun z => if (pair z.2).2 = b then w z.1 else 0),
    ← sum_filter]
  unfold site
  rw [sum_coe_sort (holes (slice A (half e pair b)) U) (fun z => w z.1)]
  refine sum_bij (fun z _ => (z.1, pair.symm (z.2,b))) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨hu,hf⟩ := mem_holes.mp hz
    exact mem_filter.mpr ⟨mem_holes.mpr ⟨hu,(link _ _).mp hf⟩, by simp⟩
  · intro z _ y _ eq
    obtain ⟨h1,h2⟩ := Prod.mk.inj eq
    exact Prod.ext h1 (Prod.mk.inj (pair.symm.injective h2)).1
  · rintro ⟨x,a⟩ hz
    obtain ⟨hm,hb⟩ := mem_filter.mp hz
    obtain ⟨hx,hf⟩ := mem_holes.mp hm
    have eq : pair.symm ((pair a).1,b) = a := by
      change (pair a).2 = b at hb
      rw [← hb, Prod.mk.eta, Equiv.symm_apply_apply]
    refine ⟨(x, (pair a).1), mem_holes.mpr ⟨hx, (link (pair.symm ((pair a).1,b)) x).mpr ?_⟩,
      Prod.ext rfl eq⟩
    rwa [eq]

variable {fine coarse : Finset (Finset V)} {flip : V → Prop}
    (A : Classes G C) (H : Doubles (slice A e) fine coarse flip pair) (f : H.Signal → Bool)

theorem turn_mass (b : Bool) (w : V → ℝ) :
    mass (slice (turn A e H f) (half e pair b)) U w =
      ∑ z : ↥(holes (slice A e) U),
        if flipBy (pair z.val.2).2 (f (H.signal (pair z.val.2).1 z.val.1)) = b
        then w z.val.1 else 0 := by
  rw [half_mass e pair U _ _ (turn_free A e H f)]
  symm
  apply Fintype.sum_equiv (H.move f U)
  intro z
  rw [H.move_vertex, H.move_color]

end
end TotalColoring.Spread
