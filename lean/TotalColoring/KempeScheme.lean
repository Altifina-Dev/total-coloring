import TotalColoring.KempeState
import TotalColoring.KempeSignals
import TotalColoring.KempeBits
import TotalColoring.KempeSingle

/-! All levels of the palette partition are realized by actual
Kempe changes. The address of a slot is determined by the current
level and the color missing at that slot. -/

namespace TotalColoring.Kempe

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V C W : Type} [Fintype V] [Fintype C] {G : SimpleGraph V}
    (parts : Finset (Finset V)) (sep : ∀ S ∈ parts, ∀ T ∈ parts, S ≠ T → Disjoint S T)
    (e : W → V)

include sep in
theorem initial (A : Classes G C) (full : A.covers)
    (two : ∀ x, (univ.filter fun c => A.free c (e x)).card = 2) :
    Nonempty (Stage G C parts e) := by
  obtain ⟨B, cover, bal⟩ := exists_balanced A full parts sep
  obtain ⟨slot⟩ := exists_slots B e (two_of_cover A B e full cover two)
  exact ⟨⟨B, cover, bal, slot⟩⟩

private theorem compare_filters {X : Type} [Fintype X] {P Q : X → Prop}
    [DecidablePred P] [DecidablePred Q] (eq : ∀ x, P x → Q x) :
    (univ.filter P).card ≤ (univ.filter Q).card :=
  card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, eq x (mem_filter.mp hx).2⟩

variable [Fintype W] (inj : Function.Injective e) (out : ∀ x S, S ∈ parts → e x ∉ S)

include sep inj out in
theorem divisions {m : ℕ} (size : Fintype.card C = 2 ^ m) :
    ∃ addr : ℕ → C → (Fin m → Bool), Function.Injective (addr m) ∧
      Divide.Scheme (fun i (z : ℕ × Stage G C parts e) => i = z.1)
        (Stage.address addr) m := by
  obtain ⟨addr, _, last, split⟩ := exists_bits size
  refine ⟨addr, last, ?_⟩
  rintro i hi ⟨r,z⟩ (hr : i = r)
  subst r
  obtain ⟨I, inst, pair, keep, step⟩ := split i hi
  let _ := inst
  obtain ⟨H⟩ := exists_pairs z.A parts sep pair
  refine ⟨H.Signal, Fintype.ofFinite _, fun x => H.signal (pair (z.slots.color x)).1 (e x.1),
    fun x => flipBy (pair (z.slots.color x)).2, ?_, fun f => ?_⟩
  · intro b
    refine le_trans ?_ (H.two z.slots inj out b)
    exact @compare_filters _ _ _ _ (fun _ => Classical.propDecidable _) _ (fun _ h => h)
  exact ⟨(i + 1, z.turn sep H f), rfl, z.refines sep H f addr i keep step⟩

end
end TotalColoring.Kempe
