import MultiDivision.Keep
import MultiDivision.Signals
import TotalColoring.DivideScheme
import TotalColoring.KempeBits

/-! Every binary division keeps the full named-edge coloring,
the two missing colors at each waiting vertex, and the invariant
for unsigned part counts and signed pair counts. -/

namespace MultiTotal.Bits

open Finset Graph TotalColoring
open TotalColoring.Kempe (flipBy action_apply exists_bits)
open scoped Classical
noncomputable section

structure Round {V E W : Type} [Fintype V] (G : Graph V E) (C : Type)
    (F : PairedParts V) (e : W → V) where
  A : G.Painting C
  bal : F.Ready A
  slots : Slots A e

namespace Round

variable {V E C W I T : Type} [Fintype V] {G : Graph V E} {F : PairedParts V} {e : W → V}
    (z : Round G C F e)
    {pair : C ≃ I × Bool} (H : Pairs z.A F pair) (f : H.Signal → Bool)

def turn (H : Pairs z.A F pair) (f : H.Signal → Bool) : Round G C F e where
  A := H.altered f
  bal := H.ready f z.bal
  slots := z.slots.move _ (H.compatible f)

theorem turn_color (x : W × Fin 2) :
    pair ((z.turn H f).slots.color x) =
      ((pair (z.slots.color x)).1, flipBy (pair (z.slots.color x)).2
        (f (H.signal (pair (z.slots.color x)).1 (e x.1)))) :=
  action_apply pair (H.choice f) (e x.1) (z.slots.color x)

def address (addr : ℕ → C → T) (state : ℕ × Round G C F e) (x : W × Fin 2) :=
  addr state.1 (state.2.slots.color x)

theorem refines (addr : ℕ → C → T) (i : ℕ)
    (keep : ∀ c d, (pair c).1 = (pair d).1 → addr i c = addr i d)
    (step : ∀ c d, addr (i + 1) c = addr (i + 1) d →
      addr i c = addr i d ∧ (pair c).2 = (pair d).2) :
    Divide.Refines (address addr (i,z)) (address addr (i + 1, z.turn H f))
      (fun x => flipBy (pair (z.slots.color x)).2
        (f (H.signal (pair (z.slots.color x)).1 (e x.1)))) := by
  intro x y heq
  obtain ⟨eq, bit⟩ := step ((z.turn H f).slots.color x)
    ((z.turn H f).slots.color y) heq
  have same (u) : addr i ((z.turn H f).slots.color u) = addr i (z.slots.color u) :=
    keep _ _ (by rw [z.turn_color])
  rw [z.turn_color, z.turn_color] at bit
  exact ⟨(same x).symm.trans (eq.trans (same y)), bit⟩

end Round

variable {V E C W : Type} [Fintype V] [Fintype C] {G : Graph V E}
    (F : PairedParts V) (e : W → V)

theorem initial [Fintype E] (A : G.Painting C)
    (two : ∀ x, G.deg (e x) + 2 = Fintype.card C) :
    Nonempty (Round G C F e) := by
  obtain ⟨B,h⟩ := A.evenly F.grouping
  have count (x) : (univ.filter fun c => ¬ B.hit c (e x)).card = 2 := by
    exact Nat.add_left_cancel ((missing B (e x)).trans (two x).symm)
  obtain ⟨slot⟩ := exists_slots B e count
  exact ⟨⟨B,h,slot⟩⟩

private theorem compare_filters {X : Type} [Fintype X] {P Q : X → Prop}
    [DecidablePred P] [DecidablePred Q] (eq : ∀ x, P x → Q x) :
    (univ.filter P).card ≤ (univ.filter Q).card :=
  card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, eq x (mem_filter.mp hx).2⟩

variable [Fintype W] (inj : Function.Injective e) (out : ∀ x S, S ∈ F.blocks → e x ∉ S)

include inj out in
theorem divisions {m : ℕ} (size : Fintype.card C = 2 ^ m) :
    ∃ addr : ℕ → C → (Fin m → Bool), Function.Injective (addr m) ∧
      Divide.Scheme (fun i (z : ℕ × Round G C F e) => i = z.1)
        (Round.address addr) m := by
  obtain ⟨addr, _, last, split⟩ := exists_bits size
  refine ⟨addr, last, ?_⟩
  rintro i hi ⟨r,z⟩ (hr : i = r)
  subst r
  obtain ⟨I, inst, pair, keep, step⟩ := split i hi
  let _ := inst
  obtain ⟨H⟩ := exists_pairs z.A F pair
  refine ⟨H.Signal, Fintype.ofFinite _, fun x => H.signal (pair (z.slots.color x)).1 (e x.1),
    fun x => flipBy (pair (z.slots.color x)).2, ?_, fun f => ?_⟩
  · intro b
    refine le_trans ?_ (H.two z.slots inj out b)
    exact @compare_filters _ _ _ _ (fun _ => Classical.propDecidable _) _ (fun _ h => h)
  exact ⟨(i + 1, z.turn H f), rfl, z.refines H f addr i keep step⟩

end
end MultiTotal.Bits
