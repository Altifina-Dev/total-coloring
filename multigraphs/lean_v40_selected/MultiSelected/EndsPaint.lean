import MultiSelected.Ends
import TotalColoring.SwitchLight

/-! Label a live site by its predicted missing color, if present.
Old labels and the selected endpoints pay separately for light contacts. -/

namespace TotalColoring.Oriented.System

open Finset Selection Extraction
open scoped Classical
noncomputable section

def labelOf {V C : Type} (old : C → V → Prop) (x : V) : Option C :=
  if e : ∃ c, old c x then some e.choose else none

theorem labelOf_none {V C : Type} (old : C → V → Prop) (x : V) :
    labelOf old x = none ↔ ∀ c, ¬old c x := by
  simp [labelOf]

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} {D : System C S n (τ₁ / d) τ} {h : D.Multilink G X A j w θ B}
    {T : (D.multiMenu h).Parameters R} {old : C → V → Prop}

theorem MultiSeparated.painted (sep : D.MultiSeparated h T old) {x : V} (hx : x ∈ S) (c : C) :
    labelOf old x = some c ↔ old c x := by
  unfold labelOf
  split
  next e =>
    rw [Option.some.injEq]
    exact ⟨fun eq => eq ▸ e.choose_spec, sep.unique x hx _ c e.choose_spec⟩
  next e => exact iff_of_false (by simp) (fun a => e ⟨c, a⟩)

theorem MultiSeparated.proper (sep : D.MultiSeparated h T old) {x y : Z}
    (adj : (constraint G d θ X A).Adj x y) (c : C) :
    ¬(labelOf old (j x) = some c ∧ labelOf old (j y) = some c) := by
  rintro ⟨px,py⟩
  have hx := h.incl x adj.1
  have hy := h.incl y adj.2.1
  apply sep.apart _ hx _ hy (j.injective.ne adj.2.2.1) c
    ((sep.painted hx c).mp px) ((sep.painted hy c).mp py)
  let e := embed V C (Route V n)
  let k := j.trans e
  change k y ∈ closed G d θ X A k (S.map e) (k x)
  rw [Contacts.closed_at k (fun v hv => mem_map.mpr ⟨j v, h.incl v hv, rfl⟩) x adj.1]
  exact mem_insert_of_mem (mem_map.mpr ⟨y, by rw [SimpleGraph.mem_neighborFinset]; exact adj, rfl⟩)

theorem MultiSeparated.independent (sep : D.MultiSeparated h T old)
    (s : D.Screen) (eq : s.near = MultiTotal.First.Contacts.near G d θ X A j)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (c : C) (a : old c x) (b : old c y) :
    y ∉ s.near x :=
  fun adj => sep.apart _ hx _ hy ne c a b ((D.multi_closed_iff h s eq x hx y).mpr (.inr adj))

theorem multi_switch_light {P Ω : Type} (old : C → V → Prop)
    (K : Trial V C n → Ω → Prop) (z : Ω) (weight : P → V → ℝ) (nn : ∀ s v, 0 ≤ weight s v)
    {t θ' ν : ℝ} (le : t ≤ θ') (pos : 0 ≤ ν) (c : C) (s : P)
    (previous : (∑ x ∈ S.filter (old c), if weight s x ≤ θ' then weight s x else 0) ≤ ν)
    (load : (realContacts S n weight nn t θ' ν le pos).load K c s θ' z ≤ ν) :
    (∑ x ∈ S.filter (predicted S old (fun p => K p z) c),
      if weight s x ≤ θ' then weight s x else 0) ≤ 2 * ν := by
  let Y := S.filter fun x => ∃ p, K p z ∧ c = p.1 ∧ RealEnd S p x
  have eq : S.filter (predicted S old (fun p => K p z) c) = S.filter (old c) ∪ Y := by
    ext x
    simp only [Y, mem_filter, predicted, mem_union, and_or_left]
  rw [eq]
  refine realEnd_light_union weight nn le pos K z c s ?_ previous load
  intro x hx
  obtain ⟨p,hp,col,he⟩ := (mem_filter.mp hx).2
  exact ⟨p,hp,col.symm,he⟩

end
end TotalColoring.Oriented.System
