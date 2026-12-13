import TotalColoring.SwitchSeparated
import TotalColoring.SwitchWaiting
import TotalColoring.SwitchLight

/-! Give each exterior vertex the unique early color that misses it,
if there is one. The waiting set and light contacts after switching
are bounded by the tests on the selected paths. -/

namespace TotalColoring.Oriented.System

open Finset Selection Extraction
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} {D : System C S n (τ₁ / d) τ} (h : D.Link G X A j w θ B)
    (T : (D.menu h).Parameters R) {H : Transfers V C}
    {L : SimpleGraph V} {M : Classes L C}

def Classes.paint (M : Classes L C) (x : V) : Option C :=
  if e : ∃ c, M.free c x then some e.choose else none

theorem Separated.painted (sep : Separated h T M) {x : V} (hx : x ∈ S) (c : C) :
    M.paint x = some c ↔ M.free c x := by
  unfold Classes.paint
  split
  next e =>
    rw [Option.some.injEq]
    exact ⟨fun eq => eq ▸ e.choose_spec, sep.unique x hx _ c e.choose_spec⟩
  next e => exact iff_of_false (by simp) (fun a => e ⟨c, a⟩)

theorem Separated.proper (sep : Separated h T M) {x y : Z}
    (adj : (constraint G d θ X A).Adj x y) (c : C) :
    ¬(M.paint (j x) = some c ∧ M.paint (j y) = some c) := by
  rintro ⟨px, py⟩
  have hx := h.incl x adj.1
  have hy := h.incl y adj.2.1
  apply sep.apart _ hx _ hy (j.injective.ne adj.2.2.1) c
    ((sep.painted _ _ hx c).mp px) ((sep.painted _ _ hy c).mp py)
  let e := embed V C (Route V n)
  let k := j.trans e
  change k y ∈ closed G d θ X A k (S.map e) (k x)
  rw [Contacts.closed_at k (fun v hv => mem_map.mpr ⟨j v, h.incl v hv, rfl⟩) x adj.1]
  exact mem_insert_of_mem (mem_map.mpr ⟨y, by rw [SimpleGraph.mem_neighborFinset]; exact adj, rfl⟩)

variable (K : Trial V C n → Run (Trial V C n) R → Prop) (z : Run (Trial V C n) R)
    (F : D.Pack H (fun p => K p z)) (U : D.Realization H M)

theorem switch_waiting (Y : Finset Z) (incl : Y ⊆ X) :
    (Y.filter fun x => (F.switched U).paint (j x) = none).card ≤
      (D.processData h T).waiting K (Y.map (j.trans (embed V C (Route V n)))) z := by
  refine D.le_waiting_embed h T K z Y (fun x hx => h.incl x (incl hx)) _ ?_
  intro p x hp hx
  have free : (F.switched U).free p.1 (j x) :=
    (F.misses U hx.1).mpr (.inr ⟨p, hp, rfl, hx⟩)
  simp [Classes.paint, show ∃ c, (F.switched U).free c (j x) from ⟨_, free⟩]

theorem switch_light {P : Type} (weight : P → V → ℝ) (nn : ∀ s v, 0 ≤ weight s v)
    {t θ' ν : ℝ} (le : t ≤ θ') (pos : 0 ≤ ν) (c : C) (s : P)
    (previous : (∑ x ∈ S.filter (M.free c), if weight s x ≤ θ' then weight s x else 0) ≤ ν)
    (load : (realContacts S n weight nn t θ' ν le pos).load K c s θ' z ≤ ν) :
    (∑ x ∈ S.filter ((F.switched U).free c), if weight s x ≤ θ' then weight s x else 0) ≤
      2 * ν := by
  let Y := S.filter fun x => ∃ p, K p z ∧ p.1 = c ∧ RealEnd S p x
  have eq : S.filter ((F.switched U).free c) = S.filter (M.free c) ∪ Y := by
    ext x
    by_cases hx : x ∈ S
    · simp [hx, Y, F.misses U hx]
    · simp [hx, Y]
  rw [eq]
  exact realEnd_light_union weight nn le pos K z c s (fun _ hx => (mem_filter.mp hx).2)
    previous load

end
end TotalColoring.Oriented.System
