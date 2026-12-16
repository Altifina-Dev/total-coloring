-- Adapted for Lean 4.34.1 from Juan Pablo Traverso Gianini's Apache-2.0 proofs.
-- See LICENSE. Imports narrowed, modules grouped, exposure markers removed.
-- jtraverso/shannon-edge-colouring d590cfeb50d88710b454905f896aab928fcb5156
-- jtraverso/goldberg-seymour 76b97d2544ab1d30f00833e99270c19f964055df
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

-- Source module ShannonColouring.Defs
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Edge colourings of multigraphs: definitions

A finite loopless multigraph on `V` is an edge family `ends : ι → V × V` with distinct endpoints
(parallel edges allowed). A proper edge colouring gives edges sharing an endpoint different colours.
-/


namespace ShannonColouring

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

/-- Edge `i` is incident with vertex `v`. -/
def Incident (ends : ι → V × V) (i : ι) (v : V) : Prop := (ends i).1 = v ∨ (ends i).2 = v

/-- The degree of `v`: the number of edges incident with `v`. -/
def degree (ends : ι → V × V) (v : V) : ℕ :=
  (Finset.univ.filter fun i => (ends i).1 = v ∨ (ends i).2 = v).card

/-- `c` is a proper edge colouring: distinct edges sharing an endpoint get different colours. -/
def IsProperEdgeColouring (ends : ι → V × V) {k : ℕ} (c : ι → Fin k) : Prop :=
  ∀ i j, i ≠ j → (∃ v, Incident ends i v ∧ Incident ends j v) → c i ≠ c j

end ShannonColouring

-- Source module ShannonColouring.PathEnds
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Components of graphs of maximum degree two

In a finite simple graph of maximum degree at most `2`, a connected component contains at most
two vertices of degree at most `1`. This is the combinatorial fact behind Kempe-chain arguments:
a two-coloured subgraph of a properly edge-coloured graph has maximum degree `2`, so each of its
components is a path or a cycle, and a path has only two ends.
-/


namespace ShannonColouring

open SimpleGraph

/-- In a finite simple graph of maximum degree at most `2`, three distinct vertices of degree at
most `1` can not lie in a common connected component. -/
theorem not_three_ends_in_component {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hdeg : ∀ x, H.degree x ≤ 2) {u v w : V} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (hv : H.Reachable u v) (hw : H.Reachable u w) (du : H.degree u ≤ 1)
    (dv : H.degree v ≤ 1) (dw : H.degree w ≤ 1) : False := by
  classical
  set C := H.connectedComponentMk u
  set s : Set V := C.supp
  have hcon : (H.induce s).Connected := C.connected_toSimpleGraph
  have hus : u ∈ s := rfl
  have hvs : v ∈ s := (ConnectedComponent.eq.mpr hv).symm
  have hws : w ∈ s := (ConnectedComponent.eq.mpr hw).symm
  have hnb : ∀ x : s, H.neighborSet x ⊆ s := by
    intro x y hy
    have hx : (x : V) ∈ s := x.2
    change H.connectedComponentMk y = C
    rw [← hx]
    exact (ConnectedComponent.eq.mpr (Adj.reachable hy)).symm
  have hdegeq : ∀ x : s, (H.induce s).degree x = H.degree x := fun x =>
    degree_induce_of_neighborSet_subset (hnb x)
  have h1 := hcon.card_vert_le_card_edgeSet_add_one
  have h2 := sum_degrees_eq_twice_card_edges (H.induce s)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at h1
  simp only [hdegeq] at h2
  set u' : s := ⟨u, hus⟩
  set v' : s := ⟨v, hvs⟩
  set w' : s := ⟨w, hws⟩
  have hsum : ∑ x : s, H.degree x + 3 ≤ 2 * Fintype.card s := by
    have hu1 : u' ∈ (Finset.univ : Finset s) := Finset.mem_univ _
    have hv1 : v' ∈ (Finset.univ.erase u' : Finset s) := by
      simp [u', v', Subtype.ext_iff, Ne.symm huv]
    have hw1 : w' ∈ ((Finset.univ.erase u').erase v' : Finset s) := by
      simp [u', v', w', Subtype.ext_iff, Ne.symm huw, Ne.symm hvw]
    rw [← Finset.add_sum_erase _ _ hu1, ← Finset.add_sum_erase _ _ hv1,
      ← Finset.add_sum_erase _ _ hw1]
    have hrest : ∑ x ∈ ((Finset.univ.erase u').erase v').erase w', H.degree x ≤
        2 * (((Finset.univ.erase u').erase v').erase w').card := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun x _ => hdeg x
    have hc : (((Finset.univ.erase u').erase v').erase w').card + 3 = Fintype.card s := by
      rw [Finset.card_erase_of_mem hw1, Finset.card_erase_of_mem hv1,
        Finset.card_erase_of_mem hu1, Finset.card_univ]
      have : 3 ≤ Fintype.card s := by
        have := Finset.card_le_univ ({u', v', w'} : Finset s)
        rw [Finset.card_insert_of_notMem (by simp [u', v', w', Subtype.ext_iff, huv, huw]),
          Finset.card_insert_of_notMem (by simp [v', w', Subtype.ext_iff, hvw]),
          Finset.card_singleton] at this
        omega
      omega
    have du' : H.degree (u' : V) ≤ 1 := du
    have dv' : H.degree (v' : V) ≤ 1 := dv
    have dw' : H.degree (w' : V) ≤ 1 := dw
    omega
  omega

end ShannonColouring

-- Source module ShannonColouring.Kempe
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Partial edge colourings and Kempe changes

We work with colourings that are proper on a finite set `s` of edges, missing colours at
vertices, and Kempe changes: swapping two colours `α`, `γ` on all `α`/`γ`-coloured edges of a
union of components of the `α`/`γ`-subgraph.
-/


namespace ShannonColouring

variable {V ι : Type*}

/-- `c` is proper on the edge set `s`. -/
def ProperOn (ends : ι → V × V) (s : Finset ι) {k : ℕ} (c : ι → Fin k) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∃ v, Incident ends i v ∧ Incident ends j v) → c i ≠ c j

/-- The colour `δ` is missing at `x`: no edge of `s` at `x` has colour `δ`. -/
def Misses (ends : ι → V × V) (s : Finset ι) {k : ℕ} (c : ι → Fin k) (x : V) (δ : Fin k) :
    Prop :=
  ∀ i ∈ s, Incident ends i x → c i ≠ δ

variable {ends : ι → V × V} {k : ℕ}

theorem ProperOn.mono {s t : Finset ι} {c : ι → Fin k} (h : ProperOn ends s c) (hts : t ⊆ s) :
    ProperOn ends t c := fun i hi j hj => h i (hts hi) j (hts hj)

theorem Misses.mono {s t : Finset ι} {c : ι → Fin k} {x : V} {δ : Fin k}
    (h : Misses ends s c x δ) (hts : t ⊆ s) : Misses ends t c x δ := fun i hi => h i (hts hi)

/-- Colouring a new edge with a colour missing at both of its ends. -/
theorem ProperOn.extend [DecidableEq ι] {s : Finset ι} {c : ι → Fin k} (h : ProperOn ends s c) {e : ι}
    (he : e ∉ s) {δ : Fin k} (h1 : Misses ends s c (ends e).1 δ)
    (h2 : Misses ends s c (ends e).2 δ) : ProperOn ends (insert e s) (Function.update c e δ) := by
  have hm : ∀ j ∈ s, (∃ v, Incident ends e v ∧ Incident ends j v) → c j ≠ δ := by
    rintro j hj ⟨v, hev, hjv⟩
    rcases hev with rfl | rfl
    · exact h1 j hj hjv
    · exact h2 j hj hjv
  intro i hi j hj hij hv
  rw [Finset.mem_insert] at hi hj
  rcases hi with rfl | hi <;> rcases hj with rfl | hj
  · exact absurd rfl hij
  · have hje : j ≠ i := fun h => he (h ▸ hj)
    simp only [Function.update_self, Function.update_of_ne hje]
    exact (hm j hj hv).symm
  · have hie : i ≠ j := fun h => he (h ▸ hi)
    simp only [Function.update_self, Function.update_of_ne hie]
    obtain ⟨v, h1, h2⟩ := hv
    exact hm i hi ⟨v, h2, h1⟩
  · have hie : i ≠ e := fun h => he (h ▸ hi)
    have hje : j ≠ e := fun h => he (h ▸ hj)
    simp only [Function.update_of_ne hie, Function.update_of_ne hje]
    exact h i hi j hj hij hv

/-- Recolouring an edge with a colour missing at both of its ends. -/
theorem ProperOn.recolour [DecidableEq ι] {s : Finset ι} {c : ι → Fin k} (h : ProperOn ends s c) {f : ι}
    (hf : f ∈ s) {δ : Fin k} (hδ : ∀ x, Incident ends f x → Misses ends s c x δ) :
    ProperOn ends s (Function.update c f δ) := by
  have := (h.mono (Finset.erase_subset f s)).extend (Finset.notMem_erase f s)
    ((hδ _ (Or.inl rfl)).mono (Finset.erase_subset f s))
    ((hδ _ (Or.inr rfl)).mono (Finset.erase_subset f s))
  rwa [Finset.insert_erase hf] at this

/-- Colours on a vertex: in a proper colouring, distinct edges at `x` have distinct colours. -/
theorem ProperOn.ne_of_incident {s : Finset ι} {c : ι → Fin k} (h : ProperOn ends s c)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) {x : V} (hix : Incident ends i x)
    (hjx : Incident ends j x) : c i ≠ c j := h i hi j hj hij ⟨x, hix, hjx⟩

/-- Recolour an edge `f` at `u` from `β` to `α` (missing at both ends of `f`), and then colour the
new edge `e = uv` with `β`, assuming `β` is missing at `v`. -/
theorem ProperOn.recolour_extend [DecidableEq ι] {s : Finset ι} {c : ι → Fin k} (h : ProperOn ends s c) {e f : ι}
    (he : e ∉ s) (hf : f ∈ s) {α β : Fin k} (hfu : Incident ends f (ends e).1) (hcf : c f = β)
    (hα : ∀ x, Incident ends f x → Misses ends s c x α) (hβ : Misses ends s c (ends e).2 β) :
    ∃ c' : ι → Fin k, ProperOn ends (insert e s) c' := by
  have h1 := h.recolour hf hα
  refine ⟨_, h1.extend he (δ := β) ?_ ?_⟩
  · intro i hi hiu
    by_cases hif : i = f
    · subst hif
      rw [Function.update_self]
      intro hαβ
      exact hα _ hfu i hi hfu (hcf.trans hαβ.symm)
    · rw [Function.update_of_ne hif, ← hcf]
      exact h.ne_of_incident hi hf hif hiu hfu
  · intro i hi hiv
    by_cases hif : i = f
    · subst hif
      exact absurd hcf (hβ i hi hiv)
    · rw [Function.update_of_ne hif]
      exact hβ i hi hiv

/-! ### The Kempe graph and Kempe changes -/

/-- The simple graph of the `α`/`γ`-coloured edges of `s` (parallel edges merged). -/
def kempeGraph (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α γ : Fin k) :
    SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ i ∈ s, (c i = α ∨ c i = γ) ∧
    ((ends i).1 = a ∧ (ends i).2 = b ∨ (ends i).1 = b ∧ (ends i).2 = a)
  symm := ⟨by
    rintro a b ⟨hab, i, hi, hc, h⟩
    exact ⟨hab.symm, i, hi, hc, h.symm⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

theorem kempeGraph_adj_ends (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {s : Finset ι}
    {c : ι → Fin k} {α γ : Fin k} {i : ι} (hi : i ∈ s) (hc : c i = α ∨ c i = γ) :
    (kempeGraph ends s c α γ).Adj (ends i).1 (ends i).2 :=
  ⟨hloop i, i, hi, hc, Or.inl ⟨rfl, rfl⟩⟩

/-- The degree of a vertex in the Kempe graph is bounded by the number of available colours
among `α`, `γ` at that vertex. -/
theorem kempeGraph_degree_le [Fintype V] {s : Finset ι} {c : ι → Fin k} (h : ProperOn ends s c)
    {α γ : Fin k} [DecidableRel (kempeGraph ends s c α γ).Adj] (x : V) (D : Finset (Fin k))
    (hD : ∀ i ∈ s, Incident ends i x → (c i = α ∨ c i = γ) → c i ∈ D) :
    (kempeGraph ends s c α γ).degree x ≤ D.card := by
  classical
  let E := s.filter fun i => Incident ends i x ∧ (c i = α ∨ c i = γ)
  let other : ι → V := fun i => if (ends i).1 = x then (ends i).2 else (ends i).1
  have hsub : (kempeGraph ends s c α γ).neighborFinset x ⊆ E.image other := by
    intro b hb
    rw [SimpleGraph.mem_neighborFinset] at hb
    obtain ⟨hxb, i, hi, hc, hends⟩ := hb
    rw [Finset.mem_image]
    refine ⟨i, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨hi, ?_, hc⟩
      simp only [Incident]
      rcases hends with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    · simp only [other]
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · simp [h1, Ne.symm hxb]
  have hinj : Set.InjOn c E := by
    intro i hi j hj hij
    simp only [E, Finset.coe_filter, Set.mem_setOf_eq] at hi hj
    by_contra hne
    exact h.ne_of_incident hi.1 hj.1 hne hi.2.1 hj.2.1 hij
  have himg : E.image c ⊆ D := by
    intro d hd
    simp only [E, Finset.mem_image, Finset.mem_filter] at hd
    obtain ⟨i, ⟨hi, hix, hc⟩, rfl⟩ := hd
    exact hD i hi hix hc
  calc (kempeGraph ends s c α γ).degree x
      = ((kempeGraph ends s c α γ).neighborFinset x).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
    _ ≤ (E.image other).card := Finset.card_le_card hsub
    _ ≤ E.card := Finset.card_image_le
    _ = (E.image c).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ D.card := Finset.card_le_card himg

open Classical in
/-- The Kempe change: swap `α` and `γ` on the `α`/`γ`-coloured edges with first end in `T`. -/
noncomputable def kempeSwap (ends : ι → V × V) (c : ι → Fin k) (α γ : Fin k) (T : Set V) :
    ι → Fin k :=
  fun i => if (ends i).1 ∈ T ∧ (c i = α ∨ c i = γ) then Equiv.swap α γ (c i) else c i

/-- `T` is a union of components of the `α`/`γ`-subgraph of `s`. -/
def KempeClosed (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α γ : Fin k) (T : Set V) :
    Prop :=
  ∀ i ∈ s, (c i = α ∨ c i = γ) → ((ends i).1 ∈ T ↔ (ends i).2 ∈ T)

theorem KempeClosed.mem_of_incident {s : Finset ι} {c : ι → Fin k} {α γ : Fin k} {T : Set V}
    (hT : KempeClosed ends s c α γ T) {i : ι} (hi : i ∈ s) (hc : c i = α ∨ c i = γ) {x : V}
    (hx : Incident ends i x) : x ∈ T ↔ (ends i).1 ∈ T := by
  rcases hx with rfl | rfl
  · exact Iff.rfl
  · exact (hT i hi hc).symm

theorem kempeSwap_of_not {c : ι → Fin k} {α γ : Fin k} {T : Set V} {i : ι}
    (hc : ¬ (c i = α ∨ c i = γ)) : kempeSwap ends c α γ T i = c i := by
  simp [kempeSwap, hc]

open Classical in
theorem kempeSwap_mem_or {c : ι → Fin k} {α γ : Fin k} {T : Set V} {i : ι}
    (hc : c i = α ∨ c i = γ) :
    kempeSwap ends c α γ T i = (if (ends i).1 ∈ T then Equiv.swap α γ (c i) else c i) := by
  simp [kempeSwap, hc]

theorem swap_mem_or {α γ d : Fin k} (hd : d = α ∨ d = γ) :
    Equiv.swap α γ d = α ∨ Equiv.swap α γ d = γ := by
  rcases hd with rfl | rfl
  · right; exact Equiv.swap_apply_left _ _
  · left; exact Equiv.swap_apply_right _ _

/-- A Kempe change preserves properness. -/
theorem ProperOn.kempeSwap {s : Finset ι} {c : ι → Fin k} (h : ProperOn ends s c) {α γ : Fin k}
    {T : Set V} (hT : KempeClosed ends s c α γ T) :
    ProperOn ends s (kempeSwap ends c α γ T) := by
  intro i hi j hj hij ⟨x, hix, hjx⟩
  have hne := h.ne_of_incident hi hj hij hix hjx
  by_cases hci : c i = α ∨ c i = γ <;> by_cases hcj : c j = α ∨ c j = γ
  · rw [kempeSwap_mem_or hci, kempeSwap_mem_or hcj]
    have ei := hT.mem_of_incident hi hci hix
    have ej := hT.mem_of_incident hj hcj hjx
    by_cases hxT : x ∈ T
    · rw [if_pos (ei.mp hxT), if_pos (ej.mp hxT)]
      exact fun heq => hne ((Equiv.swap α γ).injective heq)
    · rw [if_neg (fun h' => hxT (ei.mpr h')), if_neg (fun h' => hxT (ej.mpr h'))]
      exact hne
  · rw [kempeSwap_of_not hcj, kempeSwap_mem_or hci]
    split_ifs
    · intro heq; exact hcj (heq ▸ swap_mem_or hci)
    · exact hne
  · rw [kempeSwap_of_not hci, kempeSwap_mem_or hcj]
    split_ifs
    · intro heq; exact hci (heq ▸ swap_mem_or hcj)
    · exact hne
  · rw [kempeSwap_of_not hci, kempeSwap_of_not hcj]
    exact hne

/-- Outside `T`, missing colours are unchanged by a Kempe change. -/
theorem Misses.kempeSwap_of_notMem {s : Finset ι} {c : ι → Fin k} {α γ : Fin k} {T : Set V}
    (hT : KempeClosed ends s c α γ T) {x : V} (hx : x ∉ T) {δ : Fin k}
    (h : Misses ends s c x δ) : Misses ends s (kempeSwap ends c α γ T) x δ := by
  intro i hi hix
  by_cases hci : c i = α ∨ c i = γ
  · rw [kempeSwap_mem_or hci, if_neg (fun h' => hx ((hT.mem_of_incident hi hci hix).mpr h'))]
    exact h i hi hix
  · rw [kempeSwap_of_not hci]
    exact h i hi hix

/-- Inside `T`, a Kempe change swaps the missing colours `α` and `γ`. -/
theorem Misses.kempeSwap_of_mem {s : Finset ι} {c : ι → Fin k} {α γ : Fin k} {T : Set V}
    (hT : KempeClosed ends s c α γ T) {x : V} (hx : x ∈ T) {δ : Fin k}
    (h : Misses ends s c x (Equiv.swap α γ δ)) : Misses ends s (kempeSwap ends c α γ T) x δ := by
  intro i hi hix
  by_cases hci : c i = α ∨ c i = γ
  · rw [kempeSwap_mem_or hci, if_pos ((hT.mem_of_incident hi hci hix).mp hx)]
    intro heq
    apply h i hi hix
    rw [← heq, Equiv.swap_apply_self]
  · rw [kempeSwap_of_not hci]
    intro heq
    apply h i hi hix
    rw [heq, Equiv.swap_apply_of_ne_of_ne]
    · intro h'; exact hci (Or.inl (heq.trans h'))
    · intro h'; exact hci (Or.inr (heq.trans h'))

/-- The vertex set of the component of `z` in the Kempe graph is Kempe-closed. -/
theorem kempeClosed_reachable (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {s : Finset ι}
    {c : ι → Fin k} {α γ : Fin k} (z : V) :
    KempeClosed ends s c α γ {x | (kempeGraph ends s c α γ).Reachable z x} := by
  intro i hi hc
  have hadj := kempeGraph_adj_ends hloop hi hc
  exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.reachable.symm⟩

end ShannonColouring

-- Source module ShannonColouring.Shannon
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Shannon's theorem on edge colourings of multigraphs

C. E. Shannon, *A theorem on coloring the lines of a network*, J. Math. Phys. 28 (1949) 148–152:
every loopless multigraph of maximum degree at most `Δ` has a proper edge colouring with
`⌊3Δ/2⌋` colours.

## Proof

Induction on the set of coloured edges. Let `k = ⌊3Δ/2⌋`, so `3Δ ≤ 2k + 1` and `Δ ≤ k`. Let
`e = uv` be a new edge and `c` a proper colouring of the old edges. Write `M(x)` for the set of
colours missing at `x`; then `|M(u)|, |M(v)| ≥ k - Δ + 1` and `|M(x)| ≥ k - Δ` for all `x`.

1. If `M(u) ∩ M(v) ≠ ∅`, colour `e` with a common missing colour.
2. Otherwise pick `β ∈ M(v)`; the `β`-edge `f` at `u` goes to some `w ∉ {u, v}`. If some
   `α ∈ M(u) ∩ M(w)`, recolour `f` with `α` and colour `e` with `β`.
3. Otherwise `M(u)` is disjoint from `M(v)` and from `M(w)`, and
   `|M(u)| + |M(v)| + |M(w)| ≥ 3k - 3Δ + 2 > k`, so there is `γ ∈ M(v) ∩ M(w)`. Pick `α ∈ M(u)`.
   In the `α`/`γ`-subgraph the vertices `u`, `v`, `w` have degree at most one, so they are not all
   in the same component (a component is a path or a cycle). If `u` is not in the component of
   `v`, swap `α`, `γ` there and colour `e` with `α`. Otherwise `w` is not in the component of `v`
   (which contains `u`); swap `α`, `γ` in the component of `w` (this does not touch `u`, `v` or
   the colour `β` of `f`), and then proceed as in step 2.
-/


namespace ShannonColouring

open Classical

variable {V ι : Type*} [DecidableEq V] [Fintype ι]

/-- The number of edges of `s` at `x` is at most the degree of `x`. -/
theorem card_incident_le (ends : ι → V × V) (s : Finset ι) (x : V) :
    (s.filter fun i => Incident ends i x).card ≤ degree ends x := by
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi; simp only [Incident] at hi
  simp [hi.2]

/-- If the edge `e ∉ s` is at `x`, then `s` has fewer edges at `x` than the degree of `x`. -/
theorem card_incident_lt (ends : ι → V × V) {s : Finset ι} {e : ι} (he : e ∉ s) {x : V}
    (hex : Incident ends e x) :
    (s.filter fun i => Incident ends i x).card + 1 ≤ degree ends x := by
  have hsub : insert e (s.filter fun i => Incident ends i x) ⊆
      Finset.univ.filter fun i => (ends i).1 = x ∨ (ends i).2 = x := by
    intro i hi
    rw [Finset.mem_insert] at hi
    rcases hi with rfl | hi
    · simpa [Incident] using hex
    · rw [Finset.mem_filter] at hi; simp only [Incident] at hi
      simp [hi.2]
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (fun h => he (Finset.mem_filter.mp h).1)] at this
  exact this

omit [DecidableEq V] [Fintype ι] in
/-- Counting missing colours: at least `k` minus the number of edges at `x`. -/
theorem card_misses_add {k : ℕ} (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (x : V) :
    k ≤ (Finset.univ.filter (Misses ends s c x)).card +
      (s.filter fun i => Incident ends i x).card := by
  have hsub : (Finset.univ : Finset (Fin k)) ⊆
      Finset.univ.filter (Misses ends s c x) ∪ (s.filter fun i => Incident ends i x).image c := by
    intro δ _
    by_cases hδ : Misses ends s c x δ
    · exact Finset.mem_union_left _ (by simpa using hδ)
    · apply Finset.mem_union_right
      simp only [Misses, not_forall, not_not] at hδ
      obtain ⟨i, hi, hix, rfl⟩ := hδ
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi, hix⟩)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at h1
  refine h1.trans ((Finset.card_union_le _ _).trans ?_)
  convert Nat.add_le_add_left Finset.card_image_le _ using 2

/-- A vertex `x` misses at least `k - Δ` colours. -/
theorem card_misses_ge {k Δ : ℕ} {ends : ι → V × V} (hΔ : ∀ v, degree ends v ≤ Δ)
    (s : Finset ι) (c : ι → Fin k) (x : V) :
    k ≤ (Finset.univ.filter (Misses ends s c x)).card + Δ := by
  have h1 := card_misses_add ends s c x
  have h2 := card_incident_le ends s x
  have h3 := hΔ x
  omega

/-- An end `x` of the new edge `e ∉ s` misses at least `k - Δ + 1` colours. -/
theorem card_misses_ge_of_incident {k Δ : ℕ} {ends : ι → V × V} (hΔ : ∀ v, degree ends v ≤ Δ)
    {s : Finset ι} {e : ι} (he : e ∉ s) (c : ι → Fin k) {x : V} (hex : Incident ends e x) :
    k + 1 ≤ (Finset.univ.filter (Misses ends s c x)).card + Δ := by
  have h1 := card_misses_add ends s c x
  have h2 := card_incident_lt ends he hex
  have h3 := hΔ x
  omega

/-- The induction step of Shannon's theorem: a proper colouring of `s` with `k` colours,
`3Δ ≤ 2k + 1`, can be modified into a proper colouring of `insert e s`. -/
theorem exists_properOn_insert [Fintype V] {k Δ : ℕ} {ends : ι → V × V}
    (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hΔ : ∀ v, degree ends v ≤ Δ) (hk : 3 * Δ ≤ 2 * k + 1)
    {s : Finset ι} {e : ι} (he : e ∉ s) {c : ι → Fin k} (hc : ProperOn ends s c) :
    ∃ c' : ι → Fin k, ProperOn ends (insert e s) c' := by
  set u := (ends e).1 with hu_def
  set v := (ends e).2 with hv_def
  have huv : u ≠ v := hloop e
  have hAu := card_misses_ge_of_incident hΔ he c (x := u) (Or.inl rfl)
  have hAv := card_misses_ge_of_incident hΔ he c (x := v) (Or.inr rfl)
  -- Step 1: a common missing colour.
  by_cases h1 : ∃ δ, Misses ends s c u δ ∧ Misses ends s c v δ
  · obtain ⟨δ, h1u, h1v⟩ := h1
    exact ⟨_, hc.extend he h1u h1v⟩
  push_neg at h1
  -- choose `β ∈ M(v)` and the `β`-edge `f` at `u`
  obtain ⟨β, hβ⟩ : (Finset.univ.filter (Misses ends s c v)).Nonempty := by
    rw [← Finset.card_pos]
    convert (show 0 < _ by omega : 0 < (Finset.univ.filter (Misses ends s c v)).card)
  have hβv : Misses ends s c v β := by simpa using hβ
  have hβu : ¬ Misses ends s c u β := fun h => h1 β h hβv
  simp only [Misses, not_forall, not_not] at hβu
  obtain ⟨f, hf, hfu, hcf⟩ := hβu
  set w := if (ends f).1 = u then (ends f).2 else (ends f).1 with hw_def
  have hfends : ∀ x, Incident ends f x → x = u ∨ x = w := by
    rintro x (rfl | rfl)
    · by_cases h : (ends f).1 = u
      · exact Or.inl h
      · right; simp [w, h]
    · by_cases h : (ends f).1 = u
      · right; simp [w, h]
      · left
        rcases hfu with h' | h'
        · exact absurd h' h
        · exact h'
  have hfw : Incident ends f w := by
    by_cases h : (ends f).1 = u
    · right; simp [w, h]
    · left; simp [w, h]
  have hwu : w ≠ u := by
    intro h
    by_cases h' : (ends f).1 = u
    · exact hloop f (h'.trans (by simpa [w, h'] using h.symm))
    · simp [w, h'] at h
  have hwv : w ≠ v := by
    intro h
    exact hβv f hf (h ▸ hfw) hcf
  -- Step 2: a colour missing at `u` and `w`.
  by_cases h2 : ∃ α, Misses ends s c u α ∧ Misses ends s c w α
  · obtain ⟨α, h2u, h2w⟩ := h2
    refine hc.recolour_extend he hf hfu hcf (α := α) ?_ hβv
    intro x hx
    rcases hfends x hx with rfl | rfl
    · exact h2u
    · exact h2w
  push_neg at h2
  -- Step 3: counting gives `γ ∈ M(v) ∩ M(w)`.
  have hAw := card_misses_ge hΔ s c w
  obtain ⟨γ, hγv, hγw⟩ : ∃ γ, Misses ends s c v γ ∧ Misses ends s c w γ := by
    by_contra h3
    push_neg at h3
    have d1 : Disjoint (Finset.univ.filter (Misses ends s c u))
        (Finset.univ.filter (Misses ends s c v) ∪ Finset.univ.filter (Misses ends s c w)) := by
      rw [Finset.disjoint_union_right]
      constructor
      · rw [Finset.disjoint_filter]; exact fun δ _ h => h1 δ h
      · rw [Finset.disjoint_filter]; exact fun δ _ h => h2 δ h
    have d2 : Disjoint (Finset.univ.filter (Misses ends s c v))
        (Finset.univ.filter (Misses ends s c w)) := by
      rw [Finset.disjoint_filter]; exact fun δ _ h => h3 δ h
    have hcard := Finset.card_le_univ (Finset.univ.filter (Misses ends s c u) ∪
      (Finset.univ.filter (Misses ends s c v) ∪ Finset.univ.filter (Misses ends s c w)))
    rw [Finset.card_union_of_disjoint d1, Finset.card_union_of_disjoint d2,
      Fintype.card_fin] at hcard
    omega
  -- choose `α ∈ M(u)`
  obtain ⟨α, hα⟩ : (Finset.univ.filter (Misses ends s c u)).Nonempty := by
    rw [← Finset.card_pos]
    convert (show 0 < _ by omega : 0 < (Finset.univ.filter (Misses ends s c u)).card)
  have hαu : Misses ends s c u α := by simpa using hα
  -- the Kempe graph of `α`, `γ`
  set H := kempeGraph ends s c α γ with hH
  have hdeg : ∀ x, H.degree x ≤ 2 := fun x =>
    (kempeGraph_degree_le hc x {α, γ} (fun i _ _ hci => by
      rcases hci with h | h <;> simp [h])).trans Finset.card_le_two
  have hdu : H.degree u ≤ 1 := by
    refine (kempeGraph_degree_le hc u {γ} (fun i hi hiu hci => ?_)).trans
      (Finset.card_singleton _).le
    rcases hci with h | h
    · exact absurd h (hαu i hi hiu)
    · simp [h]
  have hdv : H.degree v ≤ 1 := by
    refine (kempeGraph_degree_le hc v {α} (fun i hi hiv hci => ?_)).trans
      (Finset.card_singleton _).le
    rcases hci with h | h
    · simp [h]
    · exact absurd h (hγv i hi hiv)
  have hdw : H.degree w ≤ 1 := by
    refine (kempeGraph_degree_le hc w {α} (fun i hi hiw hci => ?_)).trans
      (Finset.card_singleton _).le
    rcases hci with h | h
    · simp [h]
    · exact absurd h (hγw i hi hiw)
  by_cases hr1 : H.Reachable v u
  · by_cases hr2 : H.Reachable v w
    · exact (not_three_ends_in_component H hdeg huv.symm hwv.symm hwu.symm hr1 hr2 hdv hdu
        hdw).elim
    · -- Kempe change at the component of `w`, then recolour `f`.
      set T : Set V := {x | H.Reachable w x}
      have hT : KempeClosed ends s c α γ T := kempeClosed_reachable hloop w
      have huT : u ∉ T := fun h => hr2 (hr1.trans h.symm)
      have hvT : v ∉ T := fun h => hr2 h.symm
      have hwT : w ∈ T := SimpleGraph.Reachable.refl w
      have hc' := hc.kempeSwap hT
      have hβα : β ≠ α := fun h => hαu f hf hfu (hcf.trans h)
      have hβγ : β ≠ γ := fun h => hγw f hf hfw (hcf.trans h)
      have hcf' : kempeSwap ends c α γ T f = β := by
        rw [kempeSwap_of_not (by rw [hcf]; tauto)]; exact hcf
      refine hc'.recolour_extend he hf hfu hcf' (α := α) ?_ (hβv.kempeSwap_of_notMem hT hvT)
      intro x hx
      rcases hfends x hx with rfl | rfl
      · exact hαu.kempeSwap_of_notMem hT huT
      · exact Misses.kempeSwap_of_mem hT hwT (by rw [Equiv.swap_apply_left]; exact hγw)
  · -- Kempe change at the component of `v`, then colour `e` with `α`.
    set T : Set V := {x | H.Reachable v x}
    have hT : KempeClosed ends s c α γ T := kempeClosed_reachable hloop v
    have hvT : v ∈ T := SimpleGraph.Reachable.refl v
    have hc' := hc.kempeSwap hT
    exact ⟨_, hc'.extend he (hαu.kempeSwap_of_notMem hT hr1)
      (Misses.kempeSwap_of_mem hT hvT (by rw [Equiv.swap_apply_left]; exact hγv))⟩

/-- Every subset of the edges can be properly coloured with `⌊3Δ/2⌋` colours. -/
theorem exists_properOn [Fintype V] {ends : ι → V × V} (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (Δ : ℕ)
    (hΔ : ∀ v, degree ends v ≤ Δ) (s : Finset ι) :
    ∃ c : ι → Fin (3 * Δ / 2), ProperOn ends s c := by
  induction s using Finset.induction_on with
  | empty =>
    by_cases hι : IsEmpty ι
    · exact ⟨isEmptyElim, fun i => isEmptyElim i⟩
    · obtain ⟨i⟩ := not_isEmpty_iff.mp hι
      have h1 := card_incident_lt ends (Finset.notMem_empty i) (x := (ends i).1) (Or.inl rfl)
      have h2 := hΔ (ends i).1
      exact ⟨fun _ => ⟨0, by omega⟩, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert e s he ih =>
    obtain ⟨c, hc⟩ := ih
    exact exists_properOn_insert hloop hΔ (by omega) he hc

/-- **Shannon's theorem** (1949): a loopless multigraph of maximum degree at most `Δ` has a
proper edge colouring with `⌊3Δ/2⌋` colours. -/
theorem shannon {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] (ends : ι → V × V)
    (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (Δ : ℕ) (hΔ : ∀ v, degree ends v ≤ Δ) :
    ∃ c : ι → Fin (3 * Δ / 2), IsProperEdgeColouring ends c := by
  obtain ⟨c, hc⟩ := exists_properOn hloop Δ hΔ Finset.univ
  exact ⟨c, fun i j hij hv => hc i (Finset.mem_univ i) j (Finset.mem_univ j) hij hv⟩

end ShannonColouring

-- Source module GoldbergSeymour.Basic
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Goldberg–Seymour: basic notions and the lower bound

Multigraphs, partial edge colourings, missing colours and Kempe changes are those of Shannon's
entry (`ShannonColouring`, required as a lake dependency): a finite multigraph is an edge family
`ends : ι → V × V`, and a partial colouring is a map `c : ι → Fin k` proper on a finset `s` of
coloured edges (`ProperOn ends s c`).

Here we add

* `edgesIn ends s U`: the edges of `s` with both ends in `U`;
* `DensityLe ends k`: `2 |E(U)| ≤ k (|U| - 1)` for every odd `U` with `|U| ≥ 3`, i.e. `ρ(G) ≤ k`;
* the lower bound: a proper `k`-edge-colouring forces `degree ≤ k` and `DensityLe ends k`
  (each colour class inside an odd set `U` is a matching with at most `(|U| - 1)/2` edges).
-/


namespace GoldbergSeymour

open ShannonColouring Finset

variable {V ι : Type*} [DecidableEq V]

/-- The edges of `s` with both ends in `U`. -/
def edgesIn (ends : ι → V × V) (s : Finset ι) (U : Finset V) : Finset ι :=
  s.filter fun i => (ends i).1 ∈ U ∧ (ends i).2 ∈ U

/-- The density condition `ρ(G) ≤ k`: every odd vertex set `U` with `|U| ≥ 3` spans at most
`k (|U| - 1) / 2` edges. -/
def DensityLe [Fintype ι] (ends : ι → V × V) (k : ℕ) : Prop :=
  ∀ U : Finset V, Odd U.card → 3 ≤ U.card → 2 * (edgesIn ends univ U).card ≤ k * (U.card - 1)

theorem edgesIn_mono (ends : ι → V × V) {s t : Finset ι} (h : s ⊆ t) (U : Finset V) :
    edgesIn ends s U ⊆ edgesIn ends t U :=
  filter_subset_filter _ h

variable {ends : ι → V × V} {k : ℕ}

/-- A set of pairwise non-adjacent loopless edges inside `U` has at most `|U| / 2` elements. -/
theorem two_mul_card_le_of_matching (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (U : Finset V)
    (F : Finset ι) (hF : ∀ i ∈ F, (ends i).1 ∈ U ∧ (ends i).2 ∈ U)
    (hdisj : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ¬ ∃ v, Incident ends i v ∧ Incident ends j v) :
    2 * F.card ≤ U.card := by
  let p : ι → Finset V := fun i => {(ends i).1, (ends i).2}
  have hp : ∀ i, (p i).card = 2 := fun i => card_pair (hloop i)
  have hpd : (F : Set ι).PairwiseDisjoint p := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    apply hdisj i hi j hj hij
    refine ⟨v, ?_, ?_⟩
    · simp only [p, mem_insert, mem_singleton] at hvi
      rcases hvi with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · simp only [p, mem_insert, mem_singleton] at hvj
      rcases hvj with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
  have hsub : F.biUnion p ⊆ U := by
    intro v hv
    rw [mem_biUnion] at hv
    obtain ⟨i, hi, hv⟩ := hv
    simp only [p, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact (hF i hi).1
    · exact (hF i hi).2
  have := card_le_card hsub
  rw [card_biUnion hpd, sum_congr rfl (fun i _ => hp i), sum_const, smul_eq_mul] at this
  omega

/-- In a colouring proper on `s`, every colour class of `s` inside an odd set `U` has at most
`(|U| - 1) / 2` edges. -/
theorem two_mul_card_colourClass_le (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {s : Finset ι}
    {c : ι → Fin k} (hc : ProperOn ends s c) (U : Finset V) (hU : Odd U.card) (β : Fin k) :
    2 * ((edgesIn ends s U).filter fun i => c i = β).card ≤ U.card - 1 := by
  have h := two_mul_card_le_of_matching hloop U ((edgesIn ends s U).filter fun i => c i = β)
    (fun i hi => by
      simp only [edgesIn, mem_filter] at hi
      exact hi.1.2)
    (fun i hi j hj hij hv => by
      simp only [edgesIn, mem_filter] at hi hj
      exact hc i hi.1.1 j hj.1.1 hij hv (hi.2.trans hj.2.symm))
  obtain ⟨m, hm⟩ := hU
  omega

/-- Summing over the colours: a colouring proper on `s` with `k` colours has
`2 |E_s(U)| ≤ k (|U| - 1)` for every odd `U`. -/
theorem two_mul_card_edgesIn_le (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {s : Finset ι}
    {c : ι → Fin k} (hc : ProperOn ends s c) (U : Finset V) (hU : Odd U.card) :
    2 * (edgesIn ends s U).card ≤ k * (U.card - 1) := by
  have hsplit : (edgesIn ends s U).card =
      ∑ β : Fin k, ((edgesIn ends s U).filter fun i => c i = β).card :=
    card_eq_sum_card_fiberwise (fun i _ => mem_univ (c i))
  rw [hsplit, mul_sum]
  calc ∑ β : Fin k, 2 * ((edgesIn ends s U).filter fun i => c i = β).card
      ≤ ∑ _β : Fin k, (U.card - 1) :=
        sum_le_sum fun β _ => two_mul_card_colourClass_le hloop hc U hU β
    _ = k * (U.card - 1) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- The degree is at most the number of colours of a proper colouring. -/
theorem degree_le_of_proper [Fintype ι] {c : ι → Fin k} (hc : IsProperEdgeColouring ends c)
    (v : V) : degree ends v ≤ k := by
  have hinj : Set.InjOn c (univ.filter fun i => (ends i).1 = v ∨ (ends i).2 = v : Finset ι) := by
    intro i hi j hj hij
    by_contra hne
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    exact hc i j hne ⟨v, hi, hj⟩ hij
  unfold degree
  calc _ = ((univ.filter fun i => (ends i).1 = v ∨ (ends i).2 = v).image c).card :=
        (card_image_of_injOn hinj).symm
    _ ≤ (univ : Finset (Fin k)).card := card_le_card (subset_univ _)
    _ = k := by rw [card_univ, Fintype.card_fin]

/-- **The lower bound** `χ'(G) ≥ max(Δ(G), ⌈ρ(G)⌉)`: a proper `k`-edge-colouring of a loopless
multigraph forces `degree v ≤ k` for every `v` and the density condition `ρ(G) ≤ k`. -/
theorem lower_bound [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {c : ι → Fin k}
    (hc : IsProperEdgeColouring ends c) :
    (∀ v, degree ends v ≤ k) ∧ DensityLe ends k := by
  refine ⟨degree_le_of_proper hc, fun U hU _ => ?_⟩
  exact two_mul_card_edgesIn_le hloop (s := univ) (fun i _ j _ => hc i j) U hU

end GoldbergSeymour

-- Source module GoldbergSeymour.Density
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Elementary and strongly closed vertex sets

Let `c` be a colouring proper on the set `s` of coloured edges and `e ∉ s` an uncoloured edge.
A vertex set `X` is

* *elementary* if no colour is missing at two distinct vertices of `X`;
* *closed* if no boundary edge of `X` (exactly one end in `X`) has a colour missing in `X`;
* *strongly closed* if it is closed and every colour appears on at most one boundary edge.

**Density lemma** (Chen–Hao–Yu–Zang, §2; the source of the bound `⌈ρ⌉` in Goldberg–Seymour): if
`X` contains both ends of `e`, some colour is missing at an end of `e`, and `X` is elementary and
strongly closed, then `|X|` is odd and every colour class has exactly `(|X| - 1)/2` edges inside
`X`, so `2 |E(X)| = k (|X| - 1) + 2 > k (|X| - 1)`, contradicting `ρ(G) ≤ k`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V]

/-- Edge `i` has exactly one end in `X`. -/
def IsBoundary (ends : ι → V × V) (X : Finset V) (i : ι) : Prop :=
  ((ends i).1 ∈ X ∧ (ends i).2 ∉ X) ∨ ((ends i).1 ∉ X ∧ (ends i).2 ∈ X)

/-- `X` is elementary: no colour is missing at two distinct vertices of `X`. -/
def Elementary (ends : ι → V × V) (s : Finset ι) {k : ℕ} (c : ι → Fin k) (X : Finset V) :
    Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ β, Misses ends s c x β → ¬ Misses ends s c y β

/-- `X` is closed: no coloured boundary edge of `X` has a colour missing at a vertex of `X`. -/
def Closed (ends : ι → V × V) (s : Finset ι) {k : ℕ} (c : ι → Fin k) (X : Finset V) : Prop :=
  ∀ i ∈ s, IsBoundary ends X i → ∀ x ∈ X, ¬ Misses ends s c x (c i)

/-- `X` is strongly closed: closed, and each colour is on at most one coloured boundary edge. -/
def StronglyClosed (ends : ι → V × V) (s : Finset ι) {k : ℕ} (c : ι → Fin k) (X : Finset V) :
    Prop :=
  Closed ends s c X ∧ ∀ β, (s.filter fun i => IsBoundary ends X i ∧ c i = β).card ≤ 1

variable {ends : ι → V × V} {k : ℕ}

/-- The number of ends of a loopless edge inside `X`. -/
theorem card_ends_in (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (X : Finset V) (i : ι) :
    (X.filter fun x => Incident ends i x).card =
      2 * (if (ends i).1 ∈ X ∧ (ends i).2 ∈ X then 1 else 0) +
        (if IsBoundary ends X i then 1 else 0) := by
  have hX : (X.filter fun x => Incident ends i x) =
      X ∩ {(ends i).1, (ends i).2} := by
    ext x
    rw [mem_filter, mem_inter, mem_insert, mem_singleton]
    unfold Incident
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact ⟨h1, Or.inl h2.symm⟩
      · exact ⟨h1, Or.inr h2.symm⟩
    · rintro ⟨h1, h2 | h2⟩
      · exact ⟨h1, Or.inl h2.symm⟩
      · exact ⟨h1, Or.inr h2.symm⟩
  rw [hX]
  have hne := hloop i
  by_cases h1 : (ends i).1 ∈ X <;> by_cases h2 : (ends i).2 ∈ X
  · have : X ∩ {(ends i).1, (ends i).2} = {(ends i).1, (ends i).2} :=
      inter_eq_right.mpr (insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩)
    rw [this, card_pair hne]
    simp [IsBoundary, h1, h2]
  · have : X ∩ {(ends i).1, (ends i).2} = {(ends i).1} := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · rfl
        · exact absurd hx h2
      · rintro rfl; exact ⟨h1, Or.inl rfl⟩
    rw [this, card_singleton]; simp [IsBoundary, h1, h2]
  · have : X ∩ {(ends i).1, (ends i).2} = {(ends i).2} := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · exact absurd hx h1
        · rfl
      · rintro rfl; exact ⟨h2, Or.inr rfl⟩
    rw [this, card_singleton]; simp [IsBoundary, h1, h2]
  · have : X ∩ {(ends i).1, (ends i).2} = ∅ := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨hx, rfl | rfl⟩
      · exact h1 hx
      · exact h2 hx
    rw [this, card_empty]; simp [IsBoundary, h1, h2]

omit [DecidableEq V] in
/-- At a vertex, a colour is either missing or on exactly one coloured edge. -/
theorem card_colour_at {s : Finset ι} {c : ι → Fin k} (hc : ProperOn ends s c) (x : V)
    (β : Fin k) :
    ((s.filter fun i => c i = β).filter fun i => Incident ends i x).card =
      if Misses ends s c x β then 0 else 1 := by
  split_ifs with hm
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro i hi hix
    rw [mem_filter] at hi
    exact hm i hi.1 hix hi.2
  · simp only [Misses, not_forall, not_not] at hm
    obtain ⟨i, hi, hix, hci⟩ := hm
    rw [card_eq_one]
    refine ⟨i, ?_⟩
    ext j
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨⟨hj, hcj⟩, hjx⟩
      by_contra hji
      exact hc j hj i hi hji ⟨x, hjx, hix⟩ (hcj.trans hci.symm)
    · rintro rfl; exact ⟨⟨hi, hci⟩, hix⟩

/-- **Counting a colour class around `X`**: `|X| = |M_β| + 2 |F_β| + |B_β|`, where `M_β` is the set
of vertices of `X` missing `β`, `F_β` the `β`-edges inside `X` and `B_β` the `β`-edges on the
boundary of `X`. -/
theorem card_eq_colour (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {s : Finset ι} {c : ι → Fin k}
    (hc : ProperOn ends s c) (X : Finset V) (β : Fin k) :
    X.card = (X.filter fun x => Misses ends s c x β).card +
      2 * ((edgesIn ends s X).filter fun i => c i = β).card +
      (s.filter fun i => IsBoundary ends X i ∧ c i = β).card := by
  set S := s.filter fun i => c i = β with hS
  -- double count the incidences between `X` and `S`
  have hdc : ∑ x ∈ X, (S.filter fun i => Incident ends i x).card =
      ∑ i ∈ S, (X.filter fun x => Incident ends i x).card := by
    simp only [card_filter]
    exact sum_comm
  have hleft : ∑ x ∈ X, (S.filter fun i => Incident ends i x).card +
      (X.filter fun x => Misses ends s c x β).card = X.card := by
    rw [sum_congr rfl (fun x _ => card_colour_at hc x β), card_filter, ← sum_add_distrib,
      card_eq_sum_ones]
    exact sum_congr rfl fun x _ => by split_ifs <;> rfl
  have hright : ∑ i ∈ S, (X.filter fun x => Incident ends i x).card =
      2 * ((edgesIn ends s X).filter fun i => c i = β).card +
        (s.filter fun i => IsBoundary ends X i ∧ c i = β).card := by
    have e1 : (S.filter fun i => (ends i).1 ∈ X ∧ (ends i).2 ∈ X) =
        (edgesIn ends s X).filter fun i => c i = β := by
      ext i; simp only [S, edgesIn, mem_filter]; tauto
    have e2 : (S.filter fun i => IsBoundary ends X i) =
        s.filter fun i => IsBoundary ends X i ∧ c i = β := by
      ext i; simp only [S, mem_filter]; tauto
    rw [sum_congr rfl (fun i _ => card_ends_in hloop X i), sum_add_distrib, ← mul_sum,
      ← card_filter, ← card_filter, e1, e2]
  omega

/-- **The density lemma.** If `X` contains both ends of the uncoloured edge `e`, some colour is
missing at an end of `e`, and `X` is elementary and strongly closed, then `|X|` is odd and
`X` spans more than `k (|X| - 1) / 2` edges of `insert e s`. -/
theorem density_of_elementary_stronglyClosed (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {s : Finset ι} {c : ι → Fin k} (hc : ProperOn ends s c) {e : ι} (he : e ∉ s)
    {X : Finset V} (heX : (ends e).1 ∈ X ∧ (ends e).2 ∈ X) {β₀ : Fin k}
    (hβ₀ : Misses ends s c (ends e).1 β₀) (hel : Elementary ends s c X)
    (hsc : StronglyClosed ends s c X) :
    Odd X.card ∧ k * (X.card - 1) < 2 * (edgesIn ends (insert e s) X).card := by
  set u := (ends e).1
  -- the set of vertices missing a colour has at most one element
  have hM1 : ∀ β, (X.filter fun x => Misses ends s c x β).card ≤ 1 := by
    intro β
    rw [card_le_one]
    intro a ha b hb
    rw [mem_filter] at ha hb
    by_contra hab
    exact hel a ha.1 b hb.1 hab β ha.2 hb.2
  -- if a colour is missing in `X`, it is on no boundary edge
  have hB0 : ∀ β, ∀ x ∈ X, Misses ends s c x β →
      (s.filter fun i => IsBoundary ends X i ∧ c i = β).card = 0 := by
    intro β x hx hm
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro i hi ⟨hb, rfl⟩
    exact hsc.1 i hi hb x hx hm
  -- parity of `X`
  have hodd : Odd X.card := by
    have h := card_eq_colour hloop hc X β₀
    have h1 : (X.filter fun x => Misses ends s c x β₀).card = 1 := by
      have := hM1 β₀
      have hpos : 0 < (X.filter fun x => Misses ends s c x β₀).card :=
        card_pos.mpr ⟨u, mem_filter.mpr ⟨heX.1, hβ₀⟩⟩
      omega
    rw [h1, hB0 β₀ u heX.1 hβ₀] at h
    exact ⟨((edgesIn ends s X).filter fun i => c i = β₀).card, by omega⟩
  -- every colour class has exactly `(|X| - 1) / 2` edges inside `X`
  have hcls : ∀ β, 2 * ((edgesIn ends s X).filter fun i => c i = β).card = X.card - 1 := by
    intro β
    have h := card_eq_colour hloop hc X β
    have hm := hM1 β
    have hb := hsc.2 β
    obtain ⟨m, hm'⟩ := hodd
    by_cases hz : (X.filter fun x => Misses ends s c x β).card = 0
    · omega
    · obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
      rw [mem_filter] at hx
      have := hB0 β x hx.1 hx.2
      omega
  have hsum : 2 * (edgesIn ends s X).card = k * (X.card - 1) := by
    have hsplit : (edgesIn ends s X).card =
        ∑ β : Fin k, ((edgesIn ends s X).filter fun i => c i = β).card :=
      card_eq_sum_card_fiberwise (fun i _ => mem_univ (c i))
    rw [hsplit, mul_sum, sum_congr rfl (fun β _ => hcls β), sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hins : edgesIn ends (insert e s) X = insert e (edgesIn ends s X) := by
    ext i
    simp only [edgesIn, mem_filter, mem_insert]
    constructor
    · rintro ⟨rfl | h, h'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h, h'⟩
    · rintro (rfl | ⟨h, h'⟩)
      · exact ⟨Or.inl rfl, heX⟩
      · exact ⟨Or.inr h, h'⟩
  have hnot : e ∉ edgesIn ends s X := fun h => he (mem_filter.mp h).1
  rw [hins, card_insert_of_notMem hnot]
  exact ⟨hodd, by omega⟩

/-- **Corollary.** Under `ρ(G) ≤ k`, no elementary strongly closed set contains both ends of an
uncoloured edge at which a colour is missing. -/
theorem not_elementary_stronglyClosed [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hρ : DensityLe ends k) {s : Finset ι} {c : ι → Fin k} (hc : ProperOn ends s c) {e : ι}
    (he : e ∉ s) {X : Finset V} (heX : (ends e).1 ∈ X ∧ (ends e).2 ∈ X) {β₀ : Fin k}
    (hβ₀ : Misses ends s c (ends e).1 β₀) (hel : Elementary ends s c X)
    (hsc : StronglyClosed ends s c X) : False := by
  obtain ⟨hodd, hlt⟩ := density_of_elementary_stronglyClosed hloop hc he heX hβ₀ hel hsc
  have h2 : 2 ≤ X.card := by
    have : ({(ends e).1, (ends e).2} : Finset V) ⊆ X := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact heX.1
      · exact heX.2
    have := card_le_card this
    rwa [card_pair (hloop e)] at this
  have h3 : 3 ≤ X.card := by
    obtain ⟨m, hm⟩ := hodd
    omega
  have hle := hρ X hodd h3
  have hsub := card_le_card (edgesIn_mono ends (subset_univ (insert e s)) X)
  omega

end GoldbergSeymour
