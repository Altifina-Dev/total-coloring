-- Adapted for Lean 4.34.1 from Juan Pablo Traverso Gianini's Apache-2.0 proofs.
-- See LICENSE. Imports narrowed, modules grouped, exposure markers removed.
-- jtraverso/shannon-edge-colouring d590cfeb50d88710b454905f896aab928fcb5156
-- jtraverso/goldberg-seymour 76b97d2544ab1d30f00833e99270c19f964055df
import GSProof.Part00

-- Source module GoldbergSeymour.KempeExtra
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Kempe chains: exact effect on missing colours

Complements to Shannon's Kempe-change API (`ShannonColouring.kempeSwap`):

* `chain s c α β z`: the vertex set of the component of `z` in the `α`/`β`-subgraph;
* `misses_kempeSwap_iff`: after swapping `α`, `β` on a Kempe-closed set `C`, a vertex `x` misses
  `δ` iff before it missed `δ` (if `x ∉ C`) or `swap α β δ` (if `x ∈ C`);
* `kempeSwap_eq_of_ne`: edges of other colours keep their colour;
* `not_three_missing_in_chain`: a chain contains at most two vertices missing `α` or `β`
  (it is a path or a cycle);
* `misses_update_iff`: recolouring an edge does not change missing colours away from its ends.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} {ends : ι → V × V} {k : ℕ}

/-- The vertex set of the component of `z` in the `α`/`β`-subgraph of `s` under `c`. -/
def chain (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α β : Fin k) (z : V) : Set V :=
  {x | (kempeGraph ends s c α β).Reachable z x}

theorem mem_chain_self (s : Finset ι) (c : ι → Fin k) (α β : Fin k) (z : V) :
    z ∈ chain ends s c α β z :=
  SimpleGraph.Reachable.refl z

theorem chain_closed (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (s : Finset ι) (c : ι → Fin k)
    (α β : Fin k) (z : V) : KempeClosed ends s c α β (chain ends s c α β z) :=
  kempeClosed_reachable hloop z

/-- Edges whose colour is neither `α` nor `β` keep their colour. -/
theorem kempeSwap_eq_of_ne {c : ι → Fin k} {α β : Fin k} {C : Set V} {i : ι} (h1 : c i ≠ α)
    (h2 : c i ≠ β) : kempeSwap ends c α β C i = c i :=
  kempeSwap_of_not (by tauto)

theorem kempeSwap_mem_pair {c : ι → Fin k} {α β : Fin k} {C : Set V} {i : ι} :
    kempeSwap ends c α β C i = c i ∨ kempeSwap ends c α β C i = Equiv.swap α β (c i) := by
  by_cases hc : c i = α ∨ c i = β
  · rw [kempeSwap_mem_or hc]; split_ifs <;> simp
  · exact Or.inl (kempeSwap_of_not hc)

/-- Exact description of missing colours after a Kempe change. -/
theorem misses_kempeSwap_iff {s : Finset ι} {c : ι → Fin k} {α β : Fin k} {C : Set V}
    (hC : KempeClosed ends s c α β C) (x : V) (δ : Fin k) :
    Misses ends s (kempeSwap ends c α β C) x δ ↔
      Misses ends s c x (if x ∈ C then Equiv.swap α β δ else δ) := by
  constructor
  · intro h i hi hix hci
    apply h i hi hix
    by_cases hx : x ∈ C
    · rw [if_pos hx] at hci
      by_cases hc : c i = α ∨ c i = β
      · rw [kempeSwap_mem_or hc, if_pos ((hC.mem_of_incident hi hc hix).mp hx), hci,
          Equiv.swap_apply_self]
      · rw [kempeSwap_of_not hc, hci]
        have hδ : ¬ (δ = α ∨ δ = β) := by
          rintro (rfl | rfl)
          · exact hc (Or.inr (hci.trans (Equiv.swap_apply_left _ _)))
          · exact hc (Or.inl (hci.trans (Equiv.swap_apply_right _ _)))
        push_neg at hδ
        exact Equiv.swap_apply_of_ne_of_ne hδ.1 hδ.2
    · rw [if_neg hx] at hci
      by_cases hc : c i = α ∨ c i = β
      · rw [kempeSwap_mem_or hc, if_neg (fun h' => hx ((hC.mem_of_incident hi hc hix).mpr h')),
          hci]
      · rw [kempeSwap_of_not hc, hci]
  · intro h
    by_cases hx : x ∈ C
    · rw [if_pos hx] at h
      exact Misses.kempeSwap_of_mem hC hx h
    · rw [if_neg hx] at h
      exact Misses.kempeSwap_of_notMem hC hx h

theorem misses_kempeSwap_of_notMem_iff {s : Finset ι} {c : ι → Fin k} {α β : Fin k} {C : Set V}
    (hC : KempeClosed ends s c α β C) {x : V} (hx : x ∉ C) (δ : Fin k) :
    Misses ends s (kempeSwap ends c α β C) x δ ↔ Misses ends s c x δ := by
  rw [misses_kempeSwap_iff hC, if_neg hx]

theorem misses_kempeSwap_of_mem_iff {s : Finset ι} {c : ι → Fin k} {α β : Fin k} {C : Set V}
    (hC : KempeClosed ends s c α β C) {x : V} (hx : x ∈ C) (δ : Fin k) :
    Misses ends s (kempeSwap ends c α β C) x δ ↔ Misses ends s c x (Equiv.swap α β δ) := by
  rw [misses_kempeSwap_iff hC, if_pos hx]

/-- Colours other than `α`, `β` are missing after a Kempe change iff they were before. -/
theorem misses_kempeSwap_of_ne_iff {s : Finset ι} {c : ι → Fin k} {α β : Fin k} {C : Set V}
    (hC : KempeClosed ends s c α β C) (x : V) {δ : Fin k} (h1 : δ ≠ α) (h2 : δ ≠ β) :
    Misses ends s (kempeSwap ends c α β C) x δ ↔ Misses ends s c x δ := by
  rw [misses_kempeSwap_iff hC]
  split_ifs
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rfl

/-- If `x` misses `α`, then the `α`/`β`-graph has degree at most one at `x`. -/
theorem kempeGraph_degree_le_one [Fintype V] {s : Finset ι} {c : ι → Fin k}
    (hc : ProperOn ends s c) {α β : Fin k} {x : V}
    (hx : Misses ends s c x α ∨ Misses ends s c x β) :
    (kempeGraph ends s c α β).degree x ≤ 1 := by
  rcases hx with hx | hx
  · have := kempeGraph_degree_le hc (α := α) (γ := β) x {β} (fun i hi hix hci => by
      rcases hci with h | h
      · exact absurd h (hx i hi hix)
      · exact mem_singleton.mpr h)
    simpa using this
  · have := kempeGraph_degree_le hc (α := α) (γ := β) x {α} (fun i hi hix hci => by
      rcases hci with h | h
      · exact mem_singleton.mpr h
      · exact absurd h (hx i hi hix))
    simpa using this

theorem kempeGraph_degree_le_two [Fintype V] {s : Finset ι} {c : ι → Fin k}
    (hc : ProperOn ends s c) (α β : Fin k) (x : V) :
    (kempeGraph ends s c α β).degree x ≤ 2 := by
  have := kempeGraph_degree_le hc (α := α) (γ := β) x {α, β} (fun i hi hix hci => by
    rcases hci with h | h <;> simp [h])
  exact this.trans card_le_two

/-- A Kempe chain contains at most two vertices at which `α` or `β` is missing. -/
theorem not_three_missing_in_chain [Fintype V] {s : Finset ι} {c : ι → Fin k}
    (hc : ProperOn ends s c) {α β : Fin k} {u v w : V} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (hu : Misses ends s c u α ∨ Misses ends s c u β)
    (hv : Misses ends s c v α ∨ Misses ends s c v β)
    (hw : Misses ends s c w α ∨ Misses ends s c w β) (hvC : v ∈ chain ends s c α β u)
    (hwC : w ∈ chain ends s c α β u) : False :=
  not_three_ends_in_component (kempeGraph ends s c α β) (kempeGraph_degree_le_two hc α β)
    huv huw hvw hvC hwC (kempeGraph_degree_le_one hc hu) (kempeGraph_degree_le_one hc hv)
    (kempeGraph_degree_le_one hc hw)

theorem chain_symm {s : Finset ι} {c : ι → Fin k} {α β : Fin k} {u v : V}
    (h : v ∈ chain ends s c α β u) : u ∈ chain ends s c α β v :=
  SimpleGraph.Reachable.symm h

theorem chain_trans {s : Finset ι} {c : ι → Fin k} {α β : Fin k} {u v w : V}
    (h1 : v ∈ chain ends s c α β u) (h2 : w ∈ chain ends s c α β v) :
    w ∈ chain ends s c α β u :=
  SimpleGraph.Reachable.trans h1 h2

/-- Recolouring an edge `f` does not change missing colours at vertices not incident with `f`. -/
theorem misses_update_iff [DecidableEq ι] {s : Finset ι} {c : ι → Fin k} {f : ι} {δ : Fin k}
    {x : V} (hx : ¬ Incident ends f x) (β : Fin k) :
    Misses ends s (Function.update c f δ) x β ↔ Misses ends s c x β := by
  constructor
  · intro h i hi hix
    have hif : i ≠ f := by rintro rfl; exact hx hix
    have := h i hi hix
    rwa [Function.update_of_ne hif] at this
  · intro h i hi hix
    have hif : i ≠ f := by rintro rfl; exact hx hix
    rw [Function.update_of_ne hif]
    exact h i hi hix

end GoldbergSeymour

-- Source module GoldbergSeymour.TreeDefs
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Tashkinov trees

Fix a finset `s` of coloured edges, a colouring `c` proper on `s`, and an uncoloured edge `e ∉ s`.
A *Tashkinov tree* of length `p ≥ 1` (Tashkinov 2000; Scheide's thesis, Definition 2.18) is a
sequence `(y 0, f 1, y 1, …, f p, y p)` of distinct vertices and edges such that `f 1 = e` joins
`y 0` and `y 1`, and for `2 ≤ j ≤ p` the edge `f j ∈ s` joins `y j` with an earlier `y r` and its
colour is missing at an earlier vertex `y l`. We encode it by functions `y : ℕ → V`, `f : ℕ → ι`
(values beyond `p` are irrelevant). The prefix `T(y r)` is the same data with length `r`.

* `ElemUpTo s c y r`: the vertices `y 0, …, y r` are elementary (no common missing colour);
* `PathFrom y f q p`: for `q < j ≤ p`, `f j` joins `y j` and `y (j - 1)`
  (so `y q, f (q+1), …, y p` is a path); a *Kierstead path* is a Tashkinov tree with `PathFrom 0`;
* `Used c f r δ`: the colour `δ` is used on one of `f 2, …, f r`;
* `NoExt ends s e k`: no proper `k`-colouring of `insert e s` exists (the setting of a minimal
  counterexample).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V]

/-- The edge `i` joins `a` and `b`. -/
def Joins (ends : ι → V × V) (i : ι) (a b : V) : Prop :=
  ((ends i).1 = a ∧ (ends i).2 = b) ∨ ((ends i).1 = b ∧ (ends i).2 = a)

/-- A Tashkinov tree of length `p` with respect to the uncoloured edge `e` and the colouring `c`
of `s`. -/
structure IsTT (ends : ι → V × V) (s : Finset ι) {k : ℕ} (c : ι → Fin k) (e : ι) (y : ℕ → V)
    (f : ℕ → ι) (p : ℕ) : Prop where
  one_le : 1 ≤ p
  inj : ∀ a ≤ p, ∀ b ≤ p, y a = y b → a = b
  first : f 1 = e
  first_joins : Joins ends e (y 0) (y 1)
  mem : ∀ j, 2 ≤ j → j ≤ p → f j ∈ s
  joins : ∀ j, 2 ≤ j → j ≤ p → ∃ r < j, Joins ends (f j) (y j) (y r)
  col : ∀ j, 2 ≤ j → j ≤ p → ∃ l < j, Misses ends s c (y l) (c (f j))

/-- The vertices `y 0, …, y r` are elementary. -/
def ElemUpTo (ends : ι → V × V) (s : Finset ι) {k : ℕ} (c : ι → Fin k) (y : ℕ → V) (r : ℕ) :
    Prop :=
  ∀ a ≤ r, ∀ b ≤ r, a ≠ b → ∀ β, Misses ends s c (y a) β → ¬ Misses ends s c (y b) β

/-- `y q, f (q + 1), y (q + 1), …, f p, y p` is a path. -/
def PathFrom (ends : ι → V × V) (y : ℕ → V) (f : ℕ → ι) (q p : ℕ) : Prop :=
  ∀ j, q < j → j ≤ p → Joins ends (f j) (y j) (y (j - 1))

/-- The colour `δ` is used on one of the coloured edges `f 2, …, f r`. -/
def Used {k : ℕ} (c : ι → Fin k) (f : ℕ → ι) (r : ℕ) (δ : Fin k) : Prop :=
  ∃ h, 2 ≤ h ∧ h ≤ r ∧ c (f h) = δ

/-- No proper `k`-colouring of `insert e s` exists. -/
def NoExt (ends : ι → V × V) (s : Finset ι) (e : ι) (k : ℕ) : Prop :=
  ¬ ∃ c' : ι → Fin k, ProperOn ends (insert e s) c'

variable {ends : ι → V × V} {s : Finset ι} {k : ℕ} {c : ι → Fin k} {e : ι}
  {y : ℕ → V} {f : ℕ → ι} {p : ℕ}

theorem Joins.symm {i : ι} {a b : V} (h : Joins ends i a b) : Joins ends i b a := by
  unfold Joins at *; tauto

theorem Joins.incident_left {i : ι} {a b : V} (h : Joins ends i a b) : Incident ends i a := by
  unfold Joins at h; unfold Incident; rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> tauto

theorem Joins.incident_right {i : ι} {a b : V} (h : Joins ends i a b) : Incident ends i b :=
  h.symm.incident_left

/-- An edge incident with a vertex `x` and joining `a`, `b` has `x ∈ {a, b}`. -/
theorem Joins.eq_or_eq_of_incident {i : ι} {a b x : V} (h : Joins ends i a b)
    (hx : Incident ends i x) : x = a ∨ x = b := by
  unfold Joins at h; unfold Incident at hx
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx with hx | hx <;> subst_vars <;> tauto

theorem IsTT.prefix (hT : IsTT ends s c e y f p) {r : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p) :
    IsTT ends s c e y f r where
  one_le := hr1
  inj a ha b hb hab := hT.inj a (ha.trans hrp) b (hb.trans hrp) hab
  first := hT.first
  first_joins := hT.first_joins
  mem j h2 hj := hT.mem j h2 (hj.trans hrp)
  joins j h2 hj := hT.joins j h2 (hj.trans hrp)
  col j h2 hj := hT.col j h2 (hj.trans hrp)

theorem ElemUpTo.mono {r r' : ℕ} (h : ElemUpTo ends s c y r) (hr : r' ≤ r) :
    ElemUpTo ends s c y r' :=
  fun a ha b hb => h a (ha.trans hr) b (hb.trans hr)

/-- In an elementary prefix, a colour is missing at at most one vertex. -/
theorem ElemUpTo.eq_of_misses {r : ℕ} (h : ElemUpTo ends s c y r) {a b : ℕ} (ha : a ≤ r)
    (hb : b ≤ r) {β : Fin k} (hma : Misses ends s c (y a) β) (hmb : Misses ends s c (y b) β) :
    a = b := by
  by_contra hab
  exact h a ha b hb hab β hma hmb

theorem PathFrom.mono {q q' : ℕ} (h : PathFrom ends y f q p) (hq : q ≤ q') :
    PathFrom ends y f q' p :=
  fun j hj hjp => h j (lt_of_le_of_lt hq hj) hjp

theorem PathFrom.prefix {q r : ℕ} (h : PathFrom ends y f q p) (hr : r ≤ p) :
    PathFrom ends y f q r :=
  fun j hj hjr => h j hj (hjr.trans hr)

/-- Every path from `q ≤ 1` is a path from `0` (the first edge joins `y 0`, `y 1`). -/
theorem PathFrom.zero_of_le_one (hT : IsTT ends s c e y f p) {q : ℕ} (h : PathFrom ends y f q p)
    (hq : q ≤ 1) : PathFrom ends y f 0 p := by
  intro j hj hjp
  by_cases hj1 : j = 1
  · subst hj1; rw [hT.first]; exact hT.first_joins.symm
  · exact h j (by omega) hjp

theorem Used.mono {r r' : ℕ} {δ : Fin k} (h : Used c f r δ) (hr : r ≤ r') : Used c f r' δ := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨h0, h1, h2.trans hr, h3⟩

/-! ### The extension step: a common missing colour at the ends of `e` -/

/-- Under `NoExt`, the ends of `e` have no common missing colour. -/
theorem NoExt.not_common (hno : NoExt ends s e k) (hc : ProperOn ends s c) (he : e ∉ s)
    {δ : Fin k} (h1 : Misses ends s c (ends e).1 δ) (h2 : Misses ends s c (ends e).2 δ) :
    False :=
  hno ⟨_, hc.extend he h1 h2⟩

/-- Under `NoExt`, the first two vertices of a Tashkinov tree are elementary. -/
theorem IsTT.elemUpTo_one (hno : NoExt ends s e k) (hc : ProperOn ends s c) (he : e ∉ s)
    (hT : IsTT ends s c e y f p) : ElemUpTo ends s c y 1 := by
  intro a ha b hb hab β hma hmb
  have key : ∀ {β : Fin k}, Misses ends s c (y 0) β → Misses ends s c (y 1) β → False := by
    intro β h0 h1
    rcases hT.first_joins with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · exact hno.not_common hc he (by rw [e0]; exact h0) (by rw [e1]; exact h1)
    · exact hno.not_common hc he (by rw [e0]; exact h1) (by rw [e1]; exact h0)
  have : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key hma hmb
  · exact key hmb hma

/-! ### Missing colours -/

/-- Every vertex misses some colour when `degree + 1 ≤ k`. -/
theorem exists_misses [Fintype ι] (hdeg : ∀ v, degree ends v + 1 ≤ k) (s : Finset ι)
    (c : ι → Fin k) (x : V) : ∃ β, Misses ends s c x β := by
  have h := card_misses_ge (ends := ends) (Δ := k - 1)
    (fun v => by have := hdeg v; omega) s c x
  have hk : 1 ≤ k := by have := hdeg x; omega
  have hpos : 0 < (univ.filter (Misses ends s c x)).card := by omega
  obtain ⟨β, hβ⟩ := card_pos.mp hpos
  exact ⟨β, (mem_filter.mp hβ).2⟩

end GoldbergSeymour

-- Source module GoldbergSeymour.ChainPath
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Paths along Kempe chains, and grafting them onto Tashkinov trees

* `IsChainPath`: a path `x 0, g 1, x 1, …, g m, x m` of distinct vertices whose edges are edges of
  `s` coloured `α` or `γ`;
* `exists_chainPath`: if `w ∉ S` is joined to `S` by a walk of the `α`/`γ`-subgraph, then some such
  path starts in `S`, ends at `w`, and has all its other vertices outside `S`;
* `IsTT.graft`: if `α` and `γ` are missing at vertices of the prefix `y 0, …, y r` of a Tashkinov
  tree, a chain path from `y i₀` (`i₀ ≤ r`) avoiding the prefix extends the prefix to a Tashkinov
  tree which is a path from index `r + 1` on (from `r` on if `i₀ = r`). This is the step of
  Scheide's Cases 1d and 2c that decreases the path number.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}

/-- A path of `α`/`γ`-coloured edges of `s`. -/
structure IsChainPath (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α γ : Fin k)
    (x : ℕ → V) (g : ℕ → ι) (m : ℕ) : Prop where
  inj : ∀ a ≤ m, ∀ b ≤ m, x a = x b → a = b
  mem : ∀ l, 1 ≤ l → l ≤ m → g l ∈ s
  col : ∀ l, 1 ≤ l → l ≤ m → c (g l) = α ∨ c (g l) = γ
  joins : ∀ l, 1 ≤ l → l ≤ m → Joins ends (g l) (x l) (x (l - 1))

/-- From a walk in the `α`/`γ`-subgraph from `w ∉ S` to `S`, a chain path from `S` to `w` whose
other vertices avoid `S`. -/
theorem exists_chainPath {α γ : Fin k} (S : Set V) {w v : V}
    (W : (kempeGraph ends s c α γ).Walk w v) (hv : v ∈ S) (hw : w ∉ S) :
    ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), 1 ≤ m ∧ IsChainPath ends s c α γ x g m ∧ x 0 ∈ S ∧
      x m = w ∧ ∀ l, 1 ≤ l → l ≤ m → x l ∉ S := by
  induction W with
  | nil => exact absurd hv hw
  | @cons w w' v' h W' ih =>
    obtain ⟨hne, i, hi, hc, hends⟩ := h
    have hJ : Joins ends i w w' := hends
    by_cases hw' : w' ∈ S
    · refine ⟨fun n => if n = 0 then w' else w, fun _ => i, 1, le_rfl, ?_, by simp [hw'],
        by simp, ?_⟩
      · refine ⟨fun a ha b hb hab => ?_, fun _ _ _ => hi, fun _ _ _ => hc, fun l h1 h2 => ?_⟩
        · have ha' : a = 0 ∨ a = 1 := by omega
          have hb' : b = 0 ∨ b = 1 := by omega
          rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp_all
        · have hl : l = 1 := by omega
          subst hl; simpa using hJ
      · intro l h1 h2
        have hl : l = 1 := by omega
        subst hl; simpa using hw
    · obtain ⟨x, g, m, hm1, hP, hx0, hxm, hout⟩ := ih hv hw'
      by_cases hin : ∃ t ≤ m, x t = w
      · obtain ⟨t, ht, hxt⟩ := hin
        have ht1 : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with rfl | h
          · exact absurd (hxt ▸ hx0) hw
          · exact h
        exact ⟨x, g, t, ht1,
          ⟨fun a ha b hb => hP.inj a (ha.trans ht) b (hb.trans ht),
            fun l h1 h2 => hP.mem l h1 (h2.trans ht), fun l h1 h2 => hP.col l h1 (h2.trans ht),
            fun l h1 h2 => hP.joins l h1 (h2.trans ht)⟩,
          hx0, hxt, fun l h1 h2 => hout l h1 (h2.trans ht)⟩
      · push_neg at hin
        refine ⟨fun n => if n ≤ m then x n else w, fun n => if n ≤ m then g n else i, m + 1,
          by omega, ⟨?_, ?_, ?_, ?_⟩, by simpa using hx0, by simp, ?_⟩
        · intro a ha b hb hab
          by_cases ham : a ≤ m <;> by_cases hbm : b ≤ m
          · simp only [ham, hbm, if_true] at hab; exact hP.inj a ham b hbm hab
          · simp only [ham, hbm, if_true, if_false] at hab; exact absurd hab (hin a ham)
          · simp only [ham, hbm, if_true, if_false] at hab; exact absurd hab.symm (hin b hbm)
          · omega
        · intro l h1 h2
          by_cases hlm : l ≤ m
          · simp only [hlm, if_true]; exact hP.mem l h1 hlm
          · simp only [hlm, if_false]; exact hi
        · intro l h1 h2
          by_cases hlm : l ≤ m
          · simp only [hlm, if_true]; exact hP.col l h1 hlm
          · simp only [hlm, if_false]; exact hc
        · intro l h1 h2
          by_cases hlm : l ≤ m
          · have : l - 1 ≤ m := by omega
            simp only [hlm, this, if_true]; exact hP.joins l h1 hlm
          · have hl : l = m + 1 := by omega
            subst hl
            simp only [show ¬ (m + 1 ≤ m) by omega, if_false, Nat.add_sub_cancel, le_refl,
              if_true, hxm]
            exact hJ
        · intro l h1 h2
          by_cases hlm : l ≤ m
          · simp only [hlm, if_true]; exact hout l h1 hlm
          · simp only [hlm, if_false]; exact hw

variable {e : ι} {y : ℕ → V} {f : ℕ → ι} {p : ℕ}

/-- The tree obtained by grafting the chain path `x` onto the prefix `y 0, …, y r`. -/
def graftV (y : ℕ → V) (x : ℕ → V) (r : ℕ) : ℕ → V := fun n => if n ≤ r then y n else x (n - r)

/-- The edges of the grafted tree. -/
def graftE (f : ℕ → ι) (g : ℕ → ι) (r : ℕ) : ℕ → ι := fun n => if n ≤ r then f n else g (n - r)

theorem graftV_of_le {x : ℕ → V} {r n : ℕ} (h : n ≤ r) : graftV y x r n = y n := if_pos h

theorem graftV_of_gt {x : ℕ → V} {r n : ℕ} (h : r < n) : graftV y x r n = x (n - r) :=
  if_neg (by omega)

theorem graftE_of_le {g : ℕ → ι} {r n : ℕ} (h : n ≤ r) : graftE f g r n = f n := if_pos h

theorem graftE_of_gt {g : ℕ → ι} {r n : ℕ} (h : r < n) : graftE f g r n = g (n - r) :=
  if_neg (by omega)

/-- **Grafting a chain path onto a Tashkinov tree.** -/
theorem IsTT.graft (hT : IsTT ends s c e y f p) {r : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p)
    {α γ : Fin k} {a b : ℕ} (ha : a ≤ r) (hb : b ≤ r) (hma : Misses ends s c (y a) α)
    (hmb : Misses ends s c (y b) γ) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α γ x g m) {i₀ : ℕ} (hi₀ : i₀ ≤ r) (hx0 : x 0 = y i₀)
    (hout : ∀ l, 1 ≤ l → l ≤ m → ∀ n ≤ r, x l ≠ y n) :
    IsTT ends s c e (graftV y x r) (graftE f g r) (r + m) ∧
      PathFrom ends (graftV y x r) (graftE f g r) (r + 1) (r + m) ∧
      (i₀ = r → PathFrom ends (graftV y x r) (graftE f g r) r (r + m)) := by
  have hTT : IsTT ends s c e (graftV y x r) (graftE f g r) (r + m) :=
    { one_le := by omega
      inj := by
        intro u hu v hv huv
        by_cases hur : u ≤ r <;> by_cases hvr : v ≤ r
        · rw [graftV_of_le hur, graftV_of_le hvr] at huv
          exact hT.inj u (hur.trans hrp) v (hvr.trans hrp) huv
        · rw [graftV_of_le hur, graftV_of_gt (by omega)] at huv
          exact absurd huv.symm (hout (v - r) (by omega) (by omega) u hur)
        · rw [graftV_of_gt (by omega), graftV_of_le hvr] at huv
          exact absurd huv (hout (u - r) (by omega) (by omega) v hvr)
        · rw [graftV_of_gt (by omega), graftV_of_gt (by omega)] at huv
          have := hP.inj (u - r) (by omega) (v - r) (by omega) huv
          omega
      first := by rw [graftE_of_le hr1]; exact hT.first
      first_joins := by
        rw [graftV_of_le (by omega : 0 ≤ r), graftV_of_le hr1]; exact hT.first_joins
      mem := by
        intro j h2 hj
        by_cases hjr : j ≤ r
        · rw [graftE_of_le hjr]; exact hT.mem j h2 (hjr.trans hrp)
        · rw [graftE_of_gt (by omega)]; exact hP.mem (j - r) (by omega) (by omega)
      joins := by
        intro j h2 hj
        by_cases hjr : j ≤ r
        · obtain ⟨r', hr', hJ⟩ := hT.joins j h2 (hjr.trans hrp)
          refine ⟨r', hr', ?_⟩
          rw [graftE_of_le hjr, graftV_of_le hjr, graftV_of_le (by omega)]; exact hJ
        · have hJ := hP.joins (j - r) (by omega) (by omega)
          rw [graftE_of_gt (by omega), graftV_of_gt (by omega)]
          by_cases hj1 : j = r + 1
          · subst hj1
            refine ⟨i₀, by omega, ?_⟩
            rw [graftV_of_le hi₀, ← hx0]
            simpa using hJ
          · refine ⟨j - 1, by omega, ?_⟩
            rw [graftV_of_gt (by omega), show j - 1 - r = j - r - 1 by omega]
            exact hJ
      col := by
        intro j h2 hj
        by_cases hjr : j ≤ r
        · obtain ⟨l, hl, hm⟩ := hT.col j h2 (hjr.trans hrp)
          refine ⟨l, hl, ?_⟩
          rw [graftE_of_le hjr, graftV_of_le (by omega)]; exact hm
        · rw [graftE_of_gt (by omega)]
          rcases hP.col (j - r) (by omega) (by omega) with h | h
          · exact ⟨a, by omega, by rw [graftV_of_le ha, h]; exact hma⟩
          · exact ⟨b, by omega, by rw [graftV_of_le hb, h]; exact hmb⟩ }
  refine ⟨hTT, ?_, ?_⟩
  · intro j hj hjm
    have hJ := hP.joins (j - r) (by omega) (by omega)
    rw [graftE_of_gt (by omega), graftV_of_gt (by omega), graftV_of_gt (by omega),
      show j - 1 - r = j - r - 1 by omega]
    exact hJ
  · rintro rfl j hj hjm
    by_cases hj1 : j = i₀ + 1
    · subst hj1
      have hJ := hP.joins 1 le_rfl (by omega)
      rw [graftE_of_gt (by omega), graftV_of_gt (by omega), Nat.add_sub_cancel,
        graftV_of_le le_rfl, Nat.add_sub_cancel_left, ← hx0]
      simpa using hJ
    · have hJ := hP.joins (j - i₀) (by omega) (by omega)
      rw [graftE_of_gt (by omega), graftV_of_gt (by omega), graftV_of_gt (by omega),
        show j - 1 - i₀ = j - i₀ - 1 by omega]
      exact hJ

end GoldbergSeymour

-- Source module GoldbergSeymour.TreeKempe
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Tashkinov trees under Kempe changes and recolourings

Transfer lemmas: when does a Tashkinov tree (and elementarity of a prefix) survive a Kempe change
`kempeSwap ends c α β C` on a Kempe-closed set `C`, or the recolouring of one edge.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {y : ℕ → V} {f : ℕ → ι} {p : ℕ}

/-- A vertex misses `α` or `β`. -/
def MissAB (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α β : Fin k) (x : V) : Prop :=
  Misses ends s c x α ∨ Misses ends s c x β

/-- Elementarity survives a Kempe change if all vertices of the prefix missing `α` or `β` lie on
the same side of `C`. -/
theorem ElemUpTo.kempeSwap {α β : Fin k} {C : Set V} (hC : KempeClosed ends s c α β C) {r : ℕ}
    (h : ElemUpTo ends s c y r)
    (hside : ∀ a ≤ r, ∀ b ≤ r, MissAB ends s c α β (y a) → MissAB ends s c α β (y b) →
      (y a ∈ C ↔ y b ∈ C)) :
    ElemUpTo ends s (ShannonColouring.kempeSwap ends c α β C) y r := by
  intro a ha b hb hab δ hma hmb
  rw [misses_kempeSwap_iff hC] at hma hmb
  by_cases hδ : δ = α ∨ δ = β
  · have hsw : Equiv.swap α β δ = α ∨ Equiv.swap α β δ = β := by
      rcases hδ with rfl | rfl
      · right; exact Equiv.swap_apply_left _ _
      · left; exact Equiv.swap_apply_right _ _
    have hA : MissAB ends s c α β (y a) := by
      unfold MissAB
      split_ifs at hma
      · rcases hsw with h' | h' <;> rw [h'] at hma <;> tauto
      · rcases hδ with rfl | rfl <;> tauto
    have hB : MissAB ends s c α β (y b) := by
      unfold MissAB
      split_ifs at hmb
      · rcases hsw with h' | h' <;> rw [h'] at hmb <;> tauto
      · rcases hδ with rfl | rfl <;> tauto
    have hiff := hside a ha b hb hA hB
    by_cases hya : y a ∈ C
    · rw [if_pos hya] at hma; rw [if_pos (hiff.mp hya)] at hmb
      exact h a ha b hb hab _ hma hmb
    · rw [if_neg hya] at hma; rw [if_neg (fun h' => hya (hiff.mpr h'))] at hmb
      exact h a ha b hb hab _ hma hmb
  · push_neg at hδ
    have hs : Equiv.swap α β δ = δ := Equiv.swap_apply_of_ne_of_ne hδ.1 hδ.2
    rw [hs, ite_self] at hma hmb
    exact h a ha b hb hab _ hma hmb

/-- A Tashkinov tree survives a Kempe change if every tree edge coloured `α` or `β` has, after the
change, both `α` and `β` missing at earlier vertices. -/
theorem IsTT.kempeSwap {α β : Fin k} {C : Set V} (hC : KempeClosed ends s c α β C)
    (hT : IsTT ends s c e y f p)
    (hab : ∀ j, 2 ≤ j → j ≤ p → (c (f j) = α ∨ c (f j) = β) →
      (∃ l < j, Misses ends s (ShannonColouring.kempeSwap ends c α β C) (y l) α) ∧
      (∃ l < j, Misses ends s (ShannonColouring.kempeSwap ends c α β C) (y l) β)) :
    IsTT ends s (ShannonColouring.kempeSwap ends c α β C) e y f p where
  one_le := hT.one_le
  inj := hT.inj
  first := hT.first
  first_joins := hT.first_joins
  mem := hT.mem
  joins := hT.joins
  col j h2 hj := by
    by_cases hc : c (f j) = α ∨ c (f j) = β
    · obtain ⟨⟨l1, hl1, h1⟩, ⟨l2, hl2, h2'⟩⟩ := hab j h2 hj hc
      have := swap_mem_or hc
      rw [kempeSwap_mem_or hc]
      split_ifs
      · rcases this with h' | h' <;> rw [h']
        · exact ⟨l1, hl1, h1⟩
        · exact ⟨l2, hl2, h2'⟩
      · rcases hc with h' | h' <;> rw [h']
        · exact ⟨l1, hl1, h1⟩
        · exact ⟨l2, hl2, h2'⟩
    · push_neg at hc
      obtain ⟨l, hl, hm⟩ := hT.col j h2 hj
      refine ⟨l, hl, ?_⟩
      rw [kempeSwap_eq_of_ne hc.1 hc.2, misses_kempeSwap_of_ne_iff hC _ hc.1 hc.2]
      exact hm

/-- A Tashkinov tree in which no edge is coloured `α` or `β` survives any `α`/`β` Kempe change. -/
theorem IsTT.kempeSwap_of_unused {α β : Fin k} {C : Set V} (hC : KempeClosed ends s c α β C)
    (hT : IsTT ends s c e y f p) (hun : ∀ j, 2 ≤ j → j ≤ p → c (f j) ≠ α ∧ c (f j) ≠ β) :
    IsTT ends s (ShannonColouring.kempeSwap ends c α β C) e y f p :=
  hT.kempeSwap hC fun j h2 hj hc => by
    have := hun j h2 hj
    rcases hc with h' | h' <;> tauto

/-- In an elementary prefix up to `r`, an edge `f j` (`2 ≤ j ≤ r + 1`, `j ≤ p`) whose colour is
missing at `y m` with `m ≤ r` satisfies `m < j`. -/
theorem IsTT.lt_of_col_misses (hT : IsTT ends s c e y f p) {r : ℕ} (hel : ElemUpTo ends s c y r)
    {j m : ℕ} (h2 : 2 ≤ j) (hjp : j ≤ p) (hjr : j ≤ r + 1) (hmr : m ≤ r)
    (hm : Misses ends s c (y m) (c (f j))) : m < j := by
  obtain ⟨l, hl, hml⟩ := hT.col j h2 hjp
  have := hel.eq_of_misses (by omega) hmr hml hm
  omega

/-- Recolouring the edge `f p` with a colour missing at both its ends leaves the prefix of length
`p - 1` a Tashkinov tree, when `f p` joins `y p` and `y (p - 1)`. -/
theorem IsTT.prefix_update (hT : IsTT ends s c e y f p) (hp : 2 ≤ p)
    (hj : Joins ends (f p) (y p) (y (p - 1))) (δ : Fin k) :
    IsTT ends s (Function.update c (f p) δ) e y f (p - 1) := by
  have hT' := hT.prefix (r := p - 1) (by omega) (by omega)
  have hnot : ∀ l, l ≤ p - 2 → ¬ Incident ends (f p) (y l) := by
    intro l hl hinc
    rcases hj.eq_or_eq_of_incident hinc with h | h
    · have := hT.inj l (by omega) p le_rfl h; omega
    · have := hT.inj l (by omega) (p - 1) (by omega) h; omega
  have hne : ∀ j, 2 ≤ j → j ≤ p - 1 → f j ≠ f p := by
    intro j h2 hjp heq
    obtain ⟨r, hr, hjr⟩ := hT.joins j h2 (by omega)
    have hinc : Incident ends (f j) (y p) := by rw [heq]; exact hj.incident_left
    rcases hjr.eq_or_eq_of_incident hinc with h | h
    · have := hT.inj p le_rfl j (by omega) h; omega
    · have := hT.inj p le_rfl r (by omega) h; omega
  exact
    { one_le := hT'.one_le
      inj := hT'.inj
      first := hT'.first
      first_joins := hT'.first_joins
      mem := hT'.mem
      joins := hT'.joins
      col := fun j h2 hjp => by
        obtain ⟨l, hl, hm⟩ := hT'.col j h2 hjp
        refine ⟨l, hl, ?_⟩
        rw [Function.update_of_ne (hne j h2 hjp), misses_update_iff (hnot l (by omega))]
        exact hm }

/-- A Tashkinov tree stays one under a new colouring if every tree edge's new colour is missing,
under the new colouring, at an earlier vertex. -/
theorem IsTT.recolour {c' : ι → Fin k} (hT : IsTT ends s c e y f p)
    (hcol : ∀ j, 2 ≤ j → j ≤ p → ∃ l < j, Misses ends s c' (y l) (c' (f j))) :
    IsTT ends s c' e y f p :=
  { hT with col := hcol }

/-- A path from `p` on is no condition. -/
theorem PathFrom.self : PathFrom ends y f p p := fun _ hj hjp => absurd hjp (by omega)

end GoldbergSeymour

-- Source module GoldbergSeymour.ChainSet
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# A maximal chain path is Kempe-closed

If a chain path `x 0, g 1, …, g m, x m` (`m ≥ 1`) of `γ`/`β`-edges has both ends missing `γ` or `β`,
then it is a whole component of the `γ`/`β`-subgraph: every `γ`/`β`-edge at one of its vertices
is one of its edges. Hence its vertex set is Kempe-closed and the colours can be swapped on it
alone (the Kempe change `c / P` of the literature).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}

/-- Three values in a two-element set cannot be pairwise distinct. -/
theorem three_in_two {X : Type*} {γ β a b d : X} (ha : a = γ ∨ a = β) (hb : b = γ ∨ b = β)
    (hd : d = γ ∨ d = β) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) : False := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp_all

/-- The vertex set of a chain path. -/
def pathSet (x : ℕ → V) (m : ℕ) : Set V := {v | ∃ l ≤ m, x l = v}

theorem mem_pathSet {x : ℕ → V} {m : ℕ} {v : V} : v ∈ pathSet x m ↔ ∃ l ≤ m, x l = v :=
  Iff.rfl

/-- Every `γ`/`β`-edge at a vertex of a chain path whose ends miss `γ` or `β` is a path edge. -/
theorem IsChainPath.eq_of_incident (hc : ProperOn ends s c) {γ β : Fin k} {x : ℕ → V}
    {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c γ β x g m) (hm1 : 1 ≤ m)
    (h0 : MissAB ends s c γ β (x 0)) (hm : MissAB ends s c γ β (x m)) {i : ι} (hi : i ∈ s)
    (hcol : c i = γ ∨ c i = β) {l : ℕ} (hl : l ≤ m) (hix : Incident ends i (x l)) :
    (1 ≤ l ∧ i = g l) ∨ (l + 1 ≤ m ∧ i = g (l + 1)) := by
  have hin1 : 1 ≤ l → Incident ends (g l) (x l) := fun h => (hP.joins l h hl).incident_left
  have hin2 : l + 1 ≤ m → Incident ends (g (l + 1)) (x l) := fun h => by
    have := (hP.joins (l + 1) (by omega) h).incident_right
    simpa using this
  have same : ∀ j, j ∈ s → Incident ends j (x l) → c i = c j → i = j := by
    intro j hj hjx hcij
    by_contra hne
    exact hc i hi j hj hne ⟨x l, hix, hjx⟩ hcij
  by_cases hA : 1 ≤ l ∧ c i = c (g l)
  · exact Or.inl ⟨hA.1, same _ (hP.mem l hA.1 hl) (hin1 hA.1) hA.2⟩
  by_cases hB : l + 1 ≤ m ∧ c i = c (g (l + 1))
  · exact Or.inr ⟨hB.1, same _ (hP.mem (l + 1) (by omega) hB.1) (hin2 hB.1) hB.2⟩
  exfalso
  have hnm : ∀ μ, Misses ends s c (x l) μ → c i ≠ μ := fun μ h => h i hi hix
  by_cases hl0 : l = 0
  · subst hl0
    have hg := hP.col 1 le_rfl hm1
    have hgx : Incident ends (g 1) (x 0) := by simpa using hin2 hm1
    have hgm : ∀ μ, Misses ends s c (x 0) μ → c (g 1) ≠ μ := fun μ h =>
      h (g 1) (hP.mem 1 le_rfl hm1) hgx
    have hne : c i ≠ c (g 1) := fun h => hB ⟨hm1, by simpa using h⟩
    rcases h0 with h | h
    · exact three_in_two hcol hg (Or.inl rfl) hne (hnm _ h) (hgm _ h)
    · exact three_in_two hcol hg (Or.inr rfl) hne (hnm _ h) (hgm _ h)
  by_cases hlm : l = m
  · subst hlm
    have hg := hP.col l (by omega) le_rfl
    have hgm : ∀ μ, Misses ends s c (x l) μ → c (g l) ≠ μ := fun μ h =>
      h (g l) (hP.mem l (by omega) le_rfl) (hin1 (by omega))
    have hne : c i ≠ c (g l) := fun h => hA ⟨by omega, h⟩
    rcases hm with h | h
    · exact three_in_two hcol hg (Or.inl rfl) hne (hnm _ h) (hgm _ h)
    · exact three_in_two hcol hg (Or.inr rfl) hne (hnm _ h) (hgm _ h)
  · have h1 := hP.col l (by omega) hl
    have h2 := hP.col (l + 1) (by omega) (by omega)
    have hne12 : c (g l) ≠ c (g (l + 1)) := by
      intro heq
      have hgg : g l ≠ g (l + 1) := by
        intro hgg
        have hJ1 := hP.joins l (by omega) hl
        have hJ2 := hP.joins (l + 1) (by omega) (by omega)
        rw [hgg] at hJ1
        have hinc : Incident ends (g (l + 1)) (x (l - 1)) := hJ1.incident_right
        rcases hJ2.eq_or_eq_of_incident hinc with h | h
        · have := hP.inj (l - 1) (by omega) (l + 1) (by omega) h; omega
        · have := hP.inj (l - 1) (by omega) (l + 1 - 1) (by omega) h; omega
      exact hc _ (hP.mem l (by omega) hl) _ (hP.mem (l + 1) (by omega) (by omega)) hgg
        ⟨x l, hin1 (by omega), hin2 (by omega)⟩ heq
    exact three_in_two hcol h1 h2 (fun h => hA ⟨by omega, h⟩) (fun h => hB ⟨by omega, h⟩) hne12

/-- **A maximal chain path is Kempe-closed.** -/
theorem IsChainPath.kempeClosed (hc : ProperOn ends s c) {γ β : Fin k} {x : ℕ → V}
    {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c γ β x g m) (hm1 : 1 ≤ m)
    (h0 : MissAB ends s c γ β (x 0)) (hm : MissAB ends s c γ β (x m)) :
    KempeClosed ends s c γ β (pathSet x m) := by
  have key : ∀ i ∈ s, (c i = γ ∨ c i = β) → ∀ v, Incident ends i v → v ∈ pathSet x m →
      (ends i).1 ∈ pathSet x m ∧ (ends i).2 ∈ pathSet x m := by
    intro i hi hcol v hv hvP
    obtain ⟨l, hl, rfl⟩ := mem_pathSet.mp hvP
    rcases hP.eq_of_incident hc hm1 h0 hm hi hcol hl hv with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · rcases hP.joins l h1 hl with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨mem_pathSet.mpr ⟨l, hl, e1.symm⟩, mem_pathSet.mpr ⟨l - 1, by omega, e2.symm⟩⟩
      · exact ⟨mem_pathSet.mpr ⟨l - 1, by omega, e1.symm⟩, mem_pathSet.mpr ⟨l, hl, e2.symm⟩⟩
    · rcases hP.joins (l + 1) (by omega) h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨mem_pathSet.mpr ⟨l + 1, h1, e1.symm⟩,
          mem_pathSet.mpr ⟨l + 1 - 1, by omega, e2.symm⟩⟩
      · exact ⟨mem_pathSet.mpr ⟨l + 1 - 1, by omega, e1.symm⟩,
          mem_pathSet.mpr ⟨l + 1, h1, e2.symm⟩⟩
  intro i hi hcol
  constructor
  · intro h1
    exact (key i hi hcol _ (Or.inl rfl) h1).2
  · intro h2
    exact (key i hi hcol _ (Or.inr rfl) h2).1

/-- Along a chain path, membership in a Kempe-closed set is constant. -/
theorem IsChainPath.mem_iff_of_closed {γ β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c γ β x g m) {C : Set V} (hC : KempeClosed ends s c γ β C) :
    ∀ l ≤ m, (x l ∈ C ↔ x 0 ∈ C) := by
  intro l
  induction l with
  | zero => intro _; exact Iff.rfl
  | succ l ih =>
    intro hl
    have hJ := hP.joins (l + 1) (by omega) hl
    have hcl := hC (g (l + 1)) (hP.mem (l + 1) (by omega) hl) (hP.col (l + 1) (by omega) hl)
    rw [Nat.add_sub_cancel] at hJ
    rw [← ih (by omega)]
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [← e1, ← e2]; exact hcl
    · rw [← e1, ← e2]; exact hcl.symm

end GoldbergSeymour

-- Source module GoldbergSeymour.Kierstead
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Kierstead paths are elementary

Kierstead (1984); we follow the proof of Theorem 2.17 in D. Scheide's thesis *Edge colourings of
multigraphs* (TU Ilmenau, 2009). Setting: `k ≥ Δ + 1` (`degree v + 1 ≤ k`), `e ∉ s`, and no proper
`k`-colouring of `insert e s` exists (`NoExt`). Then for every colouring `c` proper on `s`, every
Kierstead path (a Tashkinov tree that is a path, `PathFrom 0`) is elementary.

Proof: induction on the length `p`. If `y 0, …, y (p-1)` are elementary but `y p` shares a colour
`α` with `y i`, `i < p`, take `i` maximal (we induct downwards on `p - 1 - i`).
* `i = p - 1`: recolour `f p` (colour `β`, missing at some `y l`, `l ≤ p - 2`) with `α`; then `β`
  is missing at `y l` and `y (p - 1)`, contradicting the induction hypothesis for length `p - 1`.
* `i < p - 1`: take `β` missing at `y (i+1)` and swap `α`, `β` on the chain `C` of `y (i+1)`.
  If `y i ∈ C`, then `y p ∉ C` (a chain has two ends) and now `α` is missing at `y (i+1)` and `y p`
  (larger `i`). If `y i ∉ C`, then `α` is missing at `y i` and `y (i+1)`, contradicting the
  induction hypothesis for length `i + 1`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}

/-- If the prefix up to `p - 1` is elementary but the prefix up to `p` is not, then `y p` shares a
missing colour with an earlier vertex. -/
theorem exists_common_of_not_elemUpTo {c : ι → Fin k} {y : ℕ → V} {p : ℕ}
    (hel : ElemUpTo ends s c y (p - 1)) (hne : ¬ ElemUpTo ends s c y p) :
    ∃ i < p, ∃ α, Misses ends s c (y i) α ∧ Misses ends s c (y p) α := by
  unfold ElemUpTo at hne
  push_neg at hne
  obtain ⟨a, ha, b, hb, hab, β, hma, hmb⟩ := hne
  by_cases hap : a = p
  · subst hap; exact ⟨b, by omega, β, hmb, hma⟩
  · by_cases hbp : b = p
    · subst hbp; exact ⟨a, by omega, β, hma, hmb⟩
    · exact absurd hmb (hel a (by omega) b (by omega) hab β hma)

/-- The elementarity step for Tashkinov trees of length `p` that are paths from `q` on. -/
def KStmt (ends : ι → V × V) (s : Finset ι) (e : ι) (k : ℕ) (q p : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (y : ℕ → V) (f : ℕ → ι), ProperOn ends s c → IsTT ends s c e y f p →
    PathFrom ends y f q p → ElemUpTo ends s c y (p - 1) → ElemUpTo ends s c y p

variable [Fintype V] [Fintype ι]

/-- The inner induction (on `d = p - 1 - i`) of Kierstead's theorem, for trees that are paths
from `q ≤ i` on (Scheide, proof of Theorem 2.17, and Case 2a of Theorem 2.20). -/
theorem kierstead_step (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) {q p : ℕ} (IH : ∀ p' < p, KStmt ends s e k q p')
    (y : ℕ → V) (f : ℕ → ι) (d : ℕ) :
    ∀ (c : ι → Fin k) (i : ℕ) (α : Fin k), ProperOn ends s c → IsTT ends s c e y f p →
      PathFrom ends y f q p → ElemUpTo ends s c y (p - 1) → q ≤ i → i + 1 + d = p →
      Misses ends s c (y i) α → Misses ends s c (y p) α → False := by
  induction d with
  | zero =>
    intro c i α hc hT hP hel hqi hid hmi hmp
    by_cases hp1 : p = 1
    · subst hp1
      have hi : i = 0 := by omega
      subst hi
      exact hT.elemUpTo_one hno hc he 0 (by omega) 1 le_rfl (by omega) α hmi hmp
    have hp2 : 2 ≤ p := by have := hT.one_le; omega
    have hip : i = p - 1 := by omega
    subst hip
    have hPp : Joins ends (f p) (y p) (y (p - 1)) := hP p (by omega) le_rfl
    have hfp : f p ∈ s := hT.mem p hp2 le_rfl
    obtain ⟨l, hl, hml⟩ := hT.col p hp2 le_rfl
    have hαβ : c (f p) ≠ α := hmp (f p) hfp hPp.incident_left
    have hl' : l ≠ p - 1 := by
      rintro rfl
      exact hml (f p) hfp hPp.incident_right rfl
    have hnot : ∀ a, a ≤ p - 2 → ¬ Incident ends (f p) (y a) := by
      intro a ha hinc
      rcases hPp.eq_or_eq_of_incident hinc with h | h
      · have := hT.inj a (by omega) p le_rfl h; omega
      · have := hT.inj a (by omega) (p - 1) (by omega) h; omega
    let c' := Function.update c (f p) α
    have hc' : ProperOn ends s c' := hc.recolour hfp (fun x hx => by
      rcases hPp.eq_or_eq_of_incident hx with rfl | rfl
      · exact hmp
      · exact hmi)
    have hT' := hT.prefix_update hp2 hPp α
    have hel' : ElemUpTo ends s c' y (p - 1 - 1) := by
      intro a ha b hb hab δ hma hmb
      rw [misses_update_iff (hnot a (by omega))] at hma
      rw [misses_update_iff (hnot b (by omega))] at hmb
      exact hel a (by omega) b (by omega) hab δ hma hmb
    have hE := IH (p - 1) (by omega) c' y f hc' hT' (hP.prefix (by omega)) hel'
    have h1 : Misses ends s c' (y l) (c (f p)) :=
      (misses_update_iff (hnot l (by omega)) _).mpr hml
    have h2 : Misses ends s c' (y (p - 1)) (c (f p)) := by
      intro j hj hjx
      by_cases hjf : j = f p
      · subst hjf
        simp only [c', Function.update_self]
        exact Ne.symm hαβ
      · simp only [c', Function.update_of_ne hjf]
        exact hc.ne_of_incident hj hfp hjf hjx hPp.incident_right
    exact hE l (by omega) (p - 1) le_rfl hl' _ h1 h2
  | succ d IH' =>
    intro c i α hc hT hP hel hqi hid hmi hmp
    obtain ⟨β, hβ⟩ := exists_misses hdeg s c (y (i + 1))
    have hαβ : α ≠ β := by
      rintro rfl
      exact hel i (by omega) (i + 1) (by omega) (by omega) α hmi hβ
    have hcolj : ∀ j, 2 ≤ j → j ≤ p → (c (f j) = α ∨ c (f j) = β) → i + 2 ≤ j := by
      intro j h2 hjp hcj
      obtain ⟨l, hl, hml⟩ := hT.col j h2 hjp
      rcases hcj with h | h
      · rw [h] at hml
        have hli := hel.eq_of_misses (by omega) (by omega) hml hmi
        subst hli
        by_contra hj
        have hj' : j = l + 1 := by omega
        subst hj'
        have hJ := hP (l + 1) (by omega) hjp
        rw [Nat.add_sub_cancel] at hJ
        exact hmi (f (l + 1)) (hT.mem _ h2 hjp) hJ.incident_right h
      · rw [h] at hml
        have := hel.eq_of_misses (by omega) (by omega) hml hβ
        omega
    let C := chain ends s c α β (y (i + 1))
    have hC : KempeClosed ends s c α β C := chain_closed hloop s c α β (y (i + 1))
    have hc1 := hc.kempeSwap hC
    have hβC : y (i + 1) ∈ C := mem_chain_self s c α β (y (i + 1))
    have hc1α : Misses ends s (kempeSwap ends c α β C) (y (i + 1)) α :=
      (misses_kempeSwap_of_mem_iff hC hβC α).mpr (by rw [Equiv.swap_apply_left]; exact hβ)
    have hne : ∀ a b, a ≤ p → b ≤ p → a ≠ b → y a ≠ y b := fun a b ha hb hab h =>
      hab (hT.inj a ha b hb h)
    by_cases hiC : y i ∈ C
    · have hpC : y p ∉ C := fun hpC =>
        not_three_missing_in_chain hc (hne (i + 1) i (by omega) (by omega) (by omega))
          (hne (i + 1) p (by omega) le_rfl (by omega)) (hne i p (by omega) le_rfl (by omega))
          (Or.inr hβ) (Or.inl hmi) (Or.inl hmp) hiC hpC
      have hc1p : Misses ends s (kempeSwap ends c α β C) (y p) α :=
        (misses_kempeSwap_of_notMem_iff hC hpC α).mpr hmp
      have hc1i : Misses ends s (kempeSwap ends c α β C) (y i) β :=
        (misses_kempeSwap_of_mem_iff hC hiC β).mpr (by rw [Equiv.swap_apply_right]; exact hmi)
      have hT1 := hT.kempeSwap hC (fun j h2 hjp hcj => by
        have := hcolj j h2 hjp hcj
        exact ⟨⟨i + 1, by omega, hc1α⟩, ⟨i, by omega, hc1i⟩⟩)
      have hmem : ∀ a ≤ p - 1, MissAB ends s c α β (y a) → y a ∈ C := by
        intro a ha hA
        rcases hA with h | h
        · have := hel.eq_of_misses ha (by omega) h hmi
          subst this; exact hiC
        · have := hel.eq_of_misses ha (by omega) h hβ
          subst this; exact hβC
      have hel1 := hel.kempeSwap hC (fun a ha b hb hA hB =>
        iff_of_true (hmem a ha hA) (hmem b hb hB))
      exact IH' _ (i + 1) α hc1 hT1 hP hel1 (by omega) (by omega) hc1α hc1p
    · have hc1i : Misses ends s (kempeSwap ends c α β C) (y i) α :=
        (misses_kempeSwap_of_notMem_iff hC hiC α).mpr hmi
      have hT1 := (hT.prefix (r := i + 1) (by omega) (by omega)).kempeSwap_of_unused hC
        (fun j h2 hj => by
          constructor
          · intro h; have := hcolj j h2 (by omega) (Or.inl h); omega
          · intro h; have := hcolj j h2 (by omega) (Or.inr h); omega)
      have hside : ∀ a ≤ i, MissAB ends s c α β (y a) → a = i := by
        intro a ha hA
        rcases hA with h | h
        · exact hel.eq_of_misses (by omega) (by omega) h hmi
        · have := hel.eq_of_misses (by omega) (by omega) h hβ
          omega
      have hel1 := (hel.mono (r' := i) (by omega)).kempeSwap hC (fun a ha b hb hA hB => by
        rw [hside a ha hA, hside b hb hB])
      have hE := IH (i + 1) (by omega) _ y f hc1 hT1 (hP.prefix (by omega))
        (by simpa using hel1)
      exact hE i (by omega) (i + 1) le_rfl (by omega) α hc1i hc1α

/-- **Kierstead's theorem**: under `NoExt` and `k ≥ Δ + 1`, every Kierstead path is elementary. -/
theorem kierstead (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) (p : ℕ) : KStmt ends s e k 0 p := by
  induction p using Nat.strong_induction_on with
  | _ p IH =>
    intro c y f hc hT hP hel
    by_contra hne
    obtain ⟨i, hi, α, hmi, hmp⟩ := exists_common_of_not_elemUpTo hel hne
    exact kierstead_step hloop hdeg hno he IH y f (p - 1 - i) c i α hc hT hP hel (Nat.zero_le _)
      (by omega) hmi hmp

end GoldbergSeymour

-- Source module GoldbergSeymour.TreeCount
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Free colours on elementary Tashkinov trees

Scheide's thesis, Lemma 2.19(a): if `y 0, …, y r` are elementary then at least `r + 3` colours
are missing at these vertices (two at each end of the uncoloured edge, one elsewhere, by
`k ≥ Δ + 1`), while the edges `f 2, …, f R` use at most `R - 1` colours. Hence, when
`R + |F| ≤ r + 3`, some colour missing in the prefix is unused on `f 2, …, f R` and avoids `F`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {y : ℕ → V} {f : ℕ → ι} {p : ℕ}

/-- A vertex incident with the uncoloured edge misses at least two colours. -/
theorem two_le_card_misses_of_incident (hdeg : ∀ v, degree ends v + 1 ≤ k) (he : e ∉ s)
    {x : V} (hx : Incident ends e x) : 2 ≤ (univ.filter (Misses ends s c x)).card := by
  have h := card_misses_ge_of_incident (ends := ends) (Δ := k - 1)
    (fun v => by have := hdeg v; omega) he c hx
  have hk : 1 ≤ k := by have := hdeg x; omega
  omega

theorem one_le_card_misses (hdeg : ∀ v, degree ends v + 1 ≤ k) (x : V) :
    1 ≤ (univ.filter (Misses ends s c x)).card := by
  have h := card_misses_ge (ends := ends) (Δ := k - 1)
    (fun v => by have := hdeg v; omega) s c x
  have hk : 1 ≤ k := by have := hdeg x; omega
  omega

/-- A sum of positive terms whose first two terms are at least `2`. -/
theorem sum_ge_aux (f : ℕ → ℕ) (h : ∀ j, 1 ≤ f j) (h0 : 2 ≤ f 0) (h1 : 2 ≤ f 1) :
    ∀ n, n + 4 ≤ ∑ j ∈ range (n + 2), f j
  | 0 => by rw [sum_range_succ, sum_range_succ, sum_range_zero]; omega
  | n + 1 => by
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, sum_range_succ]
    have := sum_ge_aux f h h0 h1 n
    have := h (n + 2)
    omega

/-- At least `r + 3` colours are missing in an elementary prefix `y 0, …, y r` (`r ≥ 1`). -/
theorem card_missing_prefix (hdeg : ∀ v, degree ends v + 1 ≤ k) (he : e ∉ s)
    (hT : IsTT ends s c e y f p) {r : ℕ} (hr1 : 1 ≤ r) (hel : ElemUpTo ends s c y r) :
    r + 3 ≤ (univ.filter fun γ => ∃ j ≤ r, Misses ends s c (y j) γ).card := by
  let M : ℕ → Finset (Fin k) := fun j => univ.filter (Misses ends s c (y j))
  have hdisj : ((range (r + 1)) : Set ℕ).PairwiseDisjoint M := by
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro γ hγa hγb
    simp only [M, mem_filter, mem_univ, true_and] at hγa hγb
    simp only [coe_range, Set.mem_Iio] at ha hb
    exact hel a (by omega) b (by omega) hab γ hγa hγb
  have hsub : (range (r + 1)).biUnion M ⊆
      univ.filter fun γ => ∃ j ≤ r, Misses ends s c (y j) γ := by
    intro γ hγ
    simp only [mem_biUnion, mem_range, M, mem_filter, mem_univ, true_and] at hγ
    obtain ⟨j, hj, hm⟩ := hγ
    exact mem_filter.mpr ⟨mem_univ _, j, by omega, hm⟩
  have hcard := card_le_card hsub
  rw [card_biUnion hdisj] at hcard
  have hinc0 : Incident ends e (y 0) := by
    unfold Incident; rcases hT.first_joins with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hinc1 : Incident ends e (y 1) := by
    unfold Incident; rcases hT.first_joins with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inr h2
    · exact Or.inl h1
  have h0 : 2 ≤ (M 0).card := two_le_card_misses_of_incident hdeg he hinc0
  have h1 : 2 ≤ (M 1).card := two_le_card_misses_of_incident hdeg he hinc1
  have h2 : r + 3 ≤ ∑ j ∈ range (r + 1), (M j).card := by
    have := sum_ge_aux (fun j => (M j).card) (fun j => one_le_card_misses hdeg (y j)) h0 h1
      (r - 1)
    rw [show r - 1 + 2 = r + 1 by omega] at this
    exact le_trans (by omega) this
  omega

/-- **Free colours** (Scheide, Lemma 2.19(a), generalized): if `R + |F| ≤ r + 3`, `1 ≤ r ≤ R ≤ p`
and the prefix up to `r` is elementary, then some colour missing at a vertex `y j`, `j ≤ r`, is not
used on `f 2, …, f R` and not in `F`. -/
theorem exists_free_colour (hdeg : ∀ v, degree ends v + 1 ≤ k) (he : e ∉ s)
    (hT : IsTT ends s c e y f p) {r R : ℕ} (hr1 : 1 ≤ r) (hel : ElemUpTo ends s c y r)
    (F : Finset (Fin k)) (hcount : R + F.card ≤ r + 3) (hR1 : 1 ≤ R) :
    ∃ γ, ∃ j ≤ r, Misses ends s c (y j) γ ∧ ¬ Used c f R γ ∧ γ ∉ F := by
  have hM := card_missing_prefix hdeg he hT hr1 hel
  let U : Finset (Fin k) := (Icc 2 R).image fun h => c (f h)
  have hU : U.card ≤ R - 1 := by
    refine card_image_le.trans ?_
    rw [Nat.card_Icc]; omega
  have hlt : (U ∪ F).card < (univ.filter fun γ => ∃ j ≤ r, Misses ends s c (y j) γ).card := by
    have := card_union_le U F
    omega
  obtain ⟨γ, hγ, hγn⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_filter, mem_univ, true_and] at hγ
  obtain ⟨j, hj, hm⟩ := hγ
  refine ⟨γ, j, hj, hm, ?_, fun h => hγn (mem_union_right _ h)⟩
  rintro ⟨h, h2, hR, hc⟩
  exact hγn (mem_union_left _ (mem_image.mpr ⟨h, mem_Icc.mpr ⟨h2, hR⟩, hc⟩))

end GoldbergSeymour

-- Source module GoldbergSeymour.TashkinovCase2
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Tashkinov's theorem, Case 2 (the last edge continues the path)

We follow the proof of Theorem 2.20 in D. Scheide's thesis. `TQ q p` says that every Tashkinov
tree of length `p` which is a path from index `q` on is elementary. In the induction step for
`q ≥ 3` we assume `TQ q' p'` for all `q' < q` (outer hypothesis `hOut`) and `TQ q p'` for all
`p' < p` (inner hypothesis `hIn`), and treat a tree `y, f` of length `p > q` that is a path from
`q`, elementary up to `p - 1`, with a colour `α` missing at `y i` (`i < p`) and `y p`:

* Case 2a (`q ≤ i`): the Kierstead step `kierstead_step`;
* Case 2b (`i < q`, `α` unused on `f 2, …, f q`): swap `α` and `β ∈ M(y q)` on the chain of `y q`;
* Case 2c (`i ≤ q - 2`): pick a free colour `γ` (missing at `y j`, `j ≤ q - 2`, unused on
  `f 2, …, f q`); either the `α`/`γ`-chain of `y p` avoids `y 0, …, y (q-1)` (swap it and go to
  Case 2b with `γ`) or it yields, by grafting, a non-elementary tree with smaller path number;
* Case 2d (`i = q - 1`): swap `α`, `γ` on the chain of `y (q - 1)` and go to Case 2c, or find a
  non-elementary shorter prefix.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}

/-- Every Tashkinov tree of length `p` that is a path from `q` on is elementary. -/
def TQ (ends : ι → V × V) (s : Finset ι) (e : ι) (k : ℕ) (q p : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (y : ℕ → V) (f : ℕ → ι), ProperOn ends s c → IsTT ends s c e y f p →
    PathFrom ends y f q p → ElemUpTo ends s c y p

variable [Fintype V] [Fintype ι] {q p : ℕ} {y : ℕ → V} {f : ℕ → ι}

/-- **Case 2a**: a common colour at `y i`, `q ≤ i < p`, and `y p`. -/
theorem case2a (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) (hIn : ∀ p' < p, TQ ends s e k q p')
    (hP : PathFrom ends y f q p) {c : ι → Fin k} (hc : ProperOn ends s c)
    (hT : IsTT ends s c e y f p) (hel : ElemUpTo ends s c y (p - 1)) {i : ℕ} {α : Fin k}
    (hqi : q ≤ i) (hip : i < p) (hmi : Misses ends s c (y i) α)
    (hmp : Misses ends s c (y p) α) : False :=
  kierstead_step hloop hdeg hno he (fun p' hp' c y f hc hT hP _ => hIn p' hp' c y f hc hT hP)
    y f (p - 1 - i) c i α hc hT hP hel hqi (by omega) hmi hmp

/-- **Case 2b**: a common colour `α` at `y i`, `i < q`, and `y p`, unused on `f 2, …, f q`. -/
theorem case2b (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) (hIn : ∀ p' < p, TQ ends s e k q p')
    (hP : PathFrom ends y f q p) (hqp : q < p) {c : ι → Fin k} (hc : ProperOn ends s c)
    (hT : IsTT ends s c e y f p) (hel : ElemUpTo ends s c y (p - 1)) {i : ℕ} {α : Fin k}
    (hiq : i < q) (hmi : Misses ends s c (y i) α) (hmp : Misses ends s c (y p) α)
    (hun : ¬ Used c f q α) : False := by
  obtain ⟨β, hβ⟩ := exists_misses hdeg s c (y q)
  have hunβ : ¬ Used c f q β := by
    rintro ⟨h, h2, hh, hcol⟩
    have := hT.lt_of_col_misses hel h2 (by omega) (by omega) (by omega : q ≤ p - 1)
      (by rw [hcol]; exact hβ)
    omega
  have hne : ∀ a b, a ≤ p → b ≤ p → a ≠ b → y a ≠ y b := fun a b ha hb hab h =>
    hab (hT.inj a ha b hb h)
  let C := chain ends s c α β (y q)
  have hC : KempeClosed ends s c α β C := chain_closed hloop s c α β (y q)
  have hc1 := hc.kempeSwap hC
  have hqC : y q ∈ C := mem_chain_self s c α β (y q)
  have hc1q : Misses ends s (kempeSwap ends c α β C) (y q) α :=
    (misses_kempeSwap_of_mem_iff hC hqC α).mpr (by rw [Equiv.swap_apply_left]; exact hβ)
  by_cases hiC : y i ∈ C
  · have hpC : y p ∉ C := fun hpC =>
      not_three_missing_in_chain hc (hne q i (by omega) (by omega) (by omega))
        (hne q p (by omega) le_rfl (by omega)) (hne i p (by omega) le_rfl (by omega))
        (Or.inr hβ) (Or.inl hmi) (Or.inl hmp) hiC hpC
    have hc1i : Misses ends s (kempeSwap ends c α β C) (y i) β :=
      (misses_kempeSwap_of_mem_iff hC hiC β).mpr (by rw [Equiv.swap_apply_right]; exact hmi)
    have hc1p : Misses ends s (kempeSwap ends c α β C) (y p) α :=
      (misses_kempeSwap_of_notMem_iff hC hpC α).mpr hmp
    have hT1 := hT.kempeSwap hC (fun j h2 hjp hcj => by
      have hqj : q < j := by
        by_contra hjq
        rcases hcj with h | h
        · exact hun ⟨j, h2, by omega, h⟩
        · exact hunβ ⟨j, h2, by omega, h⟩
      exact ⟨⟨q, hqj, hc1q⟩, ⟨i, by omega, hc1i⟩⟩)
    have hmem : ∀ a ≤ p - 1, MissAB ends s c α β (y a) → y a ∈ C := by
      intro a ha hA
      rcases hA with h | h
      · have := hel.eq_of_misses ha (by omega) h hmi
        subst this; exact hiC
      · have := hel.eq_of_misses ha (by omega) h hβ
        subst this; exact hqC
    have hel1 := hel.kempeSwap hC (fun a ha b hb hA hB =>
      iff_of_true (hmem a ha hA) (hmem b hb hB))
    exact case2a hloop hdeg hno he hIn hP hc1 hT1 hel1 le_rfl hqp hc1q hc1p
  · have hc1i : Misses ends s (kempeSwap ends c α β C) (y i) α :=
      (misses_kempeSwap_of_notMem_iff hC hiC α).mpr hmi
    have hT1 := (hT.prefix (r := q) (by omega) (by omega)).kempeSwap_of_unused hC
      (fun j h2 hj => ⟨fun h => hun ⟨j, h2, hj, h⟩, fun h => hunβ ⟨j, h2, hj, h⟩⟩)
    have hE := hIn q hqp _ y f hc1 hT1 PathFrom.self
    exact hE i (by omega) q le_rfl (by omega) α hc1i hc1q

/-- **Case 2c**: a common colour `α` at `y i`, `i ≤ q - 2`, and `y p`. -/
theorem case2c (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) (hOut : ∀ q' < q, ∀ p', TQ ends s e k q' p')
    (hIn : ∀ p' < p, TQ ends s e k q p') (hP : PathFrom ends y f q p) (hq3 : 3 ≤ q)
    (hqp : q < p) {c : ι → Fin k} (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p)
    (hel : ElemUpTo ends s c y (p - 1)) {i : ℕ} {α : Fin k} (hiq : i ≤ q - 2)
    (hmi : Misses ends s c (y i) α) (hmp : Misses ends s c (y p) α) : False := by
  by_cases hun : Used c f q α
  swap
  · exact case2b hloop hdeg hno he hIn hP hqp hc hT hel (by omega) hmi hmp hun
  obtain ⟨γ, j, hj, hmj, hγun, hγα⟩ := exists_free_colour hdeg he hT (r := q - 2) (R := q)
    (by omega) (hel.mono (by omega)) {α} (by rw [card_singleton]; omega) (by omega)
  rw [mem_singleton] at hγα
  by_cases hγp : Misses ends s c (y p) γ
  · exact case2b hloop hdeg hno he hIn hP hqp hc hT hel (by omega) hmj hγp hγun
  let C := chain ends s c α γ (y p)
  have hC : KempeClosed ends s c α γ C := chain_closed hloop s c α γ (y p)
  have hpC : y p ∈ C := mem_chain_self s c α γ (y p)
  by_cases hint : ∃ n ≤ q - 1, y n ∈ C
  · obtain ⟨n, hn, hnC⟩ := hint
    obtain ⟨W⟩ := hnC
    obtain ⟨x, g, m, hm1, hCP, hx0, hxm, hout⟩ :=
      exists_chainPath {v | ∃ n ≤ q - 1, y n = v} W ⟨n, hn, rfl⟩ (by
        rintro ⟨n', hn', h⟩
        have := hT.inj n' (by omega) p le_rfl h
        omega)
    obtain ⟨i₀, hi₀, hx0'⟩ := hx0
    have hmp' : Misses ends s c (x m) α := by rw [hxm]; exact hmp
    by_cases hi₀r : i₀ ≤ q - 2
    · obtain ⟨hTT, hPF, -⟩ := hT.graft (r := q - 2) (by omega) (by omega) hiq hj hmi hmj hCP
        hi₀r hx0'.symm (fun l h1 h2 n hn h => hout l h1 h2 ⟨n, by omega, h.symm⟩)
      have hE := hOut (q - 1) (by omega) (q - 2 + m) c _ _ hc hTT
        (by rw [show q - 1 = q - 2 + 1 by omega]; exact hPF)
      exact hE i (by omega) (q - 2 + m) le_rfl (by omega) α
        (by rw [graftV_of_le hiq]; exact hmi)
        (by rw [graftV_of_gt (by omega), Nat.add_sub_cancel_left]; exact hmp')
    · have hi₀' : i₀ = q - 1 := by omega
      obtain ⟨hTT, -, hPF⟩ := hT.graft (r := q - 1) (by omega) (by omega)
        (show i ≤ q - 1 by omega) (show j ≤ q - 1 by omega) hmi hmj hCP (le_of_eq hi₀')
        hx0'.symm (fun l h1 h2 n hn h => hout l h1 h2 ⟨n, hn, h.symm⟩)
      have hE := hOut (q - 1) (by omega) (q - 1 + m) c _ _ hc hTT (hPF hi₀')
      exact hE i (by omega) (q - 1 + m) le_rfl (by omega) α
        (by rw [graftV_of_le (by omega)]; exact hmi)
        (by rw [graftV_of_gt (by omega), Nat.add_sub_cancel_left]; exact hmp')
  · push_neg at hint
    have hc1 := hc.kempeSwap hC
    have hfix : ∀ h, 2 ≤ h → h ≤ q → kempeSwap ends c α γ C (f h) = c (f h) := by
      intro h h2 hh
      by_cases hcol : c (f h) = α ∨ c (f h) = γ
      · obtain ⟨r, hr, hJ⟩ := hT.joins h h2 (by omega)
        rw [kempeSwap_mem_or hcol, if_neg]
        intro h1C
        exact hint r (by omega)
          ((hC.mem_of_incident (hT.mem h h2 (by omega)) hcol hJ.incident_right).mpr h1C)
      · exact kempeSwap_of_not hcol
    have hT1 := hT.recolour (c' := kempeSwap ends c α γ C) (fun h h2 hh => by
      by_cases hhq : h ≤ q
      · obtain ⟨l, hl, hm⟩ := hT.col h h2 hh
        refine ⟨l, hl, ?_⟩
        rw [hfix h h2 hhq, misses_kempeSwap_of_notMem_iff hC (hint l (by omega))]
        exact hm
      · by_cases hcol : c (f h) = α ∨ c (f h) = γ
        · have h' : kempeSwap ends c α γ C (f h) = α ∨ kempeSwap ends c α γ C (f h) = γ := by
            rcases kempeSwap_mem_pair (ends := ends) (c := c) (α := α) (β := γ) (C := C)
              (i := f h) with h' | h' <;> rw [h']
            · exact hcol
            · exact swap_mem_or hcol
          rcases h' with h' | h' <;> rw [h']
          · exact ⟨i, by omega, (misses_kempeSwap_of_notMem_iff hC (hint i (by omega)) α).mpr hmi⟩
          · exact ⟨j, by omega, (misses_kempeSwap_of_notMem_iff hC (hint j (by omega)) γ).mpr hmj⟩
        · push_neg at hcol
          obtain ⟨l, hl, hm⟩ := hT.col h h2 hh
          refine ⟨l, hl, ?_⟩
          rw [kempeSwap_eq_of_ne hcol.1 hcol.2, misses_kempeSwap_of_ne_iff hC _ hcol.1 hcol.2]
          exact hm)
    have hnot : ∀ a ≤ p - 1, MissAB ends s c α γ (y a) → y a ∉ C := by
      intro a ha hA
      rcases hA with h | h
      · have := hel.eq_of_misses ha (by omega) h hmi
        subst this; exact hint a (by omega)
      · have := hel.eq_of_misses ha (by omega) h hmj
        subst this; exact hint a (by omega)
    have hel1 := hel.kempeSwap hC (fun a ha b hb hA hB =>
      iff_of_false (hnot a ha hA) (hnot b hb hB))
    have hγp1 : Misses ends s (kempeSwap ends c α γ C) (y p) γ :=
      (misses_kempeSwap_of_mem_iff hC hpC γ).mpr (by rw [Equiv.swap_apply_right]; exact hmp)
    have hγj1 : Misses ends s (kempeSwap ends c α γ C) (y j) γ :=
      (misses_kempeSwap_of_notMem_iff hC (hint j (by omega)) γ).mpr hmj
    have hγun1 : ¬ Used (kempeSwap ends c α γ C) f q γ := by
      rintro ⟨h, h2, hh, hcol⟩
      exact hγun ⟨h, h2, hh, by rw [← hfix h h2 hh]; exact hcol⟩
    exact case2b hloop hdeg hno he hIn hP hqp hc1 hT1 hel1 (by omega) hγj1 hγp1 hγun1

/-- **Case 2d**: a common colour `α` at `y (q - 1)` and `y p`. -/
theorem case2d (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) (hOut : ∀ q' < q, ∀ p', TQ ends s e k q' p')
    (hIn : ∀ p' < p, TQ ends s e k q p') (hP : PathFrom ends y f q p) (hq3 : 3 ≤ q)
    (hqp : q < p) {c : ι → Fin k} (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p)
    (hel : ElemUpTo ends s c y (p - 1)) {α : Fin k} (hm1 : Misses ends s c (y (q - 1)) α)
    (hmp : Misses ends s c (y p) α) : False := by
  obtain ⟨γ, j, hj, hmj, hγun, -⟩ := exists_free_colour hdeg he hT (r := q - 2) (R := q)
    (by omega) (hel.mono (by omega)) ∅ (by rw [card_empty]; omega) (by omega)
  have hne : ∀ a b, a ≤ p → b ≤ p → a ≠ b → y a ≠ y b := fun a b ha hb hab h =>
    hab (hT.inj a ha b hb h)
  have hαidx : ∀ h, 2 ≤ h → h ≤ p → c (f h) = α → q ≤ h := by
    intro h h2 hh hcol
    have := hT.lt_of_col_misses hel h2 hh (by omega) (by omega : q - 1 ≤ p - 1)
      (by rw [hcol]; exact hm1)
    omega
  let C := chain ends s c α γ (y (q - 1))
  have hC : KempeClosed ends s c α γ C := chain_closed hloop s c α γ (y (q - 1))
  have hc1 := hc.kempeSwap hC
  have h1C : y (q - 1) ∈ C := mem_chain_self s c α γ (y (q - 1))
  by_cases hjC : y j ∈ C
  · have hpC : y p ∉ C := fun hpC =>
      not_three_missing_in_chain hc (hne (q - 1) j (by omega) (by omega) (by omega))
        (hne (q - 1) p (by omega) le_rfl (by omega)) (hne j p (by omega) le_rfl (by omega))
        (Or.inl hm1) (Or.inr hmj) (Or.inl hmp) hjC hpC
    have hc1j : Misses ends s (kempeSwap ends c α γ C) (y j) α :=
      (misses_kempeSwap_of_mem_iff hC hjC α).mpr (by rw [Equiv.swap_apply_left]; exact hmj)
    have hc1q : Misses ends s (kempeSwap ends c α γ C) (y (q - 1)) γ :=
      (misses_kempeSwap_of_mem_iff hC h1C γ).mpr (by rw [Equiv.swap_apply_right]; exact hm1)
    have hc1p : Misses ends s (kempeSwap ends c α γ C) (y p) α :=
      (misses_kempeSwap_of_notMem_iff hC hpC α).mpr hmp
    have hT1 := hT.kempeSwap hC (fun h h2 hh hcol => by
      have hqh : q ≤ h := by
        rcases hcol with hcol | hcol
        · exact hαidx h h2 hh hcol
        · by_contra hlt; exact hγun ⟨h, h2, by omega, hcol⟩
      exact ⟨⟨j, by omega, hc1j⟩, ⟨q - 1, by omega, hc1q⟩⟩)
    have hmem : ∀ a ≤ p - 1, MissAB ends s c α γ (y a) → y a ∈ C := by
      intro a ha hA
      rcases hA with h | h
      · have := hel.eq_of_misses ha (by omega) h hm1
        subst this; exact h1C
      · have := hel.eq_of_misses ha (by omega) h hmj
        subst this; exact hjC
    have hel1 := hel.kempeSwap hC (fun a ha b hb hA hB =>
      iff_of_true (hmem a ha hA) (hmem b hb hB))
    exact case2c hloop hdeg hno he hOut hIn hP hq3 hqp hc1 hT1 hel1 hj hc1j hc1p
  · have hc1j : Misses ends s (kempeSwap ends c α γ C) (y j) γ :=
      (misses_kempeSwap_of_notMem_iff hC hjC γ).mpr hmj
    have hc1q : Misses ends s (kempeSwap ends c α γ C) (y (q - 1)) γ :=
      (misses_kempeSwap_of_mem_iff hC h1C γ).mpr (by rw [Equiv.swap_apply_right]; exact hm1)
    have hT1 := (hT.prefix (r := q - 1) (by omega) (by omega)).kempeSwap_of_unused hC
      (fun h h2 hh => ⟨fun hcol => by have := hαidx h h2 (by omega) hcol; omega,
        fun hcol => hγun ⟨h, h2, by omega, hcol⟩⟩)
    have hE := hIn (q - 1) (by omega) _ y f hc1 hT1 (hP.prefix (by omega))
    exact hE j (by omega) (q - 1) le_rfl (by omega) γ hc1j hc1q

/-- **Case 2** of Tashkinov's theorem: `q < p`. -/
theorem case2 (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) (hOut : ∀ q' < q, ∀ p', TQ ends s e k q' p')
    (hIn : ∀ p' < p, TQ ends s e k q p') (hP : PathFrom ends y f q p) (hq3 : 3 ≤ q)
    (hqp : q < p) {c : ι → Fin k} (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p)
    (hel : ElemUpTo ends s c y (p - 1)) {i : ℕ} {α : Fin k} (hip : i < p)
    (hmi : Misses ends s c (y i) α) (hmp : Misses ends s c (y p) α) : False := by
  by_cases hqi : q ≤ i
  · exact case2a hloop hdeg hno he hIn hP hc hT hel hqi hip hmi hmp
  by_cases hiq : i ≤ q - 2
  · exact case2c hloop hdeg hno he hOut hIn hP hq3 hqp hc hT hel hiq hmi hmp
  have : i = q - 1 := by omega
  subst this
  exact case2d hloop hdeg hno he hOut hIn hP hq3 hqp hc hT hel hmi hmp

end GoldbergSeymour

-- Source module GoldbergSeymour.TashkinovCase1
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Tashkinov's theorem, Case 1 (the last edge leaves the path)

Scheide's thesis, proof of Theorem 2.20, Case 1 (`p = q`): the last edge `f p` joins `y p` to
some `y h` with `h ≤ p - 2`. Write `β = c (f p)`. With the outer hypothesis `hOut` (every Tashkinov
tree that is a path from some `q' < p` on is elementary):

* Case 1a (`β` not missing at `y (p - 1)`, common colour at `y i`, `i ≤ p - 2`): delete `y (p-1)`;
* Case 1b (`β` not missing at `y (p - 1)`, common colour at `y (p - 1)`);
* Case 1c (`β` missing at `y (p - 1)`, common colour `α` at `y i`, `i ≤ p - 2`, `α` unused);
* Case 1d (`β` missing at `y (p - 1)`, common colour at `y i`, `i ≤ p - 2`);
* Case 1e (`β` missing at `y (p - 1)`, common colour at `y (p - 1)`).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}
  [Fintype V] [Fintype ι] {p h : ℕ} {y : ℕ → V} {f : ℕ → ι}

/-- **Case 1a.** -/
theorem case1a (hOut : ∀ q' < p, ∀ p', TQ ends s e k q' p') (hp3 : 3 ≤ p) {c : ι → Fin k}
    (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p) (hel : ElemUpTo ends s c y (p - 1))
    (hJp : Joins ends (f p) (y p) (y h)) (hh : h ≤ p - 2)
    (hβ : ¬ Misses ends s c (y (p - 1)) (c (f p))) {i : ℕ} {α : Fin k} (hi : i ≤ p - 2)
    (hmi : Misses ends s c (y i) α) (hmp : Misses ends s c (y p) α) : False := by
  obtain ⟨l, hl, hml⟩ := hT.col p (by omega) le_rfl
  have hl' : l ≤ p - 2 := by
    by_contra hlt
    have : l = p - 1 := by omega
    subst this; exact hβ hml
  let x : ℕ → V := fun n => if n = 0 then y h else y p
  have hCP : IsChainPath ends s c (c (f p)) (c (f p)) x (fun _ => f p) 1 :=
    { inj := by
        intro a ha b hb hab
        have ha' : a = 0 ∨ a = 1 := by omega
        have hb' : b = 0 ∨ b = 1 := by omega
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · rfl
        · have := hT.inj h (by omega) p le_rfl hab; omega
        · have := hT.inj p le_rfl h (by omega) hab; omega
        · rfl
      mem := fun _ _ _ => hT.mem p (by omega) le_rfl
      col := fun _ _ _ => Or.inl rfl
      joins := by
        intro l h1 h2
        have : l = 1 := by omega
        subst this; simpa [x] using hJp }
  obtain ⟨hTT, hPF, -⟩ := hT.graft (r := p - 2) (by omega) (by omega) hl' hl' hml hml hCP hh
    (by simp [x]) (by
      intro l h1 h2 n hn hxn
      have : l = 1 := by omega
      subst this
      have := hT.inj p le_rfl n (by omega) (by simpa [x] using hxn)
      omega)
  have hE := hOut (p - 1) (by omega) (p - 2 + 1) c _ _ hc hTT
    (by rw [show p - 1 = p - 2 + 1 by omega]; exact hPF)
  exact hE i (by omega) (p - 2 + 1) le_rfl (by omega) α (by rw [graftV_of_le hi]; exact hmi)
    (by rw [graftV_of_gt (by omega), Nat.add_sub_cancel_left]; simpa [x] using hmp)

/-- **Case 1b.** -/
theorem case1b (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (he : e ∉ s) (hOut : ∀ q' < p, ∀ p', TQ ends s e k q' p') (hp3 : 3 ≤ p) {c : ι → Fin k}
    (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p) (hel : ElemUpTo ends s c y (p - 1))
    (hJp : Joins ends (f p) (y p) (y h)) (hh : h ≤ p - 2)
    (hβ : ¬ Misses ends s c (y (p - 1)) (c (f p))) {α : Fin k}
    (hm1 : Misses ends s c (y (p - 1)) α) (hmp : Misses ends s c (y p) α) : False := by
  obtain ⟨γ, j, hj, hmj, hγun, -⟩ := exists_free_colour hdeg he hT (r := p - 2) (R := p)
    (by omega) (hel.mono (by omega)) ∅ (by rw [card_empty]; omega) (by omega)
  have hne : ∀ a b, a ≤ p → b ≤ p → a ≠ b → y a ≠ y b := fun a b ha hb hab h' =>
    hab (hT.inj a ha b hb h')
  have hfα : c (f p) ≠ α := hmp (f p) (hT.mem p (by omega) le_rfl) hJp.incident_left
  have hfγ : c (f p) ≠ γ := fun h' => hγun ⟨p, by omega, le_rfl, h'⟩
  have hnoα : ∀ j', 2 ≤ j' → j' ≤ p → c (f j') ≠ α := by
    intro j' h2 hj' hcol
    have := hT.lt_of_col_misses hel h2 hj' (by omega) le_rfl (by rw [hcol]; exact hm1)
    have hj'p : j' = p := by omega
    subst hj'p; exact hfα hcol
  have hun : ∀ j', 2 ≤ j' → j' ≤ p → c (f j') ≠ α ∧ c (f j') ≠ γ := fun j' h2 hj' =>
    ⟨hnoα j' h2 hj', fun h' => hγun ⟨j', h2, hj', h'⟩⟩
  let C := chain ends s c α γ (y (p - 1))
  have hC : KempeClosed ends s c α γ C := chain_closed hloop s c α γ (y (p - 1))
  have hc1 := hc.kempeSwap hC
  have h1C : y (p - 1) ∈ C := mem_chain_self s c α γ (y (p - 1))
  by_cases hjC : y j ∈ C
  · have hpC : y p ∉ C := fun hpC =>
      not_three_missing_in_chain hc (hne (p - 1) j (by omega) (by omega) (by omega))
        (hne (p - 1) p (by omega) le_rfl (by omega)) (hne j p (by omega) le_rfl (by omega))
        (Or.inl hm1) (Or.inr hmj) (Or.inl hmp) hjC hpC
    have hT1 := hT.kempeSwap_of_unused hC hun
    have hmem : ∀ a ≤ p - 1, MissAB ends s c α γ (y a) → y a ∈ C := by
      intro a ha hA
      rcases hA with h' | h'
      · have := hel.eq_of_misses ha (by omega) h' hm1
        subst this; exact h1C
      · have := hel.eq_of_misses ha (by omega) h' hmj
        subst this; exact hjC
    have hel1 := hel.kempeSwap hC (fun a ha b hb hA hB =>
      iff_of_true (hmem a ha hA) (hmem b hb hB))
    have hc1j : Misses ends s (kempeSwap ends c α γ C) (y j) α :=
      (misses_kempeSwap_of_mem_iff hC hjC α).mpr (by rw [Equiv.swap_apply_left]; exact hmj)
    have hc1p : Misses ends s (kempeSwap ends c α γ C) (y p) α :=
      (misses_kempeSwap_of_notMem_iff hC hpC α).mpr hmp
    have hβ1 : ¬ Misses ends s (kempeSwap ends c α γ C) (y (p - 1))
        (kempeSwap ends c α γ C (f p)) := by
      rw [kempeSwap_eq_of_ne hfα hfγ, misses_kempeSwap_of_ne_iff hC _ hfα hfγ]; exact hβ
    exact case1a hOut hp3 hc1 hT1 hel1 hJp hh hβ1 hj hc1j hc1p
  · have hT1 := (hT.prefix (r := p - 1) (by omega) (by omega)).kempeSwap_of_unused hC
      (fun j' h2 hj' => hun j' h2 (by omega))
    have hE := hOut (p - 1) (by omega) (p - 1) _ y f hc1 hT1 PathFrom.self
    exact hE j (by omega) (p - 1) le_rfl (by omega) γ
      ((misses_kempeSwap_of_notMem_iff hC hjC γ).mpr hmj)
      ((misses_kempeSwap_of_mem_iff hC h1C γ).mpr (by rw [Equiv.swap_apply_right]; exact hm1))

/-- **Cases 1a/1b**: `β = c (f p)` is not missing at `y (p - 1)`. -/
theorem case1ab (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (he : e ∉ s) (hOut : ∀ q' < p, ∀ p', TQ ends s e k q' p') (hp3 : 3 ≤ p) {c : ι → Fin k}
    (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p) (hel : ElemUpTo ends s c y (p - 1))
    (hJp : Joins ends (f p) (y p) (y h)) (hh : h ≤ p - 2)
    (hβ : ¬ Misses ends s c (y (p - 1)) (c (f p))) {i : ℕ} {α : Fin k} (hip : i < p)
    (hmi : Misses ends s c (y i) α) (hmp : Misses ends s c (y p) α) : False := by
  by_cases hi : i ≤ p - 2
  · exact case1a hOut hp3 hc hT hel hJp hh hβ hi hmi hmp
  · have : i = p - 1 := by omega
    subst this
    exact case1b hloop hdeg he hOut hp3 hc hT hel hJp hh hβ hmi hmp

/-- **Case 1c.** -/
theorem case1c (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (he : e ∉ s) (hOut : ∀ q' < p, ∀ p', TQ ends s e k q' p') (hp3 : 3 ≤ p) {c : ι → Fin k}
    (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p) (hel : ElemUpTo ends s c y (p - 1))
    (hJp : Joins ends (f p) (y p) (y h)) (hh : h ≤ p - 2)
    (hβ : Misses ends s c (y (p - 1)) (c (f p))) {i : ℕ} {α : Fin k} (hi : i ≤ p - 2)
    (hmi : Misses ends s c (y i) α) (hmp : Misses ends s c (y p) α) (hun : ¬ Used c f p α) :
    False := by
  have hfp : f p ∈ s := hT.mem p (by omega) le_rfl
  have hfα : c (f p) ≠ α := hmp (f p) hfp hJp.incident_left
  have hne : ∀ a b, a ≤ p → b ≤ p → a ≠ b → y a ≠ y b := fun a b ha hb hab h' =>
    hab (hT.inj a ha b hb h')
  have hβidx : ∀ j', 2 ≤ j' → j' ≤ p → c (f j') = c (f p) → p ≤ j' := by
    intro j' h2 hj' hcol
    have := hT.lt_of_col_misses hel h2 hj' (by omega) le_rfl (by rw [hcol]; exact hβ)
    omega
  let C := chain ends s c α (c (f p)) (y (p - 1))
  have hC : KempeClosed ends s c α (c (f p)) C := chain_closed hloop s c α _ (y (p - 1))
  have hc1 := hc.kempeSwap hC
  have h1C : y (p - 1) ∈ C := mem_chain_self s c α _ (y (p - 1))
  have hc1q : Misses ends s (kempeSwap ends c α (c (f p)) C) (y (p - 1)) α :=
    (misses_kempeSwap_of_mem_iff hC h1C α).mpr (by rw [Equiv.swap_apply_left]; exact hβ)
  by_cases hiC : y i ∈ C
  · have hpC : y p ∉ C := fun hpC =>
      not_three_missing_in_chain hc (hne (p - 1) i (by omega) (by omega) (by omega))
        (hne (p - 1) p (by omega) le_rfl (by omega)) (hne i p (by omega) le_rfl (by omega))
        (Or.inr hβ) (Or.inl hmi) (Or.inl hmp) hiC hpC
    have hc1i : Misses ends s (kempeSwap ends c α (c (f p)) C) (y i) (c (f p)) :=
      (misses_kempeSwap_of_mem_iff hC hiC _).mpr (by rw [Equiv.swap_apply_right]; exact hmi)
    have hc1p : Misses ends s (kempeSwap ends c α (c (f p)) C) (y p) α :=
      (misses_kempeSwap_of_notMem_iff hC hpC α).mpr hmp
    have hT1 := hT.kempeSwap hC (fun j' h2 hj' hcol => by
      have hpj : p ≤ j' := by
        rcases hcol with hcol | hcol
        · exact absurd ⟨j', h2, hj', hcol⟩ hun
        · exact hβidx j' h2 hj' hcol
      exact ⟨⟨p - 1, by omega, hc1q⟩, ⟨i, by omega, hc1i⟩⟩)
    have hmem : ∀ a ≤ p - 1, MissAB ends s c α (c (f p)) (y a) → y a ∈ C := by
      intro a ha hA
      rcases hA with h' | h'
      · have := hel.eq_of_misses ha (by omega) h' hmi
        subst this; exact hiC
      · have := hel.eq_of_misses ha (by omega) h' hβ
        subst this; exact h1C
    have hel1 := hel.kempeSwap hC (fun a ha b hb hA hB =>
      iff_of_true (hmem a ha hA) (hmem b hb hB))
    have hfix : kempeSwap ends c α (c (f p)) C (f p) = c (f p) := by
      have hcol : c (f p) = α ∨ c (f p) = c (f p) := Or.inr rfl
      rw [kempeSwap_mem_or hcol, if_neg]
      intro h1
      exact hpC ((hC.mem_of_incident hfp hcol hJp.incident_left).mpr h1)
    have hβ1 : ¬ Misses ends s (kempeSwap ends c α (c (f p)) C) (y (p - 1))
        (kempeSwap ends c α (c (f p)) C (f p)) := by
      rw [hfix, misses_kempeSwap_of_mem_iff hC h1C, Equiv.swap_apply_right]
      intro h'
      have := hel.eq_of_misses (by omega) (by omega) h' hmi
      omega
    exact case1ab hloop hdeg he hOut hp3 hc1 hT1 hel1 hJp hh hβ1 (by omega) hc1q hc1p
  · have hT1 := (hT.prefix (r := p - 1) (by omega) (by omega)).kempeSwap_of_unused hC
      (fun j' h2 hj' => ⟨fun h' => hun ⟨j', h2, by omega, h'⟩,
        fun h' => by have := hβidx j' h2 (by omega) h'; omega⟩)
    have hE := hOut (p - 1) (by omega) (p - 1) _ y f hc1 hT1 PathFrom.self
    exact hE i (by omega) (p - 1) le_rfl (by omega) α
      ((misses_kempeSwap_of_notMem_iff hC hiC α).mpr hmi) hc1q

/-- **Case 1d.** -/
theorem case1d (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (he : e ∉ s) (hOut : ∀ q' < p, ∀ p', TQ ends s e k q' p') (hp3 : 3 ≤ p) {c : ι → Fin k}
    (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p) (hel : ElemUpTo ends s c y (p - 1))
    (hJp : Joins ends (f p) (y p) (y h)) (hh : h ≤ p - 2)
    (hβ : Misses ends s c (y (p - 1)) (c (f p))) {i : ℕ} {α : Fin k} (hi : i ≤ p - 2)
    (hmi : Misses ends s c (y i) α) (hmp : Misses ends s c (y p) α) : False := by
  by_cases hun : Used c f p α
  swap
  · exact case1c hloop hdeg he hOut hp3 hc hT hel hJp hh hβ hi hmi hmp hun
  obtain ⟨γ, j, hj, hmj, hγun, hγα⟩ := exists_free_colour hdeg he hT (r := p - 2) (R := p)
    (by omega) (hel.mono (by omega)) {α} (by rw [card_singleton]; omega) (by omega)
  rw [mem_singleton] at hγα
  by_cases hγp : Misses ends s c (y p) γ
  · exact case1c hloop hdeg he hOut hp3 hc hT hel hJp hh hβ hj hmj hγp hγun
  let C := chain ends s c α γ (y p)
  have hC : KempeClosed ends s c α γ C := chain_closed hloop s c α γ (y p)
  have hpC : y p ∈ C := mem_chain_self s c α γ (y p)
  by_cases hint : ∃ n ≤ p - 1, y n ∈ C
  · obtain ⟨n, hn, hnC⟩ := hint
    obtain ⟨W⟩ := hnC
    obtain ⟨x, g, m, hm1, hCP, hx0, hxm, hout⟩ :=
      exists_chainPath {v | ∃ n ≤ p - 1, y n = v} W ⟨n, hn, rfl⟩ (by
        rintro ⟨n', hn', h'⟩
        have := hT.inj n' (by omega) p le_rfl h'
        omega)
    obtain ⟨i₀, hi₀, hx0'⟩ := hx0
    have hmp' : Misses ends s c (x m) α := by rw [hxm]; exact hmp
    by_cases hi₀r : i₀ ≤ p - 2
    · obtain ⟨hTT, hPF, -⟩ := hT.graft (r := p - 2) (by omega) (by omega) hi hj hmi hmj hCP
        hi₀r hx0'.symm (fun l h1 h2 n hn h' => hout l h1 h2 ⟨n, by omega, h'.symm⟩)
      have hE := hOut (p - 1) (by omega) (p - 2 + m) c _ _ hc hTT
        (by rw [show p - 1 = p - 2 + 1 by omega]; exact hPF)
      exact hE i (by omega) (p - 2 + m) le_rfl (by omega) α
        (by rw [graftV_of_le hi]; exact hmi)
        (by rw [graftV_of_gt (by omega), Nat.add_sub_cancel_left]; exact hmp')
    · have hi₀' : i₀ = p - 1 := by omega
      obtain ⟨hTT, -, hPF⟩ := hT.graft (r := p - 1) (by omega) (by omega)
        (show i ≤ p - 1 by omega) (show j ≤ p - 1 by omega) hmi hmj hCP (le_of_eq hi₀')
        hx0'.symm (fun l h1 h2 n hn h' => hout l h1 h2 ⟨n, hn, h'.symm⟩)
      have hE := hOut (p - 1) (by omega) (p - 1 + m) c _ _ hc hTT (hPF hi₀')
      exact hE i (by omega) (p - 1 + m) le_rfl (by omega) α
        (by rw [graftV_of_le (by omega)]; exact hmi)
        (by rw [graftV_of_gt (by omega), Nat.add_sub_cancel_left]; exact hmp')
  · push_neg at hint
    have hc1 := hc.kempeSwap hC
    have hfix : ∀ h', 2 ≤ h' → h' ≤ p → kempeSwap ends c α γ C (f h') = c (f h') := by
      intro h' h2 hh'
      by_cases hcol : c (f h') = α ∨ c (f h') = γ
      · obtain ⟨r, hr, hJ⟩ := hT.joins h' h2 hh'
        rw [kempeSwap_mem_or hcol, if_neg]
        intro h1C
        exact hint r (by omega)
          ((hC.mem_of_incident (hT.mem h' h2 hh') hcol hJ.incident_right).mpr h1C)
      · exact kempeSwap_of_not hcol
    have hT1 := hT.recolour (c' := kempeSwap ends c α γ C) (fun h' h2 hh' => by
      obtain ⟨l, hl, hm⟩ := hT.col h' h2 hh'
      refine ⟨l, hl, ?_⟩
      rw [hfix h' h2 hh', misses_kempeSwap_of_notMem_iff hC (hint l (by omega))]
      exact hm)
    have hel1 := hel.kempeSwap hC (fun a ha b hb _ _ =>
      iff_of_false (hint a ha) (hint b hb))
    have hγp1 : Misses ends s (kempeSwap ends c α γ C) (y p) γ :=
      (misses_kempeSwap_of_mem_iff hC hpC γ).mpr (by rw [Equiv.swap_apply_right]; exact hmp)
    have hγj1 : Misses ends s (kempeSwap ends c α γ C) (y j) γ :=
      (misses_kempeSwap_of_notMem_iff hC (hint j (by omega)) γ).mpr hmj
    have hγun1 : ¬ Used (kempeSwap ends c α γ C) f p γ := by
      rintro ⟨h', h2, hh', hcol⟩
      exact hγun ⟨h', h2, hh', by rw [← hfix h' h2 hh']; exact hcol⟩
    have hβ1 : Misses ends s (kempeSwap ends c α γ C) (y (p - 1))
        (kempeSwap ends c α γ C (f p)) := by
      rw [hfix p (by omega) le_rfl, misses_kempeSwap_of_notMem_iff hC (hint (p - 1) le_rfl)]
      exact hβ
    exact case1c hloop hdeg he hOut hp3 hc1 hT1 hel1 hJp hh hβ1 hj hγj1 hγp1 hγun1

/-- **Case 1e.** -/
theorem case1e (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (he : e ∉ s) (hOut : ∀ q' < p, ∀ p', TQ ends s e k q' p') (hp3 : 3 ≤ p) {c : ι → Fin k}
    (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p) (hel : ElemUpTo ends s c y (p - 1))
    (hJp : Joins ends (f p) (y p) (y h)) (hh : h ≤ p - 2)
    (hβ : Misses ends s c (y (p - 1)) (c (f p))) {α : Fin k}
    (hm1 : Misses ends s c (y (p - 1)) α) (hmp : Misses ends s c (y p) α) : False := by
  obtain ⟨γ, j, hj, hmj, hγun, -⟩ := exists_free_colour hdeg he hT (r := p - 2) (R := p)
    (by omega) (hel.mono (by omega)) ∅ (by rw [card_empty]; omega) (by omega)
  have hne : ∀ a b, a ≤ p → b ≤ p → a ≠ b → y a ≠ y b := fun a b ha hb hab h' =>
    hab (hT.inj a ha b hb h')
  have hfα : c (f p) ≠ α := hmp (f p) (hT.mem p (by omega) le_rfl) hJp.incident_left
  have hfγ : c (f p) ≠ γ := fun h' => hγun ⟨p, by omega, le_rfl, h'⟩
  have hun : ∀ j', 2 ≤ j' → j' ≤ p → c (f j') ≠ α ∧ c (f j') ≠ γ := by
    intro j' h2 hj'
    refine ⟨fun hcol => ?_, fun h' => hγun ⟨j', h2, hj', h'⟩⟩
    have := hT.lt_of_col_misses hel h2 hj' (by omega) le_rfl (by rw [hcol]; exact hm1)
    have hj'p : j' = p := by omega
    subst hj'p; exact hfα hcol
  let C := chain ends s c α γ (y (p - 1))
  have hC : KempeClosed ends s c α γ C := chain_closed hloop s c α γ (y (p - 1))
  have hc1 := hc.kempeSwap hC
  have h1C : y (p - 1) ∈ C := mem_chain_self s c α γ (y (p - 1))
  by_cases hjC : y j ∈ C
  · have hpC : y p ∉ C := fun hpC =>
      not_three_missing_in_chain hc (hne (p - 1) j (by omega) (by omega) (by omega))
        (hne (p - 1) p (by omega) le_rfl (by omega)) (hne j p (by omega) le_rfl (by omega))
        (Or.inl hm1) (Or.inr hmj) (Or.inl hmp) hjC hpC
    have hT1 := hT.kempeSwap_of_unused hC hun
    have hmem : ∀ a ≤ p - 1, MissAB ends s c α γ (y a) → y a ∈ C := by
      intro a ha hA
      rcases hA with h' | h'
      · have := hel.eq_of_misses ha (by omega) h' hm1
        subst this; exact h1C
      · have := hel.eq_of_misses ha (by omega) h' hmj
        subst this; exact hjC
    have hel1 := hel.kempeSwap hC (fun a ha b hb hA hB =>
      iff_of_true (hmem a ha hA) (hmem b hb hB))
    have hc1j : Misses ends s (kempeSwap ends c α γ C) (y j) α :=
      (misses_kempeSwap_of_mem_iff hC hjC α).mpr (by rw [Equiv.swap_apply_left]; exact hmj)
    have hc1p : Misses ends s (kempeSwap ends c α γ C) (y p) α :=
      (misses_kempeSwap_of_notMem_iff hC hpC α).mpr hmp
    have hβ1 : Misses ends s (kempeSwap ends c α γ C) (y (p - 1))
        (kempeSwap ends c α γ C (f p)) := by
      rw [kempeSwap_eq_of_ne hfα hfγ, misses_kempeSwap_of_ne_iff hC _ hfα hfγ]; exact hβ
    exact case1d hloop hdeg he hOut hp3 hc1 hT1 hel1 hJp hh hβ1 hj hc1j hc1p
  · have hT1 := (hT.prefix (r := p - 1) (by omega) (by omega)).kempeSwap_of_unused hC
      (fun j' h2 hj' => hun j' h2 (by omega))
    have hE := hOut (p - 1) (by omega) (p - 1) _ y f hc1 hT1 PathFrom.self
    exact hE j (by omega) (p - 1) le_rfl (by omega) γ
      ((misses_kempeSwap_of_notMem_iff hC hjC γ).mpr hmj)
      ((misses_kempeSwap_of_mem_iff hC h1C γ).mpr (by rw [Equiv.swap_apply_right]; exact hm1))

/-- **Case 1** of Tashkinov's theorem: the last edge `f p` joins `y p` to `y h`, `h ≤ p - 2`. -/
theorem case1 (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (he : e ∉ s) (hOut : ∀ q' < p, ∀ p', TQ ends s e k q' p') (hp3 : 3 ≤ p) {c : ι → Fin k}
    (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p) (hel : ElemUpTo ends s c y (p - 1))
    (hJp : Joins ends (f p) (y p) (y h)) (hh : h ≤ p - 2) {i : ℕ} {α : Fin k} (hip : i < p)
    (hmi : Misses ends s c (y i) α) (hmp : Misses ends s c (y p) α) : False := by
  by_cases hβ : Misses ends s c (y (p - 1)) (c (f p))
  · by_cases hi : i ≤ p - 2
    · exact case1d hloop hdeg he hOut hp3 hc hT hel hJp hh hβ hi hmi hmp
    · have : i = p - 1 := by omega
      subst this
      exact case1e hloop hdeg he hOut hp3 hc hT hel hJp hh hβ hmi hmp
  · exact case1ab hloop hdeg he hOut hp3 hc hT hel hJp hh hβ hip hmi hmp

end GoldbergSeymour

-- Source module GoldbergSeymour.Tashkinov
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Tashkinov's theorem

**Theorem** (Tashkinov 2000). Let `k ≥ Δ + 1`, let `e ∉ s` be such that no proper `k`-colouring
of `insert e s` exists, and let `c` be a colouring proper on `s`. Then the vertex set of every
Tashkinov tree with respect to `e` and `c` is elementary.

Proof (Scheide's thesis, Theorem 2.20): induction on a bound `q` for the path number. For `q ≤ 2`
the tree is a Kierstead path (after exchanging `y 0` and `y 1` if `f 2` is incident with `y 0`);
for `q ≥ 3` an inner induction on the length `p` with Cases 1 (`p = q`) and 2 (`p > q`).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}

/-- Exchanging the indices `0` and `1`. -/
def sw01 (n : ℕ) : ℕ := if n = 0 then 1 else if n = 1 then 0 else n

theorem sw01_sw01 (n : ℕ) : sw01 (sw01 n) = n := by
  rcases n with _ | _ | n <;> simp [sw01]

theorem sw01_le {n p : ℕ} (hp : 1 ≤ p) : sw01 n ≤ p ↔ n ≤ p := by
  rcases n with _ | _ | n <;> simp [sw01] <;> omega

theorem sw01_lt {n j : ℕ} (hj : 2 ≤ j) : sw01 n < j ↔ n < j := by
  rcases n with _ | _ | n <;> simp [sw01] <;> omega

theorem sw01_of_two_le {n : ℕ} (hn : 2 ≤ n) : sw01 n = n := by
  rcases n with _ | _ | n
  · omega
  · omega
  · simp [sw01]

/-- The tree with `y 0` and `y 1` exchanged is again a Tashkinov tree. -/
theorem IsTT.swap01 {c : ι → Fin k} {y : ℕ → V} {f : ℕ → ι} {p : ℕ}
    (hT : IsTT ends s c e y f p) : IsTT ends s c e (y ∘ sw01) f p where
  one_le := hT.one_le
  inj a ha b hb hab := by
    have := hT.inj (sw01 a) ((sw01_le hT.one_le).mpr ha) (sw01 b)
      ((sw01_le hT.one_le).mpr hb) hab
    rw [← sw01_sw01 a, this, sw01_sw01]
  first := hT.first
  first_joins := by
    show Joins ends e (y 1) (y 0)
    exact hT.first_joins.symm
  mem := hT.mem
  joins j h2 hj := by
    obtain ⟨r, hr, hJ⟩ := hT.joins j h2 hj
    refine ⟨sw01 r, (sw01_lt h2).mpr hr, ?_⟩
    simp only [Function.comp, sw01_sw01, sw01_of_two_le h2]
    exact hJ
  col j h2 hj := by
    obtain ⟨l, hl, hm⟩ := hT.col j h2 hj
    refine ⟨sw01 l, (sw01_lt h2).mpr hl, ?_⟩
    simp only [Function.comp, sw01_sw01]
    exact hm

theorem ElemUpTo.of_swap01 {c : ι → Fin k} {y : ℕ → V} {p : ℕ} (hp : 1 ≤ p)
    (h : ElemUpTo ends s c (y ∘ sw01) p) : ElemUpTo ends s c y p := by
  intro a ha b hb hab β hma hmb
  apply h (sw01 a) ((sw01_le hp).mpr ha) (sw01 b) ((sw01_le hp).mpr hb)
    (fun h' => hab (by rw [← sw01_sw01 a, h', sw01_sw01])) β
  · simpa [Function.comp, sw01_sw01] using hma
  · simpa [Function.comp, sw01_sw01] using hmb

theorem elemUpTo_zero {c : ι → Fin k} {y : ℕ → V} : ElemUpTo ends s c y 0 :=
  fun a ha b hb hab => absurd (by omega : a = b) hab

variable [Fintype V] [Fintype ι]

/-- `TQ 0`: Kierstead paths are elementary. -/
theorem tq_zero (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) (p : ℕ) : TQ ends s e k 0 p := by
  induction p using Nat.strong_induction_on with
  | _ p IH =>
    intro c y f hc hT hP
    have hel : ElemUpTo ends s c y (p - 1) := by
      by_cases hp1 : p = 1
      · subst hp1; exact elemUpTo_zero
      · exact IH (p - 1) (by have := hT.one_le; omega) c y f hc
          (hT.prefix (by have := hT.one_le; omega) (by omega)) (hP.prefix (by omega))
    exact kierstead hloop hdeg hno he p c y f hc hT hP hel

/-- `TQ q` for `q ≤ 2`. -/
theorem tq_le_two (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) {q : ℕ} (hq : q ≤ 2) (p : ℕ) :
    TQ ends s e k q p := by
  intro c y f hc hT hP
  by_cases hq1 : q ≤ 1
  · exact tq_zero hloop hdeg hno he p c y f hc hT (hP.zero_of_le_one hT hq1)
  by_cases hp1 : p = 1
  · subst hp1
    exact tq_zero hloop hdeg hno he 1 c y f hc hT (PathFrom.zero_of_le_one hT (q := 1)
      (fun j hj hj1 => absurd hj1 (by omega)) le_rfl)
  have hp2 : 2 ≤ p := by have := hT.one_le; omega
  have hP2 : PathFrom ends y f 2 p := hP.mono (by omega)
  obtain ⟨r, hr, hJ⟩ := hT.joins 2 le_rfl hp2
  by_cases hr1 : r = 1
  · subst hr1
    refine tq_zero hloop hdeg hno he p c y f hc hT (fun j hj hjp => ?_)
    by_cases hj1 : j = 1
    · subst hj1; rw [hT.first]; exact hT.first_joins.symm
    by_cases hj2 : j = 2
    · subst hj2; exact hJ
    · exact hP2 j (by omega) hjp
  · have hr0 : r = 0 := by omega
    subst hr0
    refine ElemUpTo.of_swap01 hT.one_le
      (tq_zero hloop hdeg hno he p c (y ∘ sw01) f hc hT.swap01 (fun j hj hjp => ?_))
    by_cases hj1 : j = 1
    · subst hj1
      show Joins ends (f 1) (y 0) (y 1)
      rw [hT.first]; exact hT.first_joins
    by_cases hj2 : j = 2
    · subst hj2
      show Joins ends (f 2) (y 2) (y 0)
      exact hJ
    · have h1 := hP2 j (by omega) hjp
      simp only [Function.comp, sw01_of_two_le (show 2 ≤ j by omega),
        sw01_of_two_le (show 2 ≤ j - 1 by omega)]
      exact h1

/-- The induction step `q ≥ 3`. -/
theorem tq_step (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) {q : ℕ} (hq3 : 3 ≤ q)
    (hOut : ∀ q' < q, ∀ p', TQ ends s e k q' p') (p : ℕ) : TQ ends s e k q p := by
  induction p using Nat.strong_induction_on with
  | _ p hIn =>
    intro c y f hc hT hP
    by_contra hne
    have hel : ElemUpTo ends s c y (p - 1) := by
      by_cases hp1 : p = 1
      · subst hp1; exact elemUpTo_zero
      · exact hIn (p - 1) (by have := hT.one_le; omega) c y f hc
          (hT.prefix (by have := hT.one_le; omega) (by omega)) (hP.prefix (by omega))
    obtain ⟨i, hip, α, hmi, hmp⟩ := exists_common_of_not_elemUpTo hel hne
    rcases lt_trichotomy q p with hqp | hqp | hpq
    · exact case2 hloop hdeg hno he hOut hIn hP hq3 hqp hc hT hel hip hmi hmp
    · subst hqp
      obtain ⟨r, hr, hJ⟩ := hT.joins q (by omega) le_rfl
      by_cases hr1 : r = q - 1
      · subst hr1
        exact hne (hOut (q - 1) (by omega) q c y f hc hT (fun j hj hjq => by
          have : j = q := by omega
          subst this; exact hJ))
      · exact case1 hloop hdeg he hOut hq3 hc hT hel hJ (show r ≤ q - 2 by omega) hip hmi hmp
    · exact hne (hOut p hpq p c y f hc hT PathFrom.self)

/-- **Tashkinov's theorem.** -/
theorem tashkinov (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) {c : ι → Fin k} (hc : ProperOn ends s c)
    {y : ℕ → V} {f : ℕ → ι} {p : ℕ} (hT : IsTT ends s c e y f p) : ElemUpTo ends s c y p := by
  have key : ∀ q p', TQ ends s e k q p' := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q hOut =>
      by_cases hq : q ≤ 2
      · exact tq_le_two hloop hdeg hno he hq
      · exact tq_step hloop hdeg hno he (by omega) hOut
  exact key p p c y f hc hT PathFrom.self

end GoldbergSeymour

-- Source module GoldbergSeymour.Closure
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Closed Tashkinov trees and defective colours

* `exists_closed_tt`: every colouring admits a Tashkinov tree whose vertex set is closed (grow the
  tree by boundary edges whose colour is missing in the tree, until none is left);
* `exists_defective`: under `NoExt`, `k ≥ Δ + 1` and `ρ ≤ k`, the vertex set `T₀` of such a tree is
  elementary (Tashkinov) and closed but not strongly closed (density lemma), so some colour `δ`
  appears on at least two boundary edges of `T₀`. This is the starting configuration of the
  Chen–Hao–Yu–Zang proof (`T₀ = cl(G[g])`, connecting colour `δ₀`).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}

/-- The vertex set `{y 0, …, y p}` of a Tashkinov tree. -/
def vertsOf (y : ℕ → V) (p : ℕ) : Finset V := (range (p + 1)).image y

theorem mem_vertsOf {y : ℕ → V} {p : ℕ} {x : V} : x ∈ vertsOf y p ↔ ∃ a ≤ p, y a = x := by
  simp only [vertsOf, mem_image, mem_range]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a, by omega, h⟩, fun ⟨a, ha, h⟩ => ⟨a, by omega, h⟩⟩

theorem ElemUpTo.elementary {c : ι → Fin k} {y : ℕ → V} {p : ℕ} (h : ElemUpTo ends s c y p) :
    Elementary ends s c (vertsOf y p) := by
  intro x hx z hz hxz β hmx hmz
  obtain ⟨a, ha, rfl⟩ := mem_vertsOf.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_vertsOf.mp hz
  exact h a ha b hb (fun hab => hxz (hab ▸ rfl)) β hmx hmz

theorem IsTT.card_vertsOf {c : ι → Fin k} {y : ℕ → V} {f : ℕ → ι} {p : ℕ}
    (hT : IsTT ends s c e y f p) : (vertsOf y p).card = p + 1 := by
  rw [vertsOf, card_image_of_injOn, card_range]
  intro a ha b hb hab
  simp only [coe_range, Set.mem_Iio] at ha hb
  exact hT.inj a (by omega) b (by omega) hab

/-- The Tashkinov tree consisting of the uncoloured edge alone. -/
theorem isTT_one (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (he : e ∉ s) (c : ι → Fin k) :
    IsTT ends s c e (fun n => if n = 0 then (ends e).1 else (ends e).2) (fun _ => e) 1 where
  one_le := le_rfl
  inj a ha b hb hab := by
    have ha' : a = 0 ∨ a = 1 := by omega
    have hb' : b = 0 ∨ b = 1 := by omega
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · rfl
    · exact absurd hab (by simpa using hloop e)
    · exact absurd hab.symm (by simpa using hloop e)
    · rfl
  first := rfl
  first_joins := Or.inl ⟨by simp, by simp⟩
  mem j h2 hj := absurd hj (by omega)
  joins j h2 hj := absurd hj (by omega)
  col j h2 hj := absurd hj (by omega)

/-- Growing a Tashkinov tree by one boundary edge whose colour is missing in the tree. -/
theorem IsTT.grow {c : ι → Fin k} {y : ℕ → V} {f : ℕ → ι} {p : ℕ}
    (hT : IsTT ends s c e y f p) {i : ι} (hi : i ∈ s) {a l : ℕ} (ha : a ≤ p) (hl : l ≤ p)
    {z : V} (hz : ∀ b ≤ p, y b ≠ z) (hJ : Joins ends i z (y a))
    (hm : Misses ends s c (y l) (c i)) :
    IsTT ends s c e (fun n => if n ≤ p then y n else z) (fun n => if n ≤ p then f n else i)
      (p + 1) where
  one_le := by omega
  inj u hu v hv huv := by
    by_cases hup : u ≤ p <;> by_cases hvp : v ≤ p
    · simp only [hup, hvp, if_true] at huv; exact hT.inj u hup v hvp huv
    · simp only [hup, hvp, if_true, if_false] at huv; exact absurd huv (hz u hup)
    · simp only [hup, hvp, if_true, if_false] at huv; exact absurd huv.symm (hz v hvp)
    · omega
  first := by simp only [show 1 ≤ p from hT.one_le, if_true]; exact hT.first
  first_joins := by
    simp only [show 0 ≤ p from Nat.zero_le p, show 1 ≤ p from hT.one_le, if_true]
    exact hT.first_joins
  mem j h2 hj := by
    by_cases hjp : j ≤ p
    · simp only [hjp, if_true]; exact hT.mem j h2 hjp
    · simp only [hjp, if_false]; exact hi
  joins j h2 hj := by
    by_cases hjp : j ≤ p
    · obtain ⟨r, hr, hJ'⟩ := hT.joins j h2 hjp
      exact ⟨r, hr, by simp only [hjp, show r ≤ p by omega, if_true]; exact hJ'⟩
    · refine ⟨a, by omega, ?_⟩
      simp only [hjp, ha, if_true, if_false]; exact hJ
  col j h2 hj := by
    by_cases hjp : j ≤ p
    · obtain ⟨l', hl', hm'⟩ := hT.col j h2 hjp
      exact ⟨l', hl', by simp only [hjp, show l' ≤ p by omega, if_true]; exact hm'⟩
    · refine ⟨l, by omega, ?_⟩
      simp only [hjp, hl, if_true, if_false]; exact hm

/-- A tree that cannot be grown has a closed vertex set. -/
theorem exists_closed_tt_aux {c : ι → Fin k} [Fintype V] (m : ℕ) :
    ∀ (y : ℕ → V) (f : ℕ → ι) (p : ℕ), IsTT ends s c e y f p → Fintype.card V ≤ p + m →
      ∃ (y' : ℕ → V) (f' : ℕ → ι) (p' : ℕ), IsTT ends s c e y' f' p' ∧
        Closed ends s c (vertsOf y' p') ∧ p ≤ p' ∧ ∀ n ≤ p, y' n = y n ∧ f' n = f n := by
  induction m with
  | zero =>
    intro y f p hT hcard
    have := card_le_univ (vertsOf y p)
    rw [hT.card_vertsOf] at this
    omega
  | succ m ih =>
    intro y f p hT hcard
    by_cases hcl : Closed ends s c (vertsOf y p)
    · exact ⟨y, f, p, hT, hcl, le_rfl, fun n _ => ⟨rfl, rfl⟩⟩
    · unfold Closed at hcl
      push_neg at hcl
      obtain ⟨i, hi, hb, x, hx, hm⟩ := hcl
      obtain ⟨l, hl, rfl⟩ := mem_vertsOf.mp hx
      -- the end of `i` outside the tree
      have key : ∃ z, (∀ b ≤ p, y b ≠ z) ∧ ∃ a ≤ p, Joins ends i z (y a) := by
        unfold IsBoundary at hb
        rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨a, ha, hya⟩ := mem_vertsOf.mp h1
          refine ⟨(ends i).2, fun b hb' h => h2 (mem_vertsOf.mpr ⟨b, hb', h⟩), a, ha, ?_⟩
          exact Or.inr ⟨hya.symm, rfl⟩
        · obtain ⟨a, ha, hya⟩ := mem_vertsOf.mp h2
          refine ⟨(ends i).1, fun b hb' h => h1 (mem_vertsOf.mpr ⟨b, hb', h⟩), a, ha, ?_⟩
          exact Or.inl ⟨rfl, hya.symm⟩
      obtain ⟨z, hz, a, ha, hJ⟩ := key
      obtain ⟨y', f', p', hT', hcl', hpp, hagree⟩ :=
        ih _ _ (p + 1) (hT.grow hi ha hl hz hJ hm) (by omega)
      refine ⟨y', f', p', hT', hcl', by omega, fun n hn => ?_⟩
      obtain ⟨h1, h2⟩ := hagree n (by omega)
      simp only [hn, if_true] at h1 h2
      exact ⟨h1, h2⟩

/-- Every colouring admits a closed Tashkinov tree. -/
theorem exists_closed_tt [Fintype V] (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (he : e ∉ s)
    (c : ι → Fin k) :
    ∃ (y : ℕ → V) (f : ℕ → ι) (p : ℕ), IsTT ends s c e y f p ∧ Closed ends s c (vertsOf y p) := by
  obtain ⟨y, f, p, hT, hcl, -⟩ :=
    exists_closed_tt_aux (Fintype.card V) _ _ 1 (isTT_one hloop he c) (by omega)
  exact ⟨y, f, p, hT, hcl⟩

/-- **Defective colours.** Under `NoExt`, `k ≥ Δ + 1` and `ρ ≤ k`, every proper colouring of `s`
has a closed elementary Tashkinov tree containing both ends of `e`, and some colour appears on at
least two of its boundary edges. -/
theorem exists_defective [Fintype V] [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hρ : DensityLe ends k) (hno : NoExt ends s e k)
    (he : e ∉ s) {c : ι → Fin k} (hc : ProperOn ends s c) :
    ∃ (y : ℕ → V) (f : ℕ → ι) (p : ℕ), IsTT ends s c e y f p ∧
      Elementary ends s c (vertsOf y p) ∧ Closed ends s c (vertsOf y p) ∧
      ∃ δ, 2 ≤ (s.filter fun i => IsBoundary ends (vertsOf y p) i ∧ c i = δ).card := by
  obtain ⟨y, f, p, hT, hcl⟩ := exists_closed_tt hloop he c
  have hel := (tashkinov hloop hdeg hno he hc hT).elementary
  refine ⟨y, f, p, hT, hel, hcl, ?_⟩
  by_contra hno2
  push_neg at hno2
  have heX : (ends e).1 ∈ vertsOf y p ∧ (ends e).2 ∈ vertsOf y p := by
    rcases hT.first_joins with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨mem_vertsOf.mpr ⟨0, by omega, h0.symm⟩,
        mem_vertsOf.mpr ⟨1, hT.one_le, h1.symm⟩⟩
    · exact ⟨mem_vertsOf.mpr ⟨1, hT.one_le, h0.symm⟩,
        mem_vertsOf.mpr ⟨0, by omega, h1.symm⟩⟩
  obtain ⟨β₀, hβ₀⟩ := exists_misses hdeg s c (ends e).1
  exact not_elementary_stronglyClosed hloop hρ hc he heX hβ₀ hel
    ⟨hcl, fun δ => by have := hno2 δ; omega⟩

end GoldbergSeymour

-- Source module GoldbergSeymour.ExitPath
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Exit paths

For a vertex set `X` and colours `α`, `β`, an *exit path* (Chen–Jing–Zang, §2.3; Chen–Hao–Yu–Zang,
§3) is a chain path of `α`/`β`-edges starting at a vertex of `X`, with all other vertices outside
`X`, ending at a vertex missing `α` or `β` (an end of its Kempe chain).

* `IsExit`; `IsExit.first_colour`: if `X` is closed and `α` is missing in `X`, the first edge is a
  boundary edge coloured `β`;
* `IsExit.eq_end_of_eq_start`: two such exit paths with the same start have the same end
  (forward uniqueness of Kempe chains).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}

/-- An exit path of `X` for the colours `α`, `β`. -/
structure IsExit (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α β : Fin k) (X : Finset V)
    (x : ℕ → V) (g : ℕ → ι) (m : ℕ) : Prop where
  one_le : 1 ≤ m
  path : IsChainPath ends s c α β x g m
  start : x 0 ∈ X
  out : ∀ l, 1 ≤ l → l ≤ m → x l ∉ X
  last : MissAB ends s c α β (x m)

/-- An edge joining `a` to `b` and to `b'` has `b = b'`. -/
theorem Joins.eq_right {i : ι} {a b b' : V} (h : Joins ends i a b) (h' : Joins ends i a b') :
    b = b' := by
  unfold Joins at h h'
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · exact h2.symm.trans h2'
  · exact h2.symm.trans (h2'.trans (h1.symm.trans h1'))
  · exact h1.symm.trans (h1'.trans (h2.symm.trans h2'))
  · exact h1.symm.trans h1'

/-- Consecutive edges of a chain path are distinct. -/
theorem IsChainPath.ne_succ {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) {l : ℕ} (hl1 : 1 ≤ l) (hlm : l + 1 ≤ m) :
    g l ≠ g (l + 1) := by
  intro heq
  have h1 := hP.joins l hl1 (by omega)
  have h2 := hP.joins (l + 1) (by omega) hlm
  rw [Nat.add_sub_cancel] at h2
  rw [heq] at h1
  have := h1.eq_right h2.symm
  have := hP.inj (l - 1) (by omega) (l + 1) (by omega) this
  omega

/-- Consecutive edges of a chain path have distinct colours. -/
theorem IsChainPath.col_ne_succ (hc : ProperOn ends s c) {α β : Fin k} {x : ℕ → V}
    {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c α β x g m) {l : ℕ} (hl1 : 1 ≤ l)
    (hlm : l + 1 ≤ m) : c (g l) ≠ c (g (l + 1)) := by
  have h1 := hP.joins l hl1 (by omega)
  have h2 := hP.joins (l + 1) (by omega) hlm
  rw [Nat.add_sub_cancel] at h2
  exact hc _ (hP.mem l hl1 (by omega)) _ (hP.mem (l + 1) (by omega) hlm) (hP.ne_succ hl1 hlm)
    ⟨x l, h1.incident_left, h2.incident_right⟩

/-- An interior vertex of a chain path misses neither colour. -/
theorem IsChainPath.not_missAB (hc : ProperOn ends s c) {α β : Fin k} {x : ℕ → V}
    {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c α β x g m) {l : ℕ} (hl1 : 1 ≤ l)
    (hlm : l + 1 ≤ m) : ¬ MissAB ends s c α β (x l) := by
  have h1 := hP.joins l hl1 (by omega)
  have h2 := hP.joins (l + 1) (by omega) hlm
  rw [Nat.add_sub_cancel] at h2
  have m1 : ∀ μ, Misses ends s c (x l) μ → c (g l) ≠ μ := fun μ h =>
    h _ (hP.mem l hl1 (by omega)) h1.incident_left
  have m2 : ∀ μ, Misses ends s c (x l) μ → c (g (l + 1)) ≠ μ := fun μ h =>
    h _ (hP.mem (l + 1) (by omega) hlm) h2.incident_right
  have hne := hP.col_ne_succ hc hl1 hlm
  rintro (h | h)
  · exact three_in_two (hP.col l hl1 (by omega)) (hP.col (l + 1) (by omega) hlm) (Or.inl rfl)
      hne (m1 _ h) (m2 _ h)
  · exact three_in_two (hP.col l hl1 (by omega)) (hP.col (l + 1) (by omega) hlm) (Or.inr rfl)
      hne (m1 _ h) (m2 _ h)

/-- The first edge of an exit path of a closed set in which `α` is missing is a boundary edge
coloured `β`. -/
theorem IsExit.first_colour {α β : Fin k} {X : Finset V} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hE : IsExit ends s c α β X x g m) (hcl : Closed ends s c X)
    (hα : ∃ v ∈ X, Misses ends s c v α) : c (g 1) = β := by
  have hJ := hE.path.joins 1 le_rfl hE.one_le
  have hb : IsBoundary ends X (g 1) := by
    have h1 : x 1 ∉ X := hE.out 1 le_rfl hE.one_le
    have h0 : x 0 ∈ X := hE.start
    unfold IsBoundary
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨h1, h0⟩
    · left; rw [e1, e2]; exact ⟨h0, h1⟩
  rcases hE.path.col 1 le_rfl hE.one_le with h | h
  · obtain ⟨v, hv, hm⟩ := hα
    exact absurd (h ▸ hm) (hcl _ (hE.path.mem 1 le_rfl hE.one_le) hb v hv)
  · exact h

/-- **Forward uniqueness**: two exit paths of a closed set `X` (with `α` missing in `X`) that start
at the same vertex coincide; in particular they have the same end. -/
theorem IsExit.eq_end_of_eq_start (hc : ProperOn ends s c) {α β : Fin k} {X : Finset V}
    (hcl : Closed ends s c X) (hα : ∃ v ∈ X, Misses ends s c v α) {x x' : ℕ → V}
    {g g' : ℕ → ι} {m m' : ℕ} (hE : IsExit ends s c α β X x g m)
    (hE' : IsExit ends s c α β X x' g' m') (h0 : x 0 = x' 0) : x m = x' m' := by
  -- the two paths agree up to `min m m'`
  have agree : ∀ n, n ≤ m → n ≤ m' → x n = x' n ∧ (1 ≤ n → g n = g' n) := by
    intro n
    induction n with
    | zero => intro _ _; exact ⟨h0, fun h => absurd h (by omega)⟩
    | succ n ih =>
      intro hn hn'
      obtain ⟨hx, hg⟩ := ih (by omega) (by omega)
      have hJ := hE.path.joins (n + 1) (by omega) hn
      have hJ' := hE'.path.joins (n + 1) (by omega) hn'
      rw [Nat.add_sub_cancel] at hJ hJ'
      have hmem := hE.path.mem (n + 1) (by omega) hn
      have hmem' := hE'.path.mem (n + 1) (by omega) hn'
      -- the two next edges have the same colour
      have hcol : c (g (n + 1)) = c (g' (n + 1)) := by
        by_cases hn0 : n = 0
        · subst hn0
          rw [hE.first_colour hcl hα, hE'.first_colour hcl hα]
        · have hgn := hg (by omega)
          have hA := hE.path.col_ne_succ hc (l := n) (by omega) hn
          have hB := hE'.path.col_ne_succ hc (l := n) (by omega) hn'
          rw [← hgn] at hB
          by_contra hab
          exact three_in_two (hE.path.col (n + 1) (by omega) hn)
            (hE'.path.col (n + 1) (by omega) hn') (hE.path.col n (by omega) (by omega)) hab
            (Ne.symm hA) (Ne.symm hB)
      have hgeq : g (n + 1) = g' (n + 1) := by
        by_contra hne
        exact hc _ hmem _ hmem' hne ⟨x n, hJ.incident_right, by rw [hx]; exact hJ'.incident_right⟩
          hcol
      refine ⟨?_, fun _ => hgeq⟩
      rw [hgeq] at hJ
      exact hJ.symm.eq_right (b' := x' (n + 1)) (by rw [hx]; exact hJ'.symm)
  rcases lt_trichotomy m m' with hlt | heq | hgt
  · have := (agree m le_rfl hlt.le).1
    exact absurd (this ▸ hE.last) (hE'.path.not_missAB hc hE.one_le hlt)
  · subst heq; exact (agree m le_rfl le_rfl).1
  · have := (agree m' hgt.le le_rfl).1
    exact absurd (this.symm ▸ hE'.last) (hE.path.not_missAB hc hE'.one_le hgt)

/-! ### Generic transfer lemmas -/

theorem MissAB.symm {α β : Fin k} {v : V} (h : MissAB ends s c α β v) : MissAB ends s c β α v :=
  Or.symm h

theorem IsChainPath.symm {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) : IsChainPath ends s c β α x g m :=
  ⟨hP.inj, hP.mem, fun l h1 h2 => (hP.col l h1 h2).symm, hP.joins⟩

/-- A `γ`/`β` chain path stays one after any `γ`/`β` Kempe change. -/
theorem IsChainPath.kempeSwap_same {γ β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c γ β x g m) (C : Set V) :
    IsChainPath ends s (kempeSwap ends c γ β C) γ β x g m := by
  refine ⟨hP.inj, hP.mem, fun l h1 h2 => ?_, hP.joins⟩
  have hcol := hP.col l h1 h2
  rcases kempeSwap_mem_pair (ends := ends) (c := c) (α := γ) (β := β) (C := C) (i := g l)
    with h | h <;> rw [h]
  · exact hcol
  · exact swap_mem_or hcol

theorem MissAB.kempeSwap {γ β : Fin k} {C : Set V} (hC : KempeClosed ends s c γ β C) {v : V}
    (h : MissAB ends s c γ β v) : MissAB ends s (ShannonColouring.kempeSwap ends c γ β C) γ β v := by
  unfold MissAB
  rw [misses_kempeSwap_iff hC, misses_kempeSwap_iff hC]
  by_cases hv : v ∈ C
  · rw [if_pos hv, if_pos hv, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact h.symm
  · rw [if_neg hv, if_neg hv]; exact h

theorem kempeSwap_of_first_notMem {α β : Fin k} {C : Set V} {i : ι} (h : (ends i).1 ∉ C) :
    kempeSwap ends c α β C i = c i := by
  simp [kempeSwap, h]

/-- A shifted chain path. -/
theorem IsChainPath.shift {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) {l : ℕ} (hl : l ≤ m) :
    IsChainPath ends s c α β (fun n => x (l + n)) (fun n => g (l + n)) (m - l) where
  inj a ha b hb hab := by
    have := hP.inj (l + a) (by omega) (l + b) (by omega) hab
    omega
  mem n h1 h2 := hP.mem (l + n) (by omega) (by omega)
  col n h1 h2 := hP.col (l + n) (by omega) (by omega)
  joins n h1 h2 := by
    have := hP.joins (l + n) (by omega) (by omega)
    rwa [show l + n - 1 = l + (n - 1) by omega] at this

/-- An edge with a colour missing in a closed set `X` is not a boundary edge; so if two colours
are missing in `X`, the set is Kempe-closed for them. -/
theorem Closed.kempeClosed {X : Finset V} (hcl : Closed ends s c X) {α β : Fin k}
    {u v : V} (hu : u ∈ X) (hv : v ∈ X) (hmu : Misses ends s c u α)
    (hmv : Misses ends s c v β) : KempeClosed ends s c α β {w | w ∈ X} := by
  intro i hi hcol
  have hnb : ¬ IsBoundary ends X i := by
    intro hb
    rcases hcol with h | h
    · exact hcl i hi hb u hu (h ▸ hmu)
    · exact hcl i hi hb v hv (h ▸ hmv)
  unfold IsBoundary at hnb
  show (ends i).1 ∈ X ↔ (ends i).2 ∈ X
  tauto

/-- The complement of a closed set in which `α` and `γ` are missing is Kempe-closed for them. -/
theorem Closed.kempeClosed_compl {X : Finset V} (hcl : Closed ends s c X) {α β : Fin k}
    {u v : V} (hu : u ∈ X) (hv : v ∈ X) (hmu : Misses ends s c u α)
    (hmv : Misses ends s c v β) : KempeClosed ends s c α β {w | w ∉ X} := by
  intro i hi hcol
  have := hcl.kempeClosed hu hv hmu hmv i hi hcol
  show (ends i).1 ∉ X ↔ (ends i).2 ∉ X
  exact not_congr this

end GoldbergSeymour

-- Source module GoldbergSeymour.ExitThree
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# No three exit paths from a closed Tashkinov tree

Chen–Jing–Zang (arXiv:1901.10316), Lemma 4.1; the base case `n = 0` of Chen–Hao–Yu–Zang,
Lemma 3.1. Let `T` be a closed Tashkinov tree, `α` a colour missing in `T` and `β` any colour.
Then there are no three `(T, c, α, β)`-exit paths with pairwise distinct ends.

Proof: take a counterexample minimizing the total length, with exits `P₁, P₂, P₃` starting at
`b₁, b₂ ≺ b₃` in the tree order. Pick `γ` missing at `b₃`; swap `α`, `γ` outside `T` (`σ₁`), then
`γ`, `β` on `P₃` (`σ₂`). Then `β` is missing at `b₃`, and `T(b₃)` plus the first edges of `P₁`,
`P₂` is a Tashkinov tree; let `T''` be a closure. If an end of some `Pᵢ` lies in `T''`, then
`γ` and `β` are missing in the closed set `T''`, so all of `P₁`, `P₃` lie in `T''` and their
distinct ends both miss `γ`, contradicting Tashkinov's theorem; otherwise the parts of the
`Pᵢ` after their last vertex in `T''` are three shorter exit paths of `T''` (for `β`, `γ`).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}

/-- No three exit paths with pairwise distinct ends and total length at most `N`. -/
def ExitStmt (ends : ι → V × V) (s : Finset ι) (e : ι) (k : ℕ) (N : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (y : ℕ → V) (f : ℕ → ι) (p : ℕ) (α β : Fin k)
    (x₁ x₂ x₃ : ℕ → V) (g₁ g₂ g₃ : ℕ → ι) (m₁ m₂ m₃ : ℕ),
    ProperOn ends s c → IsTT ends s c e y f p → Closed ends s c (vertsOf y p) →
    (∃ v ∈ vertsOf y p, Misses ends s c v α) →
    IsExit ends s c α β (vertsOf y p) x₁ g₁ m₁ → IsExit ends s c α β (vertsOf y p) x₂ g₂ m₂ →
    IsExit ends s c α β (vertsOf y p) x₃ g₃ m₃ →
    x₁ m₁ ≠ x₂ m₂ → x₁ m₁ ≠ x₃ m₃ → x₂ m₂ ≠ x₃ m₃ → m₁ + m₂ + m₃ ≤ N → False

theorem mem_vertsOf_self {y : ℕ → V} {p t : ℕ} (ht : t ≤ p) : y t ∈ vertsOf y p :=
  mem_vertsOf.mpr ⟨t, ht, rfl⟩

/-- The last index of a chain path in a set. -/
theorem exists_last_in {x : ℕ → V} {m : ℕ} {X : Finset V} (h0 : x 0 ∈ X) :
    ∃ l ≤ m, x l ∈ X ∧ ∀ n, l < n → n ≤ m → x n ∉ X :=
  ⟨Nat.findGreatest (fun l => x l ∈ X) m, Nat.findGreatest_le m,
    Nat.findGreatest_spec (P := fun l => x l ∈ X) (Nat.zero_le m) h0,
    fun n hn hnm => Nat.findGreatest_is_greatest hn hnm⟩

variable [Fintype V] [Fintype ι]

/-- The core step, with `P₃` starting latest in the tree order. -/
theorem exit_core (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) {N : ℕ} (IH : ∀ N' < N, ExitStmt ends s e k N')
    {c : ι → Fin k} {y : ℕ → V} {f : ℕ → ι} {p : ℕ} {α β : Fin k}
    {x₁ x₂ x₃ : ℕ → V} {g₁ g₂ g₃ : ℕ → ι} {m₁ m₂ m₃ : ℕ}
    (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p) (hcl : Closed ends s c (vertsOf y p))
    (hα : ∃ v ∈ vertsOf y p, Misses ends s c v α)
    (hE₁ : IsExit ends s c α β (vertsOf y p) x₁ g₁ m₁)
    (hE₂ : IsExit ends s c α β (vertsOf y p) x₂ g₂ m₂)
    (hE₃ : IsExit ends s c α β (vertsOf y p) x₃ g₃ m₃)
    (h12 : x₁ m₁ ≠ x₂ m₂) (h13 : x₁ m₁ ≠ x₃ m₃) (h23 : x₂ m₂ ≠ x₃ m₃) (hN : m₁ + m₂ + m₃ ≤ N)
    {t₁ t₂ t₃ : ℕ} (ht₁ : t₁ ≤ p) (ht₂ : t₂ ≤ p) (ht₃ : t₃ ≤ p) (hy₁ : y t₁ = x₁ 0)
    (hy₂ : y t₂ = x₂ 0) (hy₃ : y t₃ = x₃ 0) (h13t : t₁ < t₃) (h23t : t₂ < t₃) : False := by
  set X := vertsOf y p with hX
  have hel := tashkinov hloop hdeg hno he hc hT
  have hb₁ := hE₁.first_colour hcl hα
  have hβX : ∀ v ∈ X, ¬ Misses ends s c v β := by
    intro v hv hm
    have hJ := hE₁.path.joins 1 le_rfl hE₁.one_le
    have hb : IsBoundary ends X (g₁ 1) := by
      have h1 : x₁ 1 ∉ X := hE₁.out 1 le_rfl hE₁.one_le
      unfold IsBoundary
      rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · right; rw [e1, e2]; exact ⟨h1, hE₁.start⟩
      · left; rw [e1, e2]; exact ⟨hE₁.start, h1⟩
    exact hcl _ (hE₁.path.mem 1 le_rfl hE₁.one_le) hb v hv (by rw [hb₁]; exact hm)
  obtain ⟨γ, hγ⟩ := exists_misses hdeg s c (y t₃)
  have hb₃X : y t₃ ∈ X := mem_vertsOf_self ht₃
  have hγβ : γ ≠ β := fun h => hβX _ hb₃X (h ▸ hγ)
  have hαβ : α ≠ β := by
    obtain ⟨v, hv, hm⟩ := hα
    exact fun h => hβX v hv (h ▸ hm)
  obtain ⟨vα, hvα, hmα⟩ := hα
  -- σ₁: swap `α`, `γ` outside `X`
  have hC₁ : KempeClosed ends s c α γ {w | w ∉ X} := hcl.kempeClosed_compl hvα hb₃X hmα hγ
  set σ₁ := kempeSwap ends c α γ {w | w ∉ X} with hσ₁def
  have hσ₁ : ProperOn ends s σ₁ := hc.kempeSwap hC₁
  have sw₁ : ∀ {i}, c i ≠ α → c i ≠ γ → σ₁ i = c i := fun h1 h2 => kempeSwap_eq_of_ne h1 h2
  have fixX : ∀ i, (ends i).1 ∈ X → σ₁ i = c i := fun i h =>
    kempeSwap_of_first_notMem (by simpa using h)
  have missX : ∀ v ∈ X, ∀ μ, Misses ends s σ₁ v μ ↔ Misses ends s c v μ := fun v hv μ =>
    misses_kempeSwap_of_notMem_iff hC₁ (by simpa using hv) μ
  have treeFirst : ∀ j, 2 ≤ j → j ≤ p → (ends (f j)).1 ∈ X := by
    intro j h2 hj
    obtain ⟨r, hr, hJ⟩ := hT.joins j h2 hj
    rcases hJ with ⟨e1, _⟩ | ⟨e1, _⟩
    · rw [e1]; exact mem_vertsOf_self hj
    · rw [e1]; exact mem_vertsOf_self (by omega)
  have hT₁ : IsTT ends s σ₁ e y f p := hT.recolour (fun j h2 hj => by
    obtain ⟨l, hl, hm⟩ := hT.col j h2 hj
    exact ⟨l, hl, by rw [fixX _ (treeFirst j h2 hj), missX _ (mem_vertsOf_self (by omega))]; exact hm⟩)
  have hcl₁ : Closed ends s σ₁ X := by
    intro i hi hb v hv hm
    have hne1 : c i ≠ α := fun h => hcl i hi hb vα hvα (h ▸ hmα)
    have hne2 : c i ≠ γ := fun h => hcl i hi hb (y t₃) hb₃X (h ▸ hγ)
    rw [sw₁ hne1 hne2, missX v hv] at hm
    exact hcl i hi hb v hv hm
  -- the exits become `γ`/`β` exits under σ₁
  have exit₁ : ∀ {x : ℕ → V} {g : ℕ → ι} {m : ℕ}, IsExit ends s c α β X x g m →
      IsExit ends s σ₁ γ β X x g m := by
    intro x g m hE
    have hfirst := hE.first_colour hcl ⟨vα, hvα, hmα⟩
    refine ⟨hE.one_le, ⟨hE.path.inj, hE.path.mem, fun l h1 h2 => ?_, hE.path.joins⟩, hE.start,
      hE.out, ?_⟩
    · by_cases hl1 : l = 1
      · subst hl1
        right
        rw [sw₁ (by rw [hfirst]; exact hαβ.symm) (by rw [hfirst]; exact hγβ.symm), hfirst]
      · have hJ := hE.path.joins l h1 h2
        have hout : (ends (g l)).1 ∈ {w | w ∉ X} := by
          rcases hJ with ⟨e1, _⟩ | ⟨e1, _⟩
          · rw [e1]; exact hE.out l h1 h2
          · rw [e1]; exact hE.out (l - 1) (by omega) (by omega)
        rcases hE.path.col l h1 h2 with h | h
        · left
          rw [show σ₁ (g l) = _ from kempeSwap_mem_or (Or.inl h), if_pos hout, h, Equiv.swap_apply_left]
        · right
          rw [sw₁ (by rw [h]; exact hαβ.symm) (by rw [h]; exact hγβ.symm), h]
    · have hxm : x m ∈ {w | w ∉ X} := hE.out m hE.one_le le_rfl
      unfold MissAB
      rw [misses_kempeSwap_of_mem_iff hC₁ hxm, misses_kempeSwap_of_mem_iff hC₁ hxm,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hαβ.symm hγβ.symm]
      exact hE.last
  have hE₁' := exit₁ hE₁
  have hE₂' := exit₁ hE₂
  have hE₃' := exit₁ hE₃
  -- σ₂: swap `γ`, `β` on `P₃`
  have hb₃γ : Misses ends s σ₁ (x₃ 0) γ := by rw [← hy₃, missX _ hb₃X]; exact hγ
  have hC₃ := hE₃'.path.kempeClosed hσ₁ hE₃'.one_le (Or.inl hb₃γ) hE₃'.last
  set C₃ := pathSet x₃ m₃ with hC₃def
  set σ₂ := kempeSwap ends σ₁ γ β C₃ with hσ₂def
  have hσ₂ : ProperOn ends s σ₂ := hσ₁.kempeSwap hC₃
  have sw₂out : ∀ {i}, (ends i).1 ∉ C₃ → σ₂ i = σ₁ i := fun h => kempeSwap_of_first_notMem h
  have P3X : ∀ v ∈ X, v ∈ C₃ → v = y t₃ := by
    intro v hv hvP
    obtain ⟨l, hl, rfl⟩ := mem_pathSet.mp hvP
    by_cases hl0 : l = 0
    · subst hl0; exact hy₃.symm
    · exact absurd hv (hE₃.out l (by omega) hl)
  have avoid : ∀ {x : ℕ → V} {g : ℕ → ι} {m : ℕ}, IsExit ends s σ₁ γ β X x g m →
      x 0 ≠ y t₃ → ∀ l ≤ m, x l ∉ C₃ := by
    intro x g m hE h0 l hl hin
    exact h0 (P3X _ hE.start ((hE.path.mem_iff_of_closed hC₃ l hl).mp hin))
  have h1t3 : x₁ 0 ≠ y t₃ := by
    rw [← hy₁]; intro h; have := hT.inj _ ht₁ _ ht₃ h; omega
  have h2t3 : x₂ 0 ≠ y t₃ := by
    rw [← hy₂]; intro h; have := hT.inj _ ht₂ _ ht₃ h; omega
  have av₁ := avoid hE₁' h1t3
  have av₂ := avoid hE₂' h2t3
  have hb₃C : y t₃ ∈ C₃ := mem_pathSet.mpr ⟨0, Nat.zero_le _, hy₃.symm⟩
  have hb₃β : Misses ends s σ₂ (y t₃) β := by
    rw [misses_kempeSwap_of_mem_iff hC₃ hb₃C, Equiv.swap_apply_right, hy₃]; exact hb₃γ
  -- the prefix `T(b₃)` survives
  have hγun : ∀ j, 2 ≤ j → j ≤ t₃ → c (f j) ≠ γ := by
    intro j h2 hj h
    have := hT.lt_of_col_misses (r := p) hel h2 (by omega) (by omega) ht₃ (by rw [h]; exact hγ)
    omega
  have hβun : ∀ j, 2 ≤ j → j ≤ p → c (f j) ≠ β := by
    intro j h2 hj h
    obtain ⟨l, hl, hm⟩ := hT.col j h2 hj
    exact hβX (y l) (mem_vertsOf_self (by omega)) (h ▸ hm)
  have hTpre : IsTT ends s σ₂ e y f t₃ :=
    (hT₁.prefix (by omega) ht₃).kempeSwap_of_unused hC₃ (fun j h2 hj => by
      rw [fixX _ (treeFirst j h2 (by omega))]
      exact ⟨hγun j h2 hj, hβun j h2 (by omega)⟩)
  -- the first edges of `P₁`, `P₂` keep the colour `β` under σ₂
  have firstCol : ∀ {x : ℕ → V} {g : ℕ → ι} {m : ℕ}, IsExit ends s c α β X x g m →
      (∀ l ≤ m, x l ∉ C₃) → σ₂ (g 1) = β := by
    intro x g m hE hav
    have hfirst := hE.first_colour hcl ⟨vα, hvα, hmα⟩
    have hJ := hE.path.joins 1 le_rfl hE.one_le
    have h1 : (ends (g 1)).1 ∉ C₃ := by
      rcases hJ with ⟨e1, _⟩ | ⟨e1, _⟩
      · rw [e1]; exact hav 1 hE.one_le
      · rw [e1]; exact hav 0 (Nat.zero_le _)
    rw [sw₂out h1, sw₁ (by rw [hfirst]; exact hαβ.symm) (by rw [hfirst]; exact hγβ.symm),
      hfirst]
  have hg₁ := firstCol hE₁ av₁
  have hg₂ := firstCol hE₂ av₂
  -- grow `T(b₃)` by the first edges of `P₁` and `P₂`
  have hJ₁ : Joins ends (g₁ 1) (x₁ 1) (y t₁) := by
    rw [hy₁]; simpa using hE₁.path.joins 1 le_rfl hE₁.one_le
  have hJ₂ : Joins ends (g₂ 1) (x₂ 1) (y t₂) := by
    rw [hy₂]; simpa using hE₂.path.joins 1 le_rfl hE₂.one_le
  have hx₁out : x₁ 1 ∉ X := hE₁.out 1 le_rfl hE₁.one_le
  have hx₂out : x₂ 1 ∉ X := hE₂.out 1 le_rfl hE₂.one_le
  have hT' := hTpre.grow (hE₁.path.mem 1 le_rfl hE₁.one_le) (a := t₁) (l := t₃) (by omega)
    le_rfl (fun b hb h => hx₁out (by rw [← h]; exact mem_vertsOf_self (by omega))) hJ₁
    (by rw [hg₁]; exact hb₃β)
  have hx12 : x₁ 1 ≠ x₂ 1 := by
    intro h
    have hgeq : g₁ 1 = g₂ 1 := by
      by_contra hne
      exact hc _ (hE₁.path.mem 1 le_rfl hE₁.one_le) _ (hE₂.path.mem 1 le_rfl hE₂.one_le) hne
        ⟨x₁ 1, hJ₁.incident_left, by rw [h]; exact hJ₂.incident_left⟩
        (by rw [hE₁.first_colour hcl ⟨vα, hvα, hmα⟩, hE₂.first_colour hcl ⟨vα, hvα, hmα⟩])
    have hJ₁' := hJ₁
    rw [hgeq, h] at hJ₁'
    have hyy : y t₁ = y t₂ := hJ₁'.eq_right hJ₂
    have h0 : x₁ 0 = x₂ 0 := by rw [← hy₁, ← hy₂, hyy]
    exact h12 (hE₁.eq_end_of_eq_start hc hcl ⟨vα, hvα, hmα⟩ hE₂ h0)
  have hT'' := hT'.grow (hE₂.path.mem 1 le_rfl hE₂.one_le) (a := t₂) (l := t₃) (by omega)
    (by omega) (z := x₂ 1) (fun b hb h => by
      by_cases hb3 : b ≤ t₃
      · simp only [hb3, if_true] at h
        exact hx₂out (by rw [← h]; exact mem_vertsOf_self (by omega))
      · simp only [hb3, if_false] at h
        exact hx12 h)
    (by simp only [show t₂ ≤ t₃ by omega, if_true]; exact hJ₂)
    (by simp only [le_refl, if_true]; rw [hg₂]; exact hb₃β)
  -- a closure
  obtain ⟨y', f', p', hTc, hclc, hpp, hagree⟩ :=
    exists_closed_tt_aux (Fintype.card V) _ _ _ hT'' (by omega)
  have helc := (tashkinov hloop hdeg hno he hσ₂ hTc).elementary
  set X' := vertsOf y' p' with hX'
  have inX' : ∀ n ≤ t₃, y n ∈ X' := by
    intro n hn
    obtain ⟨h1, -⟩ := hagree n (by omega)
    rw [← show y' n = y n by
      rw [h1]; simp only [show n ≤ t₃ + 1 by omega, hn, if_true]]
    exact mem_vertsOf_self (by omega)
  have x₁inX' : x₁ 1 ∈ X' := by
    obtain ⟨h1, -⟩ := hagree (t₃ + 1) (by omega)
    rw [← show y' (t₃ + 1) = x₁ 1 by
      rw [h1]; simp only [le_refl, if_true, show ¬ (t₃ + 1 ≤ t₃) by omega, if_false]]
    exact mem_vertsOf_self (by omega)
  have hb₃X' : y t₃ ∈ X' := inX' t₃ le_rfl
  -- exits under σ₂ (as `γ`/`β` chain paths)
  have path₂ : ∀ {x : ℕ → V} {g : ℕ → ι} {m : ℕ}, IsExit ends s σ₁ γ β X x g m →
      IsChainPath ends s σ₂ γ β x g m ∧ MissAB ends s σ₂ γ β (x m) := fun hE =>
    ⟨hE.path.kempeSwap_same C₃, hE.last.kempeSwap hC₃⟩
  obtain ⟨hp₁, hl₁⟩ := path₂ hE₁'
  obtain ⟨hp₂, hl₂⟩ := path₂ hE₂'
  obtain ⟨hp₃, hl₃⟩ := path₂ hE₃'
  have hstart₁ : x₁ 0 ∈ X' := by rw [← hy₁]; exact inX' t₁ h13t.le
  have hstart₂ : x₂ 0 ∈ X' := by rw [← hy₂]; exact inX' t₂ h23t.le
  have hstart₃ : x₃ 0 ∈ X' := by rw [← hy₃]; exact hb₃X'
  -- an end in `X'` misses `γ`
  have endγ : ∀ {x : ℕ → V} {g : ℕ → ι} {m : ℕ}, IsExit ends s c α β X x g m →
      MissAB ends s σ₂ γ β (x m) → x m ∈ X' → Misses ends s σ₂ (x m) γ := by
    intro x g m hE hl hin
    rcases hl with h | h
    · exact h
    · exfalso
      have hne : x m ≠ y t₃ := fun h' => hE.out m hE.one_le le_rfl (h' ▸ hb₃X)
      exact helc _ hin _ hb₃X' hne β h hb₃β
  by_cases hA : x₁ m₁ ∈ X' ∨ x₂ m₂ ∈ X' ∨ x₃ m₃ ∈ X'
  · -- Case A: `γ` and `β` are missing in `X'`, so `X'` contains `P₁` and `P₃`
    have hγX' : ∃ v ∈ X', Misses ends s σ₂ v γ := by
      rcases hA with h | h | h
      · exact ⟨_, h, endγ hE₁ hl₁ h⟩
      · exact ⟨_, h, endγ hE₂ hl₂ h⟩
      · exact ⟨_, h, endγ hE₃ hl₃ h⟩
    obtain ⟨v, hv, hmv⟩ := hγX'
    have hCX' := hclc.kempeClosed hv hb₃X' hmv hb₃β
    have hin₁ : x₁ m₁ ∈ X' :=
      (hp₁.mem_iff_of_closed hCX' m₁ le_rfl).mpr hstart₁
    have hin₃ : x₃ m₃ ∈ X' :=
      (hp₃.mem_iff_of_closed hCX' m₃ le_rfl).mpr hstart₃
    exact helc _ hin₁ _ hin₃ h13 γ (endγ hE₁ hl₁ hin₁) (endγ hE₃ hl₃ hin₃)
  · -- Case B: three shorter exits of `X'`
    push_neg at hA
    obtain ⟨hA₁, hA₂, hA₃⟩ := hA
    obtain ⟨l₁, hl₁m, hl₁in, hl₁out⟩ := exists_last_in (m := m₁) hstart₁
    obtain ⟨l₂, hl₂m, hl₂in, hl₂out⟩ := exists_last_in (m := m₂) hstart₂
    obtain ⟨l₃, hl₃m, hl₃in, hl₃out⟩ := exists_last_in (m := m₃) hstart₃
    have hl₁1 : 1 ≤ l₁ := by
      by_contra h0
      exact hl₁out 1 (by omega) hE₁.one_le x₁inX'
    have hlt : ∀ {x : ℕ → V} {m l : ℕ}, x m ∉ X' → x l ∈ X' → l ≤ m → l < m := by
      intro x m l h1 h2 h3
      by_contra hge
      have hlm : l = m := by omega
      subst hlm
      exact h1 h2
    have mkExit : ∀ {x : ℕ → V} {g : ℕ → ι} {m l : ℕ}, IsChainPath ends s σ₂ γ β x g m →
        MissAB ends s σ₂ γ β (x m) → l < m → x l ∈ X' →
        (∀ n, l < n → n ≤ m → x n ∉ X') →
        IsExit ends s σ₂ β γ X' (fun n => x (l + n)) (fun n => g (l + n)) (m - l) := by
      intro x g m l hp hlast hlm hin hout
      refine ⟨by omega, (hp.shift hlm.le).symm, by simpa using hin,
        fun n h1 h2 => hout (l + n) (by omega) (by omega), ?_⟩
      show MissAB ends s σ₂ β γ (x (l + (m - l)))
      rw [show l + (m - l) = m by omega]
      exact hlast.symm
    have L₁ := mkExit hp₁ hl₁ (hlt hA₁ hl₁in hl₁m) hl₁in hl₁out
    have L₂ := mkExit hp₂ hl₂ (hlt hA₂ hl₂in hl₂m) hl₂in hl₂out
    have L₃ := mkExit hp₃ hl₃ (hlt hA₃ hl₃in hl₃m) hl₃in hl₃out
    have e₁ : x₁ (l₁ + (m₁ - l₁)) = x₁ m₁ := by rw [show l₁ + (m₁ - l₁) = m₁ by omega]
    have e₂ : x₂ (l₂ + (m₂ - l₂)) = x₂ m₂ := by rw [show l₂ + (m₂ - l₂) = m₂ by omega]
    have e₃ : x₃ (l₃ + (m₃ - l₃)) = x₃ m₃ := by rw [show l₃ + (m₃ - l₃) = m₃ by omega]
    exact IH _ (by omega : (m₁ - l₁) + (m₂ - l₂) + (m₃ - l₃) < N) σ₂ y' f' p' β γ _ _ _ _ _ _
      _ _ _ hσ₂ hTc hclc ⟨y t₃, hb₃X', hb₃β⟩ L₁ L₂ L₃
      (by simp only [e₁, e₂]; exact h12) (by simp only [e₁, e₃]; exact h13)
      (by simp only [e₂, e₃]; exact h23) le_rfl

/-- **No three exit paths** (Chen–Jing–Zang, Lemma 4.1): under `NoExt` and `k ≥ Δ + 1`, a closed
Tashkinov tree in which `α` is missing has no three `α`/`β` exit paths with distinct ends. -/
theorem no_three_exits (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) (N : ℕ) :
    ExitStmt ends s e k N := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro c y f p α β x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃ hc hT hcl hα hE₁ hE₂ hE₃ h12 h13 h23 hN
    obtain ⟨t₁, ht₁, hy₁⟩ := mem_vertsOf.mp hE₁.start
    obtain ⟨t₂, ht₂, hy₂⟩ := mem_vertsOf.mp hE₂.start
    obtain ⟨t₃, ht₃, hy₃⟩ := mem_vertsOf.mp hE₃.start
    have dist : ∀ {x x' : ℕ → V} {g g' : ℕ → ι} {m m' t t' : ℕ},
        IsExit ends s c α β (vertsOf y p) x g m → IsExit ends s c α β (vertsOf y p) x' g' m' →
        x m ≠ x' m' → y t = x 0 → y t' = x' 0 → t ≠ t' := by
      intro x x' g g' m m' t t' hE hE' hne ht ht' htt
      subst htt
      exact hne (hE.eq_end_of_eq_start hc hcl hα hE' (ht.symm.trans ht'))
    have d12 := dist hE₁ hE₂ h12 hy₁ hy₂
    have d13 := dist hE₁ hE₃ h13 hy₁ hy₃
    have d23 := dist hE₂ hE₃ h23 hy₂ hy₃
    by_cases c3 : t₁ < t₃ ∧ t₂ < t₃
    · exact exit_core hloop hdeg hno he IH hc hT hcl hα hE₁ hE₂ hE₃ h12 h13 h23 hN ht₁ ht₂ ht₃
        hy₁ hy₂ hy₃ c3.1 c3.2
    by_cases c1 : t₂ < t₁ ∧ t₃ < t₁
    · exact exit_core hloop hdeg hno he IH hc hT hcl hα hE₂ hE₃ hE₁ h23 h12.symm h13.symm
        (by omega) ht₂ ht₃ ht₁ hy₂ hy₃ hy₁ c1.1 c1.2
    · exact exit_core hloop hdeg hno he IH hc hT hcl hα hE₁ hE₃ hE₂ h13 h12 h23.symm
        (by omega) ht₁ ht₃ ht₂ hy₁ hy₃ hy₂ (by omega) (by omega)

end GoldbergSeymour

-- Source module GoldbergSeymour.ExitUnique
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# A closed Tashkinov tree has at most one exit path

Chen–Hao–Yu–Zang, Lemma 3.1 for `(0,0,0)`-trees: if `T` is a closed Tashkinov tree and `α` is
missing at a vertex `z` of `T`, then all `(T, c, α, β)`-exit paths have the same end.

From two exit paths with distinct ends we build a third one and contradict `no_three_exits`:
the `α`/`β`-chain of `z` has a second end `w` outside `T` (`exists_maxChainPath`,
`IsChainPath.end_missAB`); if `w` is not an end of the two given exits we are done, otherwise the
chain of the other end has a second end outside `T`, which gives the third exit. A chain contains
at most two vertices missing `α` or `β` (`not_three_missing_in_chain`).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}
  {c : ι → Fin k}

/-- The two ends of a chain path are connected in the `α`/`β`-subgraph. -/
theorem IsChainPath.reachable {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) :
    ∀ l ≤ m, (kempeGraph ends s c α β).Reachable (x 0) (x l) := by
  intro l
  induction l with
  | zero => intro _; exact SimpleGraph.Reachable.refl _
  | succ l ih =>
    intro hl
    have hJ := hP.joins (l + 1) (by omega) hl
    rw [Nat.add_sub_cancel] at hJ
    have hne : x l ≠ x (l + 1) := fun h => by
      have := hP.inj l (by omega) (l + 1) hl h; omega
    have hadj : (kempeGraph ends s c α β).Adj (x l) (x (l + 1)) :=
      ⟨hne, g (l + 1), hP.mem (l + 1) (by omega) hl, hP.col (l + 1) (by omega) hl, hJ.symm⟩
    exact (ih (by omega)).trans hadj.reachable

/-- A chain path has at most `|V| - 1` edges. -/
theorem IsChainPath.length_lt [Fintype V] {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) : m < Fintype.card V := by
  have h := card_le_univ ((range (m + 1)).image x)
  rw [card_image_of_injOn, card_range] at h
  · omega
  · intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    exact hP.inj a (by omega) b (by omega) hab

/-- A chain path from `z` that cannot be extended: every `α`/`β`-edge at its last vertex leads back
into the path. -/
theorem exists_maxChainPath [Fintype V] (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {α β : Fin k}
    {z : V} {i₀ : ι} (hi₀ : i₀ ∈ s) (hz : Incident ends i₀ z) (hcol₀ : c i₀ = α ∨ c i₀ = β) :
    ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), 1 ≤ m ∧ IsChainPath ends s c α β x g m ∧ x 0 = z ∧
      ∀ i ∈ s, (c i = α ∨ c i = β) → ∀ u, Joins ends i (x m) u → ∃ t ≤ m, x t = u := by
  let P : ℕ → Prop := fun m => ∃ (x : ℕ → V) (g : ℕ → ι), IsChainPath ends s c α β x g m ∧ x 0 = z
  -- a path of length one
  have hu : ∃ u, u ≠ z ∧ Joins ends i₀ u z := by
    unfold Incident at hz
    rcases hz with h | h
    · exact ⟨(ends i₀).2, fun h' => hloop i₀ (h.trans h'.symm), Or.inr ⟨h, rfl⟩⟩
    · exact ⟨(ends i₀).1, fun h' => hloop i₀ (h'.trans h.symm), Or.inl ⟨rfl, h⟩⟩
  obtain ⟨u, huz, hJu⟩ := hu
  have P1 : P 1 := by
    refine ⟨fun n => if n = 0 then z else u, fun _ => i₀, ⟨?_, fun _ _ _ => hi₀,
      fun _ _ _ => hcol₀, ?_⟩, by simp⟩
    · intro a ha b hb hab
      have ha' : a = 0 ∨ a = 1 := by omega
      have hb' : b = 0 ∨ b = 1 := by omega
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp_all
    · intro l h1 h2
      have : l = 1 := by omega
      subst this; simpa using hJu
  have hbound : ∀ m, P m → m < Fintype.card V := fun m ⟨x, g, hP, _⟩ => hP.length_lt
  let M := Nat.findGreatest P (Fintype.card V)
  have hM : P M := Nat.findGreatest_spec (P := P) (m := 1) (by have := hbound 1 P1; omega) P1
  have hM1 : 1 ≤ M := Nat.le_findGreatest (P := P) (by have := hbound 1 P1; omega) P1
  have hmax : ¬ P (M + 1) := by
    intro h
    have := hbound _ h
    exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self _) (by omega) h
  obtain ⟨x, g, hP, hx0⟩ := hM
  refine ⟨x, g, M, hM1, hP, hx0, fun i hi hcol u hJ => ?_⟩
  by_contra hnot
  push_neg at hnot
  apply hmax
  refine ⟨fun n => if n ≤ M then x n else u, fun n => if n ≤ M then g n else i, ⟨?_, ?_, ?_, ?_⟩,
    by simpa using hx0⟩
  · intro a ha b hb hab
    by_cases ham : a ≤ M <;> by_cases hbm : b ≤ M
    · simp only [ham, hbm, if_true] at hab; exact hP.inj a ham b hbm hab
    · simp only [ham, hbm, if_true, if_false] at hab; exact absurd hab (hnot a ham)
    · simp only [ham, hbm, if_true, if_false] at hab; exact absurd hab.symm (hnot b hbm)
    · omega
  · intro l h1 h2
    by_cases hl : l ≤ M
    · simp only [hl, if_true]; exact hP.mem l h1 hl
    · simp only [hl, if_false]; exact hi
  · intro l h1 h2
    by_cases hl : l ≤ M
    · simp only [hl, if_true]; exact hP.col l h1 hl
    · simp only [hl, if_false]; exact hcol
  · intro l h1 h2
    by_cases hl : l ≤ M
    · have : l - 1 ≤ M := by omega
      simp only [hl, this, if_true]; exact hP.joins l h1 hl
    · have hlM : l = M + 1 := by omega
      subst hlM
      simp only [show ¬ (M + 1 ≤ M) by omega, if_false, Nat.add_sub_cancel, le_refl, if_true]
      exact hJ.symm

/-- The last vertex of a non-extendable chain path from a vertex missing `α` or `β` also misses
`α` or `β`. -/
theorem IsChainPath.end_missAB (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {α β : Fin k} (hαβ : α ≠ β) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) (hm1 : 1 ≤ m) (h0 : MissAB ends s c α β (x 0))
    (hmax : ∀ i ∈ s, (c i = α ∨ c i = β) → ∀ u, Joins ends i (x m) u → ∃ t ≤ m, x t = u) :
    MissAB ends s c α β (x m) := by
  by_contra hno
  have hother : ∃ ν, (ν = α ∨ ν = β) ∧ ν ≠ c (g m) ∧ ¬ Misses ends s c (x m) ν := by
    rcases hP.col m (by omega) le_rfl with h | h
    · exact ⟨β, Or.inr rfl, by rw [h]; exact hαβ.symm, fun hm => hno (Or.inr hm)⟩
    · exact ⟨α, Or.inl rfl, by rw [h]; exact hαβ, fun hm => hno (Or.inl hm)⟩
  obtain ⟨ν, hν, hνμ, hνp⟩ := hother
  unfold Misses at hνp
  push_neg at hνp
  obtain ⟨i, hi, hix, hci⟩ := hνp
  -- the other end of `i`
  have hu : ∃ u, u ≠ x m ∧ Joins ends i (x m) u := by
    unfold Incident at hix
    rcases hix with h | h
    · exact ⟨(ends i).2, fun h' => hloop i (h.trans h'.symm), Or.inl ⟨h, rfl⟩⟩
    · exact ⟨(ends i).1, fun h' => hloop i (h'.trans h.symm), Or.inr ⟨rfl, h⟩⟩
  obtain ⟨u, hum, hJi⟩ := hu
  obtain ⟨t, htm, hxt⟩ := hmax i hi (by rw [hci]; exact hν) u hJi
  subst hxt
  have htm' : t < m := by
    by_contra hge
    have htm2 : t = m := by omega
    subst htm2
    exact hum rfl
  have hJt : Joins ends i (x t) (x m) := hJi.symm
  have hcolI : c i = α ∨ c i = β := by rw [hci]; exact hν
  -- the path edge `g (t + 1)` at `x t`
  have hJ1 := hP.joins (t + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hJ1
  have hne1 : i ≠ g (t + 1) := by
    intro heq
    by_cases ht1 : t + 1 = m
    · subst ht1; rw [heq] at hci; exact hνμ hci.symm
    · rw [heq] at hJt
      have := hJt.eq_right hJ1.symm
      have := hP.inj m le_rfl (t + 1) (by omega) this
      omega
  have hp1 : c i ≠ c (g (t + 1)) := hc i hi _ (hP.mem (t + 1) (by omega) (by omega)) hne1
    ⟨x t, hJt.incident_left, hJ1.incident_right⟩
  by_cases ht0 : t = 0
  · subst ht0
    rcases h0 with h | h
    · exact three_in_two hcolI (hP.col 1 le_rfl hm1) (Or.inl rfl) hp1 (h i hi hJt.incident_left)
        (h _ (hP.mem 1 le_rfl hm1) (by simpa using hJ1.incident_right))
    · exact three_in_two hcolI (hP.col 1 le_rfl hm1) (Or.inr rfl) hp1 (h i hi hJt.incident_left)
        (h _ (hP.mem 1 le_rfl hm1) (by simpa using hJ1.incident_right))
  · have hJ0 := hP.joins t (by omega) (by omega)
    have hne0 : i ≠ g t := by
      intro heq
      rw [heq] at hJt
      have := hJt.eq_right hJ0
      have := hP.inj m le_rfl (t - 1) (by omega) this
      omega
    have hp0 : c i ≠ c (g t) := hc i hi _ (hP.mem t (by omega) (by omega)) hne0
      ⟨x t, hJt.incident_left, hJ0.incident_left⟩
    exact three_in_two hcolI (hP.col t (by omega) (by omega))
      (hP.col (t + 1) (by omega) (by omega)) hp0 hp1 (hP.col_ne_succ hc (by omega) (by omega))

variable [Fintype V] [Fintype ι]

/-- An end of a chain path is an end of a non-extendable chain path, whose other end misses `α`
or `β` (the chain of a vertex missing a colour has a second end). -/
theorem exists_other_end (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {α β : Fin k} (hαβ : α ≠ β) {z : V} (hz : MissAB ends s c α β z) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hiz : Incident ends i₀ z) (hcol₀ : c i₀ = α ∨ c i₀ = β) :
    ∃ w, w ≠ z ∧ MissAB ends s c α β w ∧ (kempeGraph ends s c α β).Reachable z w := by
  obtain ⟨x, g, m, hm1, hP, hx0, hmax⟩ := exists_maxChainPath hloop hi₀ hiz hcol₀
  refine ⟨x m, fun h => ?_, hP.end_missAB hc hloop hαβ hm1 (hx0 ▸ hz) hmax, ?_⟩
  · have := hP.inj m le_rfl 0 (Nat.zero_le _) (h.trans hx0.symm)
    omega
  · have := hP.reachable m le_rfl
    rwa [hx0] at this

/-- An exit path from a reachable chain end outside `X`. -/
theorem exists_exit_of_reachable {α β : Fin k} {X : Finset V} {w v : V}
    (hr : (kempeGraph ends s c α β).Reachable w v) (hv : v ∈ X) (hw : w ∉ X)
    (hwm : MissAB ends s c α β w) :
    ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), IsExit ends s c α β X x g m ∧ x m = w := by
  obtain ⟨W⟩ := hr
  obtain ⟨x, g, m, hm1, hP, hx0, hxm, hout⟩ := exists_chainPath {u | u ∈ X} W hv hw
  exact ⟨x, g, m, ⟨hm1, hP, hx0, hout, by rw [hxm]; exact hwm⟩, hxm⟩

/-- **At most one exit path** (Chen–Hao–Yu–Zang, Lemma 3.1 for `(0,0,0)`-trees): all exit paths
of a closed Tashkinov tree, for a colour `α` missing in it, have the same end. -/
theorem exit_unique (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) {y : ℕ → V} {f : ℕ → ι} {p : ℕ} {α β : Fin k}
    (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p) (hcl : Closed ends s c (vertsOf y p))
    {z : V} (hz : z ∈ vertsOf y p) (hzα : Misses ends s c z α)
    {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ}
    (hE₁ : IsExit ends s c α β (vertsOf y p) x₁ g₁ m₁)
    (hE₂ : IsExit ends s c α β (vertsOf y p) x₂ g₂ m₂) : x₁ m₁ = x₂ m₂ := by
  by_contra h12
  set X := vertsOf y p with hXdef
  have hel := (tashkinov hloop hdeg hno he hc hT).elementary
  have hα : ∃ v ∈ X, Misses ends s c v α := ⟨z, hz, hzα⟩
  have hb₁ := hE₁.first_colour hcl hα
  have hβX : ∀ v ∈ X, ¬ Misses ends s c v β := by
    intro v hv hm
    have hJ := hE₁.path.joins 1 le_rfl hE₁.one_le
    have hb : IsBoundary ends X (g₁ 1) := by
      have h1 : x₁ 1 ∉ X := hE₁.out 1 le_rfl hE₁.one_le
      unfold IsBoundary
      rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · right; rw [e1, e2]; exact ⟨h1, hE₁.start⟩
      · left; rw [e1, e2]; exact ⟨hE₁.start, h1⟩
    exact hcl _ (hE₁.path.mem 1 le_rfl hE₁.one_le) hb v hv (by rw [hb₁]; exact hm)
  have hαβ : α ≠ β := fun h => hβX z hz (h ▸ hzα)
  -- a vertex of `X` missing `α` or `β` is `z`
  have inX : ∀ v ∈ X, MissAB ends s c α β v → v = z := by
    intro v hv hm
    rcases hm with h | h
    · by_contra hvz; exact hel v hv z hz hvz α h hzα
    · exact absurd h (hβX v hv)
  -- the ends of exits lie outside `X` and miss `α` or `β`
  have endOut : ∀ {x : ℕ → V} {g : ℕ → ι} {m : ℕ}, IsExit ends s c α β X x g m → x m ∉ X :=
    fun hE => hE.out _ hE.one_le le_rfl
  -- the β-edge at `z`
  have hzβ : ∃ i ∈ s, Incident ends i z ∧ c i = β := by
    have := hβX z hz
    unfold Misses at this
    push_neg at this
    obtain ⟨i, hi, hiz, hci⟩ := this
    exact ⟨i, hi, hiz, hci⟩
  obtain ⟨i₀, hi₀, hiz₀, hci₀⟩ := hzβ
  obtain ⟨w, hwz, hwm, hzw⟩ := exists_other_end hc hloop hαβ (Or.inl hzα) hi₀ hiz₀ (Or.inr hci₀)
  have hwX : w ∉ X := fun h => hwz (inX w h hwm)
  obtain ⟨x₀, g₀, m₀, hE₀, hx₀⟩ := exists_exit_of_reachable hzw.symm hz hwX hwm
  -- the key step: an exit end in the chain of `z` and another exit end give a contradiction
  have key : ∀ {x x' : ℕ → V} {g g' : ℕ → ι} {m m' : ℕ}, IsExit ends s c α β X x g m →
      IsExit ends s c α β X x' g' m' → x m ≠ x' m' →
      (kempeGraph ends s c α β).Reachable z (x m) → False := by
    intro x x' g g' m m' hE hE' hne hreach
    have ha : x m ∉ X := endOut hE
    have ha' : x' m' ∉ X := endOut hE'
    have hza : z ≠ x m := fun h => ha (h ▸ hz)
    have hza' : z ≠ x' m' := fun h => ha' (h ▸ hz)
    -- the chain of `x' m'` has a second end `w₂`
    have hJl := hE'.path.joins m' hE'.one_le le_rfl
    obtain ⟨w₂, hw₂, hw₂m, hr₂⟩ := exists_other_end hc hloop hαβ hE'.last
      (hE'.path.mem m' hE'.one_le le_rfl) hJl.incident_left (hE'.path.col m' hE'.one_le le_rfl)
    have three : (kempeGraph ends s c α β).Reachable z (x' m') → False := fun h =>
      not_three_missing_in_chain hc hza hza' hne (Or.inl hzα) hE.last hE'.last hreach h
    by_cases hw₂X : w₂ ∈ X
    · have := inX w₂ hw₂X hw₂m
      subst this
      exact three hr₂.symm
    · by_cases hw₂a : w₂ = x m
      · subst hw₂a
        exact three (hreach.trans hr₂.symm)
      · have hr : (kempeGraph ends s c α β).Reachable w₂ (x' 0) :=
          hr₂.symm.trans (hE'.path.reachable m' le_rfl).symm
        obtain ⟨x₃, g₃, m₃, hE₃, hx₃⟩ := exists_exit_of_reachable hr hE'.start hw₂X hw₂m
        exact no_three_exits hloop hdeg hno he _ c y f p α β _ _ _ _ _ _ _ _ _ hc hT hcl hα
          hE₃ hE hE' (by rw [hx₃]; exact hw₂a) (by rw [hx₃]; exact hw₂) hne le_rfl
  by_cases hw1 : w = x₁ m₁
  · exact key hE₁ hE₂ h12 (hw1 ▸ hzw)
  by_cases hw2 : w = x₂ m₂
  · exact key hE₂ hE₁ (Ne.symm h12) (hw2 ▸ hzw)
  exact no_three_exits hloop hdeg hno he _ c y f p α β _ _ _ _ _ _ _ _ _ hc hT hcl hα
    hE₀ hE₁ hE₂ (by rw [hx₀]; exact hw1) (by rw [hx₀]; exact hw2) h12 le_rfl

end GoldbergSeymour

-- Source module GoldbergSeymour.TashOrder
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Maximal Tashkinov trees using two colours

Let `T` be a Tashkinov tree of maximum order `p` (over all colourings of `s`, for the fixed
uncoloured edge `e`). Then:

* `closed_of_max`: `V(T)` is closed.
* `chain_contains_defective` (Scheide, Theorem 3.8(a)): if `γ` is missing at a vertex `u` of `T`
  and unused on `T`, and `δ` is a colour on a boundary edge, then every boundary edge of colour
  `δ` meets the `γ`/`δ`-chain of `u`; otherwise a Kempe change on that chain lets `T` grow.
* `no_two_colour_max_tree` (a form of Scheide, Lemma 3.13): if all coloured edges of `T` have
  colours `a` or `b`, with `a` missing at `y 0` and `b` missing at `y 1`, we get a contradiction
  (under `NoExt`, `k ≥ Δ + 1` and `ρ ≤ k`). Indeed some colour `δ` is on two boundary edges
  (density lemma); the `γ`/`δ`-chain of `y 0` for a free colour `γ` contains them; its last vertex
  `v₀` in `T` misses a free colour `γ₂`; swapping `γ`, `γ₂` outside `T` makes the part of the
  chain after `v₀` a whole `γ₂`/`δ`-chain, with only one boundary edge.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}
  {c : ι → Fin k}

/-- A Kempe-closed set containing `z` contains everything reachable from `z`. -/
theorem KempeClosed.mem_of_reachable {α β : Fin k} {T : Set V} (hT : KempeClosed ends s c α β T)
    {z w : V} (hz : z ∈ T) (hr : (kempeGraph ends s c α β).Reachable z w) : w ∈ T := by
  obtain ⟨W⟩ := hr
  revert hz
  induction W with
  | nil => exact id
  | cons h _ ih =>
    intro hz
    apply ih
    obtain ⟨-, i, hi, hcol, hJ⟩ := h
    have h3 := hT i hi hcol
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2] at h3; exact h3.mp hz
    · rw [e1, e2] at h3; exact h3.mpr hz

/-- An end of the uncoloured edge misses a colour other than any given one. -/
theorem exists_misses_ne [Fintype ι] (hdeg : ∀ v, degree ends v + 1 ≤ k) (he : e ∉ s)
    (c : ι → Fin k) {x : V} (hx : Incident ends e x) (a : Fin k) :
    ∃ γ, Misses ends s c x γ ∧ γ ≠ a := by
  have h := card_misses_ge_of_incident (Δ := k - 1) (fun v => by have := hdeg v; omega) he c hx
  have hk : 1 ≤ k := by have := hdeg x; omega
  have h2 : 1 < (univ.filter (Misses ends s c x)).card := by omega
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hne⟩ := one_lt_card.mp h2
  by_cases h1 : γ₁ = a
  · exact ⟨γ₂, (mem_filter.mp hγ₂).2, fun h => hne (h1.trans h.symm)⟩
  · exact ⟨γ₁, (mem_filter.mp hγ₁).2, h1⟩

/-- A boundary edge whose colour is missing at a tree vertex lets the tree grow. -/
theorem IsTT.grow_boundary {y : ℕ → V} {f : ℕ → ι} {p : ℕ} (hT : IsTT ends s c e y f p)
    {i : ι} (hi : i ∈ s) (hb : IsBoundary ends (vertsOf y p) i) {l : ℕ} (hl : l ≤ p)
    (hm : Misses ends s c (y l) (c i)) :
    ∃ (y' : ℕ → V) (f' : ℕ → ι), IsTT ends s c e y' f' (p + 1) := by
  have key : ∃ z, (∀ b ≤ p, y b ≠ z) ∧ ∃ a ≤ p, Joins ends i z (y a) := by
    unfold IsBoundary at hb
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨a, ha, hya⟩ := mem_vertsOf.mp h1
      refine ⟨(ends i).2, fun b hb' h => h2 (mem_vertsOf.mpr ⟨b, hb', h⟩), a, ha, ?_⟩
      exact Or.inr ⟨hya.symm, rfl⟩
    · obtain ⟨a, ha, hya⟩ := mem_vertsOf.mp h2
      refine ⟨(ends i).1, fun b hb' h => h1 (mem_vertsOf.mpr ⟨b, hb', h⟩), a, ha, ?_⟩
      exact Or.inl ⟨rfl, hya.symm⟩
  obtain ⟨z, hz, a, ha, hJ⟩ := key
  exact ⟨_, _, hT.grow hi ha hl hz hJ hm⟩

/-- `M` bounds the length of every Tashkinov tree for `e`, over all proper colourings of `s`. -/
def MaxOrder (ends : ι → V × V) (s : Finset ι) (e : ι) (k : ℕ) (M : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (y : ℕ → V) (f : ℕ → ι) (p : ℕ), ProperOn ends s c → IsTT ends s c e y f p →
    p ≤ M

/-- A tree of maximum length is closed. -/
theorem closed_of_max {y : ℕ → V} {f : ℕ → ι} {p : ℕ} (hmax : MaxOrder ends s e k p)
    (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p) : Closed ends s c (vertsOf y p) := by
  intro i hi hb x hx hm
  obtain ⟨l, hl, rfl⟩ := mem_vertsOf.mp hx
  obtain ⟨y', f', hT'⟩ := hT.grow_boundary hi hb hl hm
  have := hmax c y' f' (p + 1) hc hT'
  omega

/-- **Scheide, Theorem 3.8(a).** In a tree of maximum length, a boundary edge of colour `δ` meets
the `γ`/`δ`-chain of a tree vertex missing a colour `γ` unused on the tree. -/
theorem chain_contains_defective (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {y : ℕ → V}
    {f : ℕ → ι} {p : ℕ} (hmax : MaxOrder ends s e k p) (hc : ProperOn ends s c)
    (hT : IsTT ends s c e y f p) {l : ℕ} (hl : l ≤ p) {γ δ : Fin k}
    (hγ : Misses ends s c (y l) γ) (hγun : ∀ j, 2 ≤ j → j ≤ p → c (f j) ≠ γ)
    (hδX : ∀ v ∈ vertsOf y p, ¬ Misses ends s c v δ) {i : ι} (hi : i ∈ s)
    (hb : IsBoundary ends (vertsOf y p) i) (hiδ : c i = δ) :
    (ends i).1 ∈ chain ends s c γ δ (y l) := by
  by_contra hnot
  have hC := chain_closed hloop s c γ δ (y l)
  have hδun : ∀ j, 2 ≤ j → j ≤ p → c (f j) ≠ δ := by
    intro j h2 hj h
    obtain ⟨r, hr, hm⟩ := hT.col j h2 hj
    exact hδX _ (mem_vertsOf.mpr ⟨r, by omega, rfl⟩) (by rw [← h]; exact hm)
  have hT' := hT.kempeSwap_of_unused hC (fun j h2 hj => ⟨hγun j h2 hj, hδun j h2 hj⟩)
  have hc' := hc.kempeSwap hC
  have hci : kempeSwap ends c γ δ (chain ends s c γ δ (y l)) i = δ := by
    rw [kempeSwap_of_first_notMem hnot]; exact hiδ
  have hm : Misses ends s (kempeSwap ends c γ δ (chain ends s c γ δ (y l))) (y l)
      (kempeSwap ends c γ δ (chain ends s c γ δ (y l)) i) := by
    rw [hci, misses_kempeSwap_of_mem_iff hC (mem_chain_self s c γ δ (y l)),
      Equiv.swap_apply_right]
    exact hγ
  obtain ⟨y', f', hT''⟩ := hT'.grow_boundary hi hb hl hm
  have := hmax _ y' f' (p + 1) hc' hT''
  omega

/-- A boundary edge with both ends on a chain path whose vertices after the first lie outside
`X` is incident with the first vertex. -/
theorem incident_start_of_boundary {X : Finset V} {x : ℕ → V} {m : ℕ} {i : ι}
    (hb : IsBoundary ends X i) (h1 : (ends i).1 ∈ pathSet x m) (h2 : (ends i).2 ∈ pathSet x m)
    (hout : ∀ n, 1 ≤ n → n ≤ m → x n ∉ X) : Incident ends i (x 0) := by
  rcases hb with ⟨hX, -⟩ | ⟨-, hX⟩
  · obtain ⟨n, hn, hxn⟩ := mem_pathSet.mp h1
    have h0 : n = 0 := by
      by_contra h0
      exact hout n (by omega) hn (by rw [hxn]; exact hX)
    subst h0
    exact Or.inl hxn.symm
  · obtain ⟨n, hn, hxn⟩ := mem_pathSet.mp h2
    have h0 : n = 0 := by
      by_contra h0
      exact hout n (by omega) hn (by rw [hxn]; exact hX)
    subst h0
    exact Or.inr hxn.symm

variable [Fintype V] [Fintype ι]

/-- **A maximal tree cannot use only two colours missing at the ends of `e`** (a form of Scheide,
Lemma 3.13). -/
theorem no_two_colour_max_tree (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hρ : DensityLe ends k) (hno : NoExt ends s e k)
    (he : e ∉ s) {y : ℕ → V} {f : ℕ → ι} {p : ℕ} (hc : ProperOn ends s c)
    (hT : IsTT ends s c e y f p) (hmax : MaxOrder ends s e k p) {a b : Fin k}
    (ha : Misses ends s c (y 0) a) (hb : Misses ends s c (y 1) b)
    (hused : ∀ j, 2 ≤ j → j ≤ p → c (f j) = a ∨ c (f j) = b) : False := by
  have hcl : Closed ends s c (vertsOf y p) := closed_of_max hmax hc hT
  have hel : Elementary ends s c (vertsOf y p) :=
    (tashkinov hloop hdeg hno he hc hT).elementary
  have hy0 : y 0 ∈ vertsOf y p := mem_vertsOf_self (Nat.zero_le _)
  have hy1 : y 1 ∈ vertsOf y p := mem_vertsOf_self hT.one_le
  have h01 : y 0 ≠ y 1 := fun h => by
    have := hT.inj 0 (Nat.zero_le _) 1 hT.one_le h
    omega
  -- a colour on two boundary edges
  have hdef : ∃ δ, 1 < (s.filter fun i => IsBoundary ends (vertsOf y p) i ∧ c i = δ).card := by
    by_contra hno2
    push Not at hno2
    have heX : (ends e).1 ∈ vertsOf y p ∧ (ends e).2 ∈ vertsOf y p := by
      rcases hT.first_joins with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact ⟨h0 ▸ hy0, h1 ▸ hy1⟩
      · exact ⟨h0 ▸ hy1, h1 ▸ hy0⟩
    obtain ⟨β₀, hβ₀⟩ := exists_misses hdeg s c (ends e).1
    exact not_elementary_stronglyClosed hloop hρ hc he heX hβ₀ hel ⟨hcl, hno2⟩
  obtain ⟨δ, hδ⟩ := hdef
  obtain ⟨i₁, hi₁, i₂, hi₂, h12⟩ := one_lt_card.mp hδ
  simp only [mem_filter] at hi₁ hi₂
  obtain ⟨hi₁s, hb₁, hc₁⟩ := hi₁
  obtain ⟨hi₂s, hb₂, hc₂⟩ := hi₂
  have hδX : ∀ v ∈ vertsOf y p, ¬ Misses ends s c v δ := fun v hv hm =>
    hcl i₁ hi₁s hb₁ v hv (by rw [hc₁]; exact hm)
  -- a free colour at `y 0`
  obtain ⟨γ, hγ, hγa⟩ := exists_misses_ne hdeg he c hT.first_joins.incident_left a
  have hγb : γ ≠ b := fun h => hel _ hy0 _ hy1 h01 γ hγ (by rw [h]; exact hb)
  have hγδ : γ ≠ δ := fun h => hδX _ hy0 (by rw [← h]; exact hγ)
  have hγun : ∀ j, 2 ≤ j → j ≤ p → c (f j) ≠ γ := by
    intro j h2 hj h
    rcases hused j h2 hj with h' | h'
    · exact hγa (h.symm.trans h')
    · exact hγb (h.symm.trans h')
  -- the `γ`/`δ`-chain of `y 0` as a path
  have hδ0 : ∃ i₀ ∈ s, Incident ends i₀ (y 0) ∧ c i₀ = δ := by
    have := hδX _ hy0
    unfold Misses at this
    push Not at this
    exact this
  obtain ⟨i₀, hi₀, hinc, hcol⟩ := hδ0
  obtain ⟨x, g, m, hm1, hP, hx0, hmaxP⟩ :=
    exists_maxChainPath (α := γ) (β := δ) hloop hi₀ hinc (Or.inr hcol)
  have hstart : MissAB ends s c γ δ (x 0) := by rw [hx0]; exact Or.inl hγ
  have hend := hP.end_missAB hc hloop hγδ hm1 hstart hmaxP
  have hxm : x m ∉ vertsOf y p := by
    intro hin
    rcases hend with h | h
    · have hxy : x m = y 0 := by
        by_contra hne
        exact hel _ hin _ hy0 hne γ h hγ
      have := hP.inj m le_rfl 0 (Nat.zero_le _) (hxy.trans hx0.symm)
      omega
    · exact hδX _ hin h
  have hPC := hP.kempeClosed hc hm1 hstart hend
  have hx0P : y 0 ∈ pathSet x m := mem_pathSet.mpr ⟨0, Nat.zero_le _, hx0⟩
  have onPath : ∀ i ∈ s, IsBoundary ends (vertsOf y p) i → c i = δ →
      (ends i).1 ∈ pathSet x m ∧ (ends i).2 ∈ pathSet x m := by
    intro i hi hbi hci
    have h1 := KempeClosed.mem_of_reachable hPC hx0P
      (chain_contains_defective hloop hmax hc hT (Nat.zero_le _) hγ hγun hδX hi hbi hci)
    exact ⟨h1, (hPC i hi (Or.inr hci)).mp h1⟩
  obtain ⟨l, hlm, hlX, hlout⟩ := exists_last_in (x := x) (m := m) (X := vertsOf y p)
    (by rw [hx0]; exact hy0)
  by_cases hl0 : l = 0
  · -- the chain leaves `T` for good at `y 0`
    subst hl0
    have hout : ∀ n, 1 ≤ n → n ≤ m → x n ∉ vertsOf y p := fun n h1 h2 => hlout n (by omega) h2
    obtain ⟨p₁, q₁⟩ := onPath i₁ hi₁s hb₁ hc₁
    obtain ⟨p₂, q₂⟩ := onPath i₂ hi₂s hb₂ hc₂
    exact hc i₁ hi₁s i₂ hi₂s h12 ⟨x 0, incident_start_of_boundary hb₁ p₁ q₁ hout,
      incident_start_of_boundary hb₂ p₂ q₂ hout⟩ (hc₁.trans hc₂.symm)
  -- the last tree vertex `x l` of the chain misses a free colour `γ₂`
  have hlm' : l < m := by
    rcases Nat.lt_or_ge l m with h | h
    · exact h
    · exfalso; exact hxm (by rw [show m = l by omega]; exact hlX)
  have hne0 : y 0 ≠ x l := fun h => by
    have := hP.inj l hlm 0 (Nat.zero_le _) (h.symm.trans hx0.symm)
    omega
  have hfree : ∃ γ₂, Misses ends s c (x l) γ₂ ∧ γ₂ ≠ a ∧ γ₂ ≠ b := by
    by_cases hv1 : x l = y 1
    · obtain ⟨γ₂, h1, h2⟩ := exists_misses_ne hdeg he c hT.first_joins.incident_right b
      exact ⟨γ₂, by rw [hv1]; exact h1,
        fun h => hel _ hy0 _ hy1 h01 a ha (by rw [← h]; exact h1), h2⟩
    · obtain ⟨γ₂, h1⟩ := exists_misses hdeg s c (x l)
      exact ⟨γ₂, h1, fun h => hel _ hy0 _ hlX hne0 a ha (by rw [← h]; exact h1),
        fun h => hel _ hy1 _ hlX (Ne.symm hv1) b hb (by rw [← h]; exact h1)⟩
  obtain ⟨γ₂, hγ₂, hγ₂a, hγ₂b⟩ := hfree
  have hγ₂γ : γ₂ ≠ γ := fun h => hel _ hlX _ hy0 (Ne.symm hne0) γ₂ hγ₂ (by rw [h]; exact hγ)
  have hγ₂δ : γ₂ ≠ δ := fun h => hδX _ hlX (by rw [← h]; exact hγ₂)
  -- swap `γ`, `γ₂` outside `T`
  have hC₁ : KempeClosed ends s c γ γ₂ {w | w ∉ vertsOf y p} :=
    hcl.kempeClosed_compl hy0 hlX hγ hγ₂
  have hc1 := hc.kempeSwap hC₁
  have fixX : ∀ i, (ends i).1 ∈ vertsOf y p →
      kempeSwap ends c γ γ₂ {w | w ∉ vertsOf y p} i = c i := fun i h =>
    kempeSwap_of_first_notMem (by simpa using h)
  have missX : ∀ v ∈ vertsOf y p, ∀ μ,
      Misses ends s (kempeSwap ends c γ γ₂ {w | w ∉ vertsOf y p}) v μ ↔
        Misses ends s c v μ := fun v hv μ =>
    misses_kempeSwap_of_notMem_iff hC₁ (by simpa using hv) μ
  have treeFirst : ∀ j, 2 ≤ j → j ≤ p → (ends (f j)).1 ∈ vertsOf y p := by
    intro j h2 hj
    obtain ⟨r, hr, hJ⟩ := hT.joins j h2 hj
    rcases hJ with ⟨e1, _⟩ | ⟨e1, _⟩
    · rw [e1]; exact mem_vertsOf_self hj
    · rw [e1]; exact mem_vertsOf_self (by omega)
  have hT1 : IsTT ends s (kempeSwap ends c γ γ₂ {w | w ∉ vertsOf y p}) e y f p :=
    hT.recolour (fun j h2 hj => by
      obtain ⟨r, hr, hm⟩ := hT.col j h2 hj
      exact ⟨r, hr, by
        rw [fixX _ (treeFirst j h2 hj), missX _ (mem_vertsOf_self (by omega))]; exact hm⟩)
  obtain ⟨r, hr, hyr⟩ := mem_vertsOf.mp hlX
  have hδX1 : ∀ v ∈ vertsOf y p,
      ¬ Misses ends s (kempeSwap ends c γ γ₂ {w | w ∉ vertsOf y p}) v δ := fun v hv hm =>
    hδX v hv ((missX v hv δ).mp hm)
  have hcδ : ∀ {i}, c i = δ → kempeSwap ends c γ γ₂ {w | w ∉ vertsOf y p} i = δ := by
    intro i h
    rw [kempeSwap_eq_of_ne (by rw [h]; exact hγδ.symm) (by rw [h]; exact hγ₂δ.symm), h]
  -- the shifted chain is a whole `γ₂`/`δ`-chain under the new colouring
  have hs := hP.shift hlm
  have hP1 : IsChainPath ends s (kempeSwap ends c γ γ₂ {w | w ∉ vertsOf y p}) γ₂ δ
      (fun n => x (l + n)) (fun n => g (l + n)) (m - l) := by
    refine ⟨hs.inj, hs.mem, fun n h1 h2 => ?_, hs.joins⟩
    have hj1 : 1 ≤ l + n := by omega
    have hj2 : l + n ≤ m := by omega
    have hcolj := hP.col (l + n) hj1 hj2
    by_cases hfirst : (ends (g (l + n))).1 ∈ vertsOf y p
    · -- the boundary edge leaving `T`: colour `δ`
      have hJ := hP.joins (l + n) hj1 hj2
      have hout : x (l + n) ∉ vertsOf y p := hlout (l + n) (by omega) hj2
      have hn1 : n = 1 := by
        rcases hJ with ⟨e1, _⟩ | ⟨e1, e2⟩
        · exact absurd (e1 ▸ hfirst) hout
        · by_contra hn
          exact hlout (l + n - 1) (by omega) (by omega) (e1 ▸ hfirst)
      subst hn1
      have hbd : IsBoundary ends (vertsOf y p) (g (l + 1)) := by
        rcases hJ with ⟨e1, _⟩ | ⟨e1, e2⟩
        · exact absurd (e1 ▸ hfirst) hout
        · left; exact ⟨hfirst, by rw [e2]; exact hout⟩
      have hnγ : c (g (l + 1)) ≠ γ := fun h =>
        hcl _ (hP.mem (l + 1) hj1 hj2) hbd (y 0) hy0 (by rw [h]; exact hγ)
      right
      rw [fixX _ hfirst]
      rcases hcolj with h | h
      · exact absurd h hnγ
      · exact h
    · rcases hcolj with h | h
      · left
        rw [show kempeSwap ends c γ γ₂ {w | w ∉ vertsOf y p} (g (l + n)) = _ from
          kempeSwap_mem_or (Or.inl h), if_pos (show (ends (g (l + n))).1 ∈
            {w | w ∉ vertsOf y p} from hfirst), h, Equiv.swap_apply_left]
      · right
        exact hcδ h
  have hstart1 : MissAB ends s (kempeSwap ends c γ γ₂ {w | w ∉ vertsOf y p}) γ₂ δ (x (l + 0)) := by
    left; rw [Nat.add_zero, missX _ hlX]; exact hγ₂
  have hend1 : MissAB ends s (kempeSwap ends c γ γ₂ {w | w ∉ vertsOf y p}) γ₂ δ
      (x (l + (m - l))) := by
    rw [show l + (m - l) = m by omega]
    have hxm' : x m ∈ {w | w ∉ vertsOf y p} := hxm
    unfold MissAB
    rw [misses_kempeSwap_of_mem_iff hC₁ hxm', misses_kempeSwap_of_mem_iff hC₁ hxm',
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hγδ.symm hγ₂δ.symm]
    exact hend
  have hPC1 := hP1.kempeClosed hc1 (by omega) hstart1 hend1
  have hstartP : y r ∈ pathSet (fun n => x (l + n)) (m - l) :=
    mem_pathSet.mpr ⟨0, Nat.zero_le _, by rw [Nat.add_zero, hyr]⟩
  have onPath1 : ∀ i ∈ s, IsBoundary ends (vertsOf y p) i → c i = δ →
      Incident ends i (x (l + 0)) := by
    intro i hi hbi hci
    have h1 := KempeClosed.mem_of_reachable hPC1 hstartP
      (chain_contains_defective hloop hmax hc1 hT1 hr (by rw [hyr]; exact (missX _ hlX γ₂).mpr hγ₂)
        (fun j h2 hj h => by
          rw [fixX _ (treeFirst j h2 hj)] at h
          rcases hused j h2 hj with h' | h'
          · exact hγ₂a (h.symm.trans h')
          · exact hγ₂b (h.symm.trans h'))
        hδX1 hi hbi (hcδ hci))
    have h2 := (hPC1 i hi (Or.inr (hcδ hci))).mp h1
    exact incident_start_of_boundary hbi h1 h2 (fun n h1 h2 => hlout (l + n) (by omega) (by omega))
  exact hc1 i₁ hi₁s i₂ hi₂s h12 ⟨_, onPath1 i₁ hi₁s hb₁ hc₁, onPath1 i₂ hi₂s hb₂ hc₂⟩
    ((hcδ hc₁).trans (hcδ hc₂).symm)

end GoldbergSeymour

-- Source module GoldbergSeymour.TashOrderSmall
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Tashkinov trees with at least seven vertices

`exists_tt_ge_six`: under `NoExt`, `k ≥ Δ + 1` and `ρ ≤ k`, some edge `e'` of `insert e s` and
some proper colouring of the other edges admit a Tashkinov tree with at least seven vertices.
This is the fact "`|V(T0)| ≥ 7`" that Chen–Hao–Yu–Zang quote from Stiebitz–Scheide–Toft–Favrholdt
before their Lemma 3.5 (for Scheide's Tashkinov order: `t(G) ≥ 7`).

Proof: let `M` be the maximum tree length over all pairs `(e', c')`; a maximum tree is closed
and elementary, so `M + 1` is odd. `M = 2` and `M = 4` are excluded by producing a maximum tree
whose coloured edges use only a colour missing at `y 0` and one missing at `y 1`
(`no_two_colour_max_tree`). For `M = 4` the tree is found by following the `a`/`b`-matching from
`y 1`, or, when that chain is short, by a third colour `γ` on an edge leaving the trunk; when `γ`
is missing at the middle vertex of the trunk, the trunk cycle is recoloured so that another edge
becomes the uncoloured one (Scheide's rotation `(y0 → yj)`).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}
  {c : ι → Fin k}

/-! ### Small trees given by explicit paths -/

/-- Vertices of the path `v0, v1, v2, v3, v4`. -/
def path5V (v0 v1 v2 v3 v4 : V) : ℕ → V := fun n =>
  if n = 0 then v0 else if n = 1 then v1 else if n = 2 then v2 else if n = 3 then v3 else v4

/-- Edges of the path `e, j2, j3, j4`. -/
def path5E (e j2 j3 j4 : ι) : ℕ → ι := fun n =>
  if n ≤ 1 then e else if n = 2 then j2 else if n = 3 then j3 else j4

theorem isTT_path5 {v0 v1 v2 v3 v4 : V} {j2 j3 j4 : ι} {A B : Fin k}
    (hd : [v0, v1, v2, v3, v4].Nodup) (he : Joins ends e v0 v1)
    (h2 : j2 ∈ s) (h3 : j3 ∈ s) (h4 : j4 ∈ s)
    (J2 : Joins ends j2 v2 v1) (J3 : Joins ends j3 v3 v2) (J4 : Joins ends j4 v4 v3)
    (c2 : c j2 = A) (c3 : c j3 = B) (c4 : c j4 = A)
    (hA : Misses ends s c v0 A) (hB : Misses ends s c v1 B) :
    IsTT ends s c e (path5V v0 v1 v2 v3 v4) (path5E e j2 j3 j4) 4 where
  one_le := by norm_num
  inj a ha b hb h := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false, not_or, List.nodup_nil, and_true] at hd
    obtain ⟨⟨d01, d02, d03, d04⟩, ⟨d12, d13, d14⟩, ⟨d23, d24⟩, d34⟩ := hd
    interval_cases a <;> interval_cases b <;> simp [path5V] at h <;>
      first | rfl | (exfalso; tauto) | (exfalso; exact absurd h.symm (by tauto))
  first := by simp [path5E]
  first_joins := by simpa [path5V] using he
  mem j h2' hj := by
    interval_cases j <;> simp [path5E, h2, h3, h4]
  joins j h2' hj := by
    interval_cases j
    · exact ⟨1, by norm_num, by simpa [path5V, path5E] using J2⟩
    · exact ⟨2, by norm_num, by simpa [path5V, path5E] using J3⟩
    · exact ⟨3, by norm_num, by simpa [path5V, path5E] using J4⟩
  col j h2' hj := by
    interval_cases j
    · exact ⟨0, by norm_num, by simpa [path5V, path5E, c2] using hA⟩
    · exact ⟨1, by norm_num, by simpa [path5V, path5E, c3] using hB⟩
    · exact ⟨0, by norm_num, by simpa [path5V, path5E, c4] using hA⟩

theorem isTT_path3 {v0 v1 v2 : V} {j2 : ι} (hd : [v0, v1, v2].Nodup)
    (he : Joins ends e v0 v1) (h2 : j2 ∈ s) (J2 : Joins ends j2 v2 v1)
    (hA : Misses ends s c v0 (c j2)) :
    IsTT ends s c e (path5V v0 v1 v2 v2 v2) (path5E e j2 j2 j2) 2 where
  one_le := by norm_num
  inj a ha b hb h := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false, not_or, List.nodup_nil, and_true] at hd
    obtain ⟨⟨d01, d02⟩, d12⟩ := hd
    interval_cases a <;> interval_cases b <;> simp [path5V] at h <;>
      first | rfl | (exfalso; tauto) | (exfalso; exact absurd h.symm (by tauto))
  first := by simp [path5E]
  first_joins := by simpa [path5V] using he
  mem j h2' hj := by
    interval_cases j; simp [path5E, h2]
  joins j h2' hj := by
    interval_cases j
    exact ⟨1, by norm_num, by simpa [path5V, path5E] using J2⟩
  col j h2' hj := by
    interval_cases j
    exact ⟨0, by norm_num, by simpa [path5V, path5E] using hA⟩

/-! ### Matchings of colours missing in a closed set -/

/-- Two edges of the same colour at a vertex coincide. -/
theorem joins_eq_of_col (hc : ProperOn ends s c) {i i' : ι} (hi : i ∈ s) (hi' : i' ∈ s)
    (hcol : c i = c i') {v w w' : V} (hJ : Joins ends i v w) (hJ' : Joins ends i' v w') :
    i = i' ∧ w = w' := by
  by_cases h : i = i'
  · subst h; exact ⟨rfl, hJ.eq_right hJ'⟩
  · exact absurd hcol (hc i hi i' hi' h ⟨v, hJ.incident_left, hJ'.incident_left⟩)

/-- In a closed set where `a` is missing at `x0`, every vertex not missing `a` has an `a`-edge to
another vertex of the set, different from `x0`. -/
theorem exists_partner (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {X : Finset V}
    (hcl : Closed ends s c X) {a : Fin k} {x0 v : V} (hx0 : x0 ∈ X)
    (ha : Misses ends s c x0 a) (hv : v ∈ X) (hva : ¬ Misses ends s c v a) :
    ∃ i ∈ s, c i = a ∧ ∃ w ∈ X, Joins ends i v w ∧ w ≠ v ∧ w ≠ x0 := by
  unfold Misses at hva
  push Not at hva
  obtain ⟨i, hi, hiv, hca⟩ := hva
  have key : ∃ w, Joins ends i v w := by
    rcases hiv with h | h
    · exact ⟨(ends i).2, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨(ends i).1, Or.inr ⟨rfl, h⟩⟩
  obtain ⟨w, hJ⟩ := key
  have hwX : w ∈ X := by
    by_contra hw
    have hb : IsBoundary ends X i := by
      rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · left; exact ⟨e1 ▸ hv, e2 ▸ hw⟩
      · right; exact ⟨e1 ▸ hw, e2 ▸ hv⟩
    exact hcl i hi hb x0 hx0 (by rw [hca]; exact ha)
  refine ⟨i, hi, hca, w, hwX, hJ, fun h => ?_, fun h => ?_⟩
  · subst h
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> exact hloop i (e1.trans e2.symm)
  · subst h
    exact ha i hi hJ.incident_right hca

/-- The vertex set of a closed tree contains every tree for the same edge and colouring
(uniqueness of the closure). -/
theorem IsTT.subset_of_closed {y y' : ℕ → V} {f f' : ℕ → ι} {p p' : ℕ}
    (hT : IsTT ends s c e y f p) (hcl : Closed ends s c (vertsOf y p))
    (hT' : IsTT ends s c e y' f' p') : ∀ n ≤ p', y' n ∈ vertsOf y p := by
  have hends : (ends e).1 ∈ vertsOf y p ∧ (ends e).2 ∈ vertsOf y p := by
    rcases hT.first_joins with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨h0 ▸ mem_vertsOf_self (Nat.zero_le _), h1 ▸ mem_vertsOf_self hT.one_le⟩
    · exact ⟨h0 ▸ mem_vertsOf_self hT.one_le, h1 ▸ mem_vertsOf_self (Nat.zero_le _)⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hn2 : n ≤ 1
    · have hinc : Incident ends e (y' n) := by
        interval_cases n
        · exact hT'.first_joins.incident_left
        · exact hT'.first_joins.incident_right
      rcases hinc with h | h
      · exact h ▸ hends.1
      · exact h ▸ hends.2
    · by_contra hout
      obtain ⟨r, hr, hJ⟩ := hT'.joins n (by omega) hn
      obtain ⟨l, hl, hm⟩ := hT'.col n (by omega) hn
      have hb : IsBoundary ends (vertsOf y p) (f' n) := by
        rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · right; exact ⟨e1 ▸ hout, e2 ▸ ih r hr (by omega)⟩
        · left; exact ⟨e1 ▸ ih r hr (by omega), e2 ▸ hout⟩
      exact hcl _ (hT'.mem n (by omega) hn) hb _ (ih l hl (by omega)) hm

/-- Five distinct elements of a five-element set exhaust it. -/
theorem eq_of_card_five {X : Finset V} (hX : X.card = 5) {d0 d1 d2 d3 d4 z : V}
    (hd : [d0, d1, d2, d3, d4].Nodup) (h0 : d0 ∈ X) (h1 : d1 ∈ X) (h2 : d2 ∈ X) (h3 : d3 ∈ X)
    (h4 : d4 ∈ X) (hz : z ∈ X) : z = d0 ∨ z = d1 ∨ z = d2 ∨ z = d3 ∨ z = d4 := by
  by_contra hne
  have hl : [z, d0, d1, d2, d3, d4].Nodup := by
    refine List.nodup_cons.mpr ⟨?_, hd⟩
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    exact hne
  have hsub : [z, d0, d1, d2, d3, d4].toFinset ⊆ X := by
    intro w hw
    simp only [List.mem_toFinset, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have := card_le_card hsub
  rw [List.toFinset_card_of_nodup hl] at this
  simp at this
  omega

/-- A closed elementary set in which some colour is missing has odd size. -/
theorem odd_card_of_closed (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hc : ProperOn ends s c)
    {X : Finset V} (hcl : Closed ends s c X) (hel : Elementary ends s c X) {x0 : V}
    (hx0 : x0 ∈ X) {a : Fin k} (ha : Misses ends s c x0 a) : Odd X.card := by
  have h := card_eq_colour hloop hc X a
  have hM : (X.filter fun x => Misses ends s c x a) = {x0} := by
    ext x
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hx, hm⟩
      by_contra hne
      exact hel x hx x0 hx0 hne a hm ha
    · rintro rfl; exact ⟨hx0, ha⟩
  have hB : (s.filter fun i => IsBoundary ends X i ∧ c i = a) = ∅ := by
    rw [filter_eq_empty_iff]
    rintro i hi ⟨hb, hca⟩
    exact hcl i hi hb x0 hx0 (by rw [hca]; exact ha)
  rw [hM, hB, card_singleton, card_empty] at h
  exact ⟨((edgesIn ends s X).filter fun i => c i = a).card, by omega⟩

variable [Fintype V] [Fintype ι]

/-- `no_two_colour_max_tree` for an explicit path tree. -/
theorem no_path5_tree (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hρ : DensityLe ends k) (hno : NoExt ends s e k)
    (he : e ∉ s) (hc : ProperOn ends s c) (hmax : MaxOrder ends s e k 4)
    {v0 v1 v2 v3 v4 : V} {j2 j3 j4 : ι} {A B : Fin k}
    (hd : [v0, v1, v2, v3, v4].Nodup) (hJe : Joins ends e v0 v1)
    (h2 : j2 ∈ s) (h3 : j3 ∈ s) (h4 : j4 ∈ s)
    (J2 : Joins ends j2 v2 v1) (J3 : Joins ends j3 v3 v2) (J4 : Joins ends j4 v4 v3)
    (c2 : c j2 = A) (c3 : c j3 = B) (c4 : c j4 = A)
    (hA : Misses ends s c v0 A) (hB : Misses ends s c v1 B) : False := by
  have hT := isTT_path5 hd hJe h2 h3 h4 J2 J3 J4 c2 c3 c4 hA hB
  refine no_two_colour_max_tree hloop hdeg hρ hno he hc hT hmax (a := A) (b := B)
    (by simpa [path5V] using hA) (by simpa [path5V] using hB) (fun j h2' hj => ?_)
  interval_cases j
  · left; simpa [path5E] using c2
  · right; simpa [path5E] using c3
  · left; simpa [path5E] using c4

end GoldbergSeymour

-- Source module GoldbergSeymour.TashOrderSeven
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# A Tashkinov tree with at least seven vertices

`exists_tt_ge_six`: some pair `(e', c')` (with `e' ∈ insert e s` and `c'` proper on
`(insert e s).erase e'`) has a Tashkinov tree of length at least `6`, i.e. with at least seven
vertices. See `TashOrderSmall.lean` for the outline.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}
  {c : ι → Fin k}

theorem nodup5 {d0 d1 d2 d3 d4 : V} (h01 : d0 ≠ d1) (h02 : d0 ≠ d2) (h03 : d0 ≠ d3)
    (h04 : d0 ≠ d4) (h12 : d1 ≠ d2) (h13 : d1 ≠ d3) (h14 : d1 ≠ d4) (h23 : d2 ≠ d3)
    (h24 : d2 ≠ d4) (h34 : d3 ≠ d4) : [d0, d1, d2, d3, d4].Nodup := by
  simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]

theorem nodup3 {d0 d1 d2 : V} (h01 : d0 ≠ d1) (h02 : d0 ≠ d2) (h12 : d1 ≠ d2) :
    [d0, d1, d2].Nodup := by
  simp [h01, h02, h12]

/-! ### Rotation of the trunk cycle -/

/-- The colouring after rotating the cycle `y0 –e– y1 –i1– w –i2– y0`: `e` gets `b`, `i2` gets `a`
(and `i1` becomes the uncoloured edge). -/
noncomputable def rotCol (c : ι → Fin k) (e i2 : ι) (a b : Fin k) : ι → Fin k :=
  Function.update (Function.update c e b) i2 a

theorem rotCol_e {i2 : ι} {a b : Fin k} (h : e ≠ i2) : rotCol c e i2 a b e = b := by
  simp [rotCol, h]

theorem rotCol_i2 {i2 : ι} {a b : Fin k} : rotCol c e i2 a b i2 = a := by
  simp [rotCol]

theorem rotCol_other {i2 j : ι} {a b : Fin k} (h1 : j ≠ e) (h2 : j ≠ i2) :
    rotCol c e i2 a b j = c j := by
  simp [rotCol, h1, h2]

theorem noExt_erase (hno : NoExt ends s e k) {e' : ι} (he' : e' ∈ insert e s) :
    NoExt ends ((insert e s).erase e') e' k := by
  unfold NoExt at *
  rwa [insert_erase he']

theorem mem_rot' {i1 j : ι} (hj : j ∈ (insert e s).erase i1) : j ≠ i1 ∧ (j = e ∨ j ∈ s) := by
  simp only [mem_erase, mem_insert] at hj
  exact hj

section rotation

variable (hc : ProperOn ends s c) (he : e ∉ s) {i1 i2 : ι} (hi1 : i1 ∈ s) (hi2 : i2 ∈ s)
  {y0 y1 w : V} {a b : Fin k} (hJe : Joins ends e y0 y1) (hJ1 : Joins ends i1 y1 w)
  (hJ2 : Joins ends i2 w y0) (hc1 : c i1 = a) (hc2 : c i2 = b) (ha : Misses ends s c y0 a)
  (hb : Misses ends s c y1 b)
include hc he hi1 hi2 hJe hJ1 hJ2 hc1 hc2 ha hb

/-- One side: `e` or `i2` against an unchanged edge. -/
theorem rot_side (hab : a ≠ b) {j j' : ι} (hj : j = e ∨ j = i2) (hj's : j' ∈ s) (hj'1 : j' ≠ i1)
    (hj'2 : j' ≠ i2) {v : V} (hjv : Incident ends j v) (hj'v : Incident ends j' v) :
    rotCol c e i2 a b j ≠ c j' := by
  have he2 : e ≠ i2 := fun h => he (h ▸ hi2)
  rcases hj with rfl | rfl
  · rw [rotCol_e he2]
    rcases hJe.eq_or_eq_of_incident hjv with rfl | rfl
    · intro h
      exact hc j' hj's i2 hi2 hj'2 ⟨_, hj'v, hJ2.incident_right⟩ (h.symm.trans hc2.symm)
    · exact fun h => hb j' hj's hj'v h.symm
  · rw [rotCol_i2]
    rcases hJ2.eq_or_eq_of_incident hjv with rfl | rfl
    · intro h
      exact hc j' hj's i1 hi1 hj'1 ⟨_, hj'v, hJ1.incident_right⟩ (h.symm.trans hc1.symm)
    · exact fun h => ha j' hj's hj'v h.symm

theorem rot_proper (hab : a ≠ b) : ProperOn ends ((insert e s).erase i1) (rotCol c e i2 a b) := by
  have he2 : e ≠ i2 := fun h => he (h ▸ hi2)
  intro j hj j' hj' hne ⟨v, hjv, hj'v⟩
  obtain ⟨hj1, hjs⟩ := mem_rot' hj
  obtain ⟨hj'1, hj's⟩ := mem_rot' hj'
  by_cases hA : j = e ∨ j = i2 <;> by_cases hB : j' = e ∨ j' = i2
  · rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hne
    · rw [rotCol_e he2, rotCol_i2]; exact hab.symm
    · rw [rotCol_e he2, rotCol_i2]; exact hab
    · exact absurd rfl hne
  · push Not at hB
    have hj's' : j' ∈ s := hj's.resolve_left hB.1
    rw [rotCol_other hB.1 hB.2]
    exact rot_side hc he hi1 hi2 hJe hJ1 hJ2 hc1 hc2 ha hb hab hA hj's' hj'1 hB.2 hjv hj'v
  · push Not at hA
    have hjs' : j ∈ s := hjs.resolve_left hA.1
    rw [rotCol_other hA.1 hA.2]
    exact fun h => rot_side hc he hi1 hi2 hJe hJ1 hJ2 hc1 hc2 ha hb hab hB hjs' hj1 hA.2 hj'v hjv
      h.symm
  · push Not at hA hB
    rw [rotCol_other hA.1 hA.2, rotCol_other hB.1 hB.2]
    exact hc j (hjs.resolve_left hA.1) j' (hj's.resolve_left hB.1) hne ⟨v, hjv, hj'v⟩

theorem rot_misses_ne {v : V} {μ : Fin k} (hm : Misses ends s c v μ) (hμa : μ ≠ a)
    (hμb : μ ≠ b) : Misses ends ((insert e s).erase i1) (rotCol c e i2 a b) v μ := by
  have he2 : e ≠ i2 := fun h => he (h ▸ hi2)
  intro j hj hjv
  obtain ⟨-, hjs⟩ := mem_rot' hj
  by_cases h1 : j = e
  · subst h1; rw [rotCol_e he2]; exact hμb.symm
  by_cases h2 : j = i2
  · subst h2; rw [rotCol_i2]; exact hμa.symm
  rw [rotCol_other h1 h2]
  exact hm j (hjs.resolve_left h1) hjv

theorem rot_misses_y1 (hab : a ≠ b) (hy1w : y1 ≠ w) (hy10 : y1 ≠ y0) :
    Misses ends ((insert e s).erase i1) (rotCol c e i2 a b) y1 a := by
  have he2 : e ≠ i2 := fun h => he (h ▸ hi2)
  intro j hj hjv
  obtain ⟨hj1, hjs⟩ := mem_rot' hj
  by_cases h1 : j = e
  · subst h1; rw [rotCol_e he2]; exact hab.symm
  by_cases h2 : j = i2
  · subst h2
    rcases hJ2.eq_or_eq_of_incident hjv with h | h
    · exact absurd h hy1w
    · exact absurd h hy10
  rw [rotCol_other h1 h2]
  intro h
  exact hc j (hjs.resolve_left h1) i1 hi1 hj1 ⟨y1, hjv, hJ1.incident_left⟩ (h.trans hc1.symm)

end rotation

variable [Fintype V] [Fintype ι]

/-- Two `γ`-partners of the trunk vertices other than the one missing `γ`. -/
theorem gamma_pairs (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hc : ProperOn ends s c)
    {X : Finset V} (hcl : Closed ends s c X) (hel : Elementary ends s c X) {t0 p q u : V}
    {i : ι} (hi : i ∈ s) (ht0 : t0 ∈ X) (hp : p ∈ X) (hq : q ∈ X) (hpt : p ≠ t0)
    (hqt : q ≠ t0) (hpq : p ≠ q) (hγ : Misses ends s c t0 (c i))
    (hJ : Joins ends i p u ∨ Joins ends i q u) (hup : u ≠ p) (huq : u ≠ q) :
    ∃ iP ∈ s, c iP = c i ∧ ∃ uP ∈ X, Joins ends iP p uP ∧
      ∃ iQ ∈ s, c iQ = c i ∧ ∃ uQ ∈ X, Joins ends iQ q uQ ∧
        uP ≠ t0 ∧ uP ≠ p ∧ uP ≠ q ∧ uQ ≠ t0 ∧ uQ ≠ p ∧ uQ ≠ q ∧ uP ≠ uQ := by
  obtain ⟨iP, hiP, hcP, uP, huP, hJP, hPp, hPt⟩ :=
    exists_partner hloop hcl ht0 hγ hp (fun h => hel _ ht0 _ hp (Ne.symm hpt) _ hγ h)
  obtain ⟨iQ, hiQ, hcQ, uQ, huQ, hJQ, hQq, hQt⟩ :=
    exists_partner hloop hcl ht0 hγ hq (fun h => hel _ ht0 _ hq (Ne.symm hqt) _ hγ h)
  have hPq : uP ≠ q := by
    intro h
    subst h
    rcases hJ with h | h
    · exact huq (joins_eq_of_col hc hiP hi hcP hJP h).2.symm
    · exact hup (joins_eq_of_col hc hiP hi hcP hJP.symm h).2.symm
  have hQp : uQ ≠ p := by
    intro h
    have hJQ' : Joins ends iQ q p := h ▸ hJQ
    rcases hJ with h' | h'
    · exact huq (joins_eq_of_col hc hiQ hi hcQ hJQ'.symm h').2.symm
    · exact hup (joins_eq_of_col hc hiQ hi hcQ hJQ' h').2.symm
  have hPQ : uP ≠ uQ := by
    intro h
    subst h
    exact hpq (joins_eq_of_col hc hiP hiQ (hcP.trans hcQ.symm) hJP.symm hJQ.symm).2
  exact ⟨iP, hiP, hcP, uP, huP, hJP, iQ, hiQ, hcQ, uQ, huQ, hJQ, hPt, hPp, hPq, hQt, hQp, hQq,
    hPQ⟩

/-- **No maximum tree of length 4.** -/
theorem no_max_tree_four (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hρ : DensityLe ends k) (hno : NoExt ends s e k)
    (he : e ∉ s) (hc : ProperOn ends s c) {y : ℕ → V} {f : ℕ → ι}
    (hT : IsTT ends s c e y f 4)
    (hmaxAll : ∀ e' ∈ insert e s, MaxOrder ends ((insert e s).erase e') e' k 4) : False := by
  have hmax : MaxOrder ends s e k 4 := by
    have := hmaxAll e (mem_insert_self e s)
    rwa [erase_insert he] at this
  have hcl := closed_of_max hmax hc hT
  have hel := (tashkinov hloop hdeg hno he hc hT).elementary
  have hcard : (vertsOf y 4).card = 5 := hT.card_vertsOf
  have hy0 : y 0 ∈ vertsOf y 4 := mem_vertsOf_self (Nat.zero_le _)
  have hy1 : y 1 ∈ vertsOf y 4 := mem_vertsOf_self (by norm_num)
  have h01 : y 0 ≠ y 1 := fun h => by
    have := hT.inj 0 (by norm_num) 1 (by norm_num) h
    omega
  have hJe : Joins ends e (y 0) (y 1) := hT.first_joins
  obtain ⟨a, ha⟩ := exists_misses hdeg s c (y 0)
  obtain ⟨b, hb⟩ := exists_misses hdeg s c (y 1)
  have hab : a ≠ b := fun h => hel _ hy0 _ hy1 h01 a ha (by rw [h]; exact hb)
  have nm : ∀ {x0 v : V} {μ : Fin k}, x0 ∈ vertsOf y 4 → v ∈ vertsOf y 4 → v ≠ x0 →
      Misses ends s c x0 μ → ¬ Misses ends s c v μ :=
    fun hx0 hv hne hm hm' => hel _ hx0 _ hv (Ne.symm hne) _ hm hm'
  -- `y 1 –a– v1 –b– v2`
  obtain ⟨i1, hi1, hc1, v1, hv1, hJ1, hv1y1, hv1y0⟩ :=
    exists_partner hloop hcl hy0 ha hy1 (nm hy0 hy1 h01.symm ha)
  obtain ⟨i2, hi2, hc2, v2, hv2, hJ2, hv2v1, hv2y1⟩ :=
    exists_partner hloop hcl hy1 hb hv1 (nm hy1 hv1 hv1y1 hb)
  by_cases hv2y0 : v2 ≠ y 0
  · -- a two-coloured path `y 1 –a– v1 –b– v2 –a– v3`
    obtain ⟨i3, hi3, hc3, v3, hv3, hJ3, hv3v2, hv3y0⟩ :=
      exists_partner hloop hcl hy0 ha hv2 (nm hy0 hv2 hv2y0 ha)
    have hv3y1 : v3 ≠ y 1 := fun h => hv2v1
      (joins_eq_of_col (v := y 1) hc hi3 hi1 (hc3.trans hc1.symm)
        (by rw [← h]; exact hJ3.symm) hJ1).2
    have hv3v1 : v3 ≠ v1 := fun h => hv2y1
      (joins_eq_of_col (v := v1) hc hi3 hi1 (hc3.trans hc1.symm)
        (by rw [← h]; exact hJ3.symm) hJ1.symm).2
    exact no_path5_tree hloop hdeg hρ hno he hc hmax
      (nodup5 h01 (Ne.symm hv1y0) (Ne.symm hv2y0) (Ne.symm hv3y0) (Ne.symm hv1y1)
        (Ne.symm hv2y1) (Ne.symm hv3y1) (Ne.symm hv2v1) (Ne.symm hv3v1) (Ne.symm hv3v2))
      hJe hi1 hi2 hi3 hJ1.symm hJ2.symm hJ3.symm hc1 hc2 hc3 ha hb
  -- the short trunk `y 1 –a– w –b– y 0`
  push Not at hv2y0
  subst hv2y0
  set w := v1 with hw
  have hT3 := isTT_path3 (c := c) (nodup3 h01 (Ne.symm hv1y0) (Ne.symm hv1y1)) hJe hi1 hJ1.symm
    (by rw [hc1]; exact ha)
  have mem3 : ∀ x, x ∈ vertsOf (path5V (y 0) (y 1) w w w) 2 ↔ x = y 0 ∨ x = y 1 ∨ x = w := by
    intro x
    rw [mem_vertsOf]
    constructor
    · rintro ⟨n, hn, rfl⟩
      interval_cases n <;> simp [path5V]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by norm_num, rfl⟩
      · exact ⟨1, by norm_num, rfl⟩
      · exact ⟨2, by norm_num, rfl⟩
  have hncl : ¬ Closed ends s c (vertsOf (path5V (y 0) (y 1) w w w) 2) := by
    intro h3
    have hsub := hT3.subset_of_closed h3 hT
    have : vertsOf y 4 ⊆ vertsOf (path5V (y 0) (y 1) w w w) 2 := fun x hx => by
      obtain ⟨n, hn, rfl⟩ := mem_vertsOf.mp hx
      exact hsub n hn
    have := card_le_card this
    rw [hcard, hT3.card_vertsOf] at this
    omega
  unfold Closed at hncl
  push Not at hncl
  obtain ⟨i, hi, hbi, t0, ht0, hγ⟩ := hncl
  -- the edge `i` leaves the trunk from `t1` to `u`
  have key : ∃ t1 u, Joins ends i t1 u ∧ (t1 = y 0 ∨ t1 = y 1 ∨ t1 = w) ∧
      ¬ (u = y 0 ∨ u = y 1 ∨ u = w) := by
    rcases hbi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, (mem3 _).mp h1, fun h => h2 ((mem3 _).mpr h)⟩
    · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, (mem3 _).mp h2, fun h => h1 ((mem3 _).mpr h)⟩
  obtain ⟨t1, u, hJi, ht1, hu⟩ := key
  push Not at hu
  obtain ⟨hu0, hu1, huw⟩ := hu
  have hwX : w ∈ vertsOf y 4 := hv1
  have ht1X : t1 ∈ vertsOf y 4 := by
    rcases ht1 with rfl | rfl | rfl <;> assumption
  have ht0' := (mem3 _).mp ht0
  have ht0X : t0 ∈ vertsOf y 4 := by
    rcases ht0' with rfl | rfl | rfl <;> assumption
  have huX : u ∈ vertsOf y 4 := by
    by_contra huX
    have hb' : IsBoundary ends (vertsOf y 4) i := by
      rcases hJi with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · left; exact ⟨e1 ▸ ht1X, e2 ▸ huX⟩
      · right; exact ⟨e1 ▸ huX, e2 ▸ ht1X⟩
    exact hcl i hi hb' t0 ht0X hγ
  have ht1t0 : t1 ≠ t0 := fun h => hγ i hi (h ▸ hJi.incident_left) rfl
  have hw0 : w ≠ y 0 := hv1y0
  have hw1 : w ≠ y 1 := hv1y1
  have five : ∀ {uA uB : V}, uA ∈ vertsOf y 4 → uB ∈ vertsOf y 4 →
      [y 0, y 1, w, uA, uB].Nodup → ∀ z ∈ vertsOf y 4, z ≠ y 0 → z ≠ y 1 → z ≠ w → z ≠ uA →
        z = uB := by
    intro uA uB hA hB hd z hz h0 h1 h2 h3
    rcases eq_of_card_five hcard hd hy0 hy1 hwX hA hB hz with h | h | h | h | h
    · exact absurd h h0
    · exact absurd h h1
    · exact absurd h h2
    · exact absurd h h3
    · exact h
  rcases ht0' with rfl | rfl | rfl
  · -- `γ` missing at `y 0`: the tree `y 1 –γ– uA –b– uB –γ– w`
    have hJ : Joins ends i (y 1) u ∨ Joins ends i w u := by
      rcases ht1 with rfl | rfl | rfl
      · exact absurd rfl ht1t0
      · exact Or.inl hJi
      · exact Or.inr hJi
    obtain ⟨iP, hiP, hcP, uA, huA, hJP, iQ, hiQ, hcQ, uB, huB, hJQ, hA0, hA1, hAw, hB0, hB1,
      hBw, hAB⟩ := gamma_pairs hloop hc hcl hel hi ht0X hy1 hwX h01.symm hw0 hw1.symm hγ hJ
        hu1 huw
    obtain ⟨ib, hib, hcb, z, hz, hJb, hzA, hz1⟩ :=
      exists_partner hloop hcl hy1 hb huA (nm hy1 huA hA1 hb)
    have hz0 : z ≠ y 0 := fun h => by
      subst h
      exact hAw (joins_eq_of_col hc hib hi2 (hcb.trans hc2.symm) hJb.symm hJ2.symm).2
    have hzw : z ≠ w := fun h => by
      subst h
      exact hA0 (joins_eq_of_col hc hib hi2 (hcb.trans hc2.symm) hJb.symm hJ2).2
    have hd : [y 0, y 1, w, uA, uB].Nodup :=
      nodup5 h01 hw0.symm hA0.symm hB0.symm hw1.symm hA1.symm hB1.symm hAw.symm hBw.symm hAB
    have hzB := five huA huB hd z hz hz0 hz1 hzw hzA
    subst hzB
    exact no_path5_tree hloop hdeg hρ hno he hc hmax
      (nodup5 h01 hA0.symm hB0.symm hw0.symm hA1.symm hB1.symm hw1.symm hAB hAw hBw)
      hJe hiP hib hiQ hJP.symm hJb.symm hJQ hcP hcb hcQ hγ hb
  · -- `γ` missing at `y 1`: the tree `y 1 –a– w –γ– uB –a– uA`
    have hJ : Joins ends i (y 0) u ∨ Joins ends i w u := by
      rcases ht1 with rfl | rfl | rfl
      · exact Or.inl hJi
      · exact absurd rfl ht1t0
      · exact Or.inr hJi
    obtain ⟨iP, hiP, hcP, uA, huA, hJP, iQ, hiQ, hcQ, uB, huB, hJQ, hA1, hA0, hAw, hB1, hB0,
      hBw, hAB⟩ := gamma_pairs hloop hc hcl hel hi ht0X hy0 hwX h01 hw1 hw0.symm hγ hJ
        hu0 huw
    obtain ⟨ia, hia, hca, z, hz, hJa, hzB, hz0⟩ :=
      exists_partner hloop hcl hy0 ha huB (nm hy0 huB hB0 ha)
    have hz1 : z ≠ y 1 := fun h => by
      subst h
      exact hBw (joins_eq_of_col hc hia hi1 (hca.trans hc1.symm) hJa.symm hJ1).2
    have hzw : z ≠ w := fun h => by
      subst h
      exact hB1 (joins_eq_of_col hc hia hi1 (hca.trans hc1.symm) hJa.symm hJ1.symm).2
    have hd : [y 0, y 1, w, uB, uA].Nodup :=
      nodup5 h01 hw0.symm hB0.symm hA0.symm hw1.symm hB1.symm hA1.symm hBw.symm hAw.symm hAB.symm
    have hzA := five huB huA hd z hz hz0 hz1 hzw hzB
    subst hzA
    exact no_path5_tree hloop hdeg hρ hno he hc hmax
      (nodup5 h01 hw0.symm hB0.symm hA0.symm hw1.symm hB1.symm hA1.symm hBw.symm hAw.symm
        hAB.symm)
      hJe hi1 hiQ hia hJ1.symm hJQ.symm hJa.symm hc1 hcQ hca ha hγ
  · -- `γ` missing at `w`: rotate the trunk cycle
    have hJ : Joins ends i (y 0) u ∨ Joins ends i (y 1) u := by
      rcases ht1 with rfl | rfl | rfl
      · exact Or.inl hJi
      · exact Or.inr hJi
      · exact absurd rfl ht1t0
    obtain ⟨iP, hiP, hcP, uA, huA, hJP, iQ, hiQ, hcQ, uB, huB, hJQ, hAw, hA0, hA1, hBw, hB0,
      hB1, hAB⟩ := gamma_pairs hloop hc hcl hel hi ht0X hy0 hy1 hw0.symm hw1.symm h01 hγ hJ
        hu0 hu1
    obtain ⟨ia, hia, hca, z, hz, hJa, hzB, hz0⟩ :=
      exists_partner hloop hcl hy0 ha huB (nm hy0 huB hB0 ha)
    have hz1 : z ≠ y 1 := fun h => by
      subst h
      exact hBw (joins_eq_of_col hc hia hi1 (hca.trans hc1.symm) hJa.symm hJ1).2
    have hzw : z ≠ w := fun h => by
      subst h
      exact hB1 (joins_eq_of_col hc hia hi1 (hca.trans hc1.symm) hJa.symm hJ1.symm).2
    have hd : [y 0, y 1, w, uB, uA].Nodup :=
      nodup5 h01 hw0.symm hB0.symm hA0.symm hw1.symm hB1.symm hA1.symm hBw.symm hAw.symm hAB.symm
    have hzA := five huB huA hd z hz hz0 hz1 hzw hzB
    subst hzA
    have hγa : c i ≠ a := fun h => hel _ hwX _ hy0 hw0 a (by rw [← h]; exact hγ) ha
    have hγb : c i ≠ b := fun h => hel _ hwX _ hy1 hw1 b (by rw [← h]; exact hγ) hb
    have he2 : e ≠ i2 := fun h => he (h ▸ hi2)
    have hi1E : i1 ∈ insert e s := mem_insert_of_mem hi1
    have hc' := rot_proper hc he hi1 hi2 hJe hJ1 hJ2 hc1 hc2 ha hb hab
    have hno' := noExt_erase hno hi1E
    have hi1' : i1 ∉ (insert e s).erase i1 := notMem_erase i1 _
    have hmax' := hmaxAll i1 hi1E
    have memS : ∀ {j}, j ∈ s → j ≠ i1 → j ∈ (insert e s).erase i1 := fun hj h1 =>
      mem_erase.mpr ⟨h1, mem_insert_of_mem hj⟩
    have neE : ∀ {j}, j ∈ s → j ≠ e := fun hj h => he (h ▸ hj)
    have hQ1 : iQ ≠ i1 := fun h => hγa (by rw [← hcQ, h, hc1])
    have hP1 : iP ≠ i1 := fun h => hγa (by rw [← hcP, h, hc1])
    have ha1 : ia ≠ i1 := by
      intro h
      subst h
      rcases hJ1.eq_or_eq_of_incident hJa.incident_left with h | h
      · exact hB1 h
      · exact hBw h
    have hQ2 : iQ ≠ i2 := fun h => hγb (by rw [← hcQ, h, hc2])
    have hP2 : iP ≠ i2 := fun h => hγb (by rw [← hcP, h, hc2])
    have ha2 : ia ≠ i2 := fun h => hab (by rw [← hca, h, hc2])
    exact no_path5_tree (s := (insert e s).erase i1) (e := i1) (c := rotCol c e i2 a b)
      hloop hdeg hρ hno' hi1' hc' hmax'
      (nodup5 hw1 hBw.symm hAw.symm hw0 hB1.symm hA1.symm h01.symm hAB.symm hB0 hA0)
      hJ1.symm (memS hiQ hQ1) (memS hia ha1) (memS hiP hP1) hJQ.symm hJa.symm hJP
      (by rw [rotCol_other (neE hiQ) hQ2]; exact hcQ)
      (by rw [rotCol_other (neE hia) ha2]; exact hca)
      (by rw [rotCol_other (neE hiP) hP2]; exact hcP)
      (rot_misses_ne hc he hi1 hi2 hJe hJ1 hJ2 hc1 hc2 ha hb hγ hγa hγb)
      (rot_misses_y1 hc he hi1 hi2 hJe hJ1 hJ2 hc1 hc2 ha hb hab hw1.symm h01.symm)

/-- **A Tashkinov tree with at least seven vertices** (the fact `|V(T0)| ≥ 7` used by
Chen–Hao–Yu–Zang before Lemma 3.5; Scheide's `t(G) ≥ 7`). -/
theorem exists_tt_ge_six (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hρ : DensityLe ends k) (hno : NoExt ends s e k)
    (he : e ∉ s) (hc : ProperOn ends s c) :
    ∃ e' ∈ insert e s, ∃ c' : ι → Fin k, ProperOn ends ((insert e s).erase e') c' ∧
      ∃ (y : ℕ → V) (f : ℕ → ι) (p : ℕ), IsTT ends ((insert e s).erase e') c' e' y f p ∧
        6 ≤ p := by
  set E := insert e s with hE
  let Q : ℕ → Prop := fun p => ∃ e' ∈ E, ∃ c' : ι → Fin k, ProperOn ends (E.erase e') c' ∧
    ∃ (y : ℕ → V) (f : ℕ → ι), IsTT ends (E.erase e') c' e' y f p
  have hbound : ∀ p, Q p → p < Fintype.card V := by
    rintro p ⟨e', -, c', -, y, f, hT⟩
    have := card_le_univ (vertsOf y p)
    rw [hT.card_vertsOf] at this
    omega
  have hQ1 : Q 1 := ⟨e, mem_insert_self e s, c, by rw [hE, erase_insert he]; exact hc, _, _,
    by rw [hE, erase_insert he]; exact isTT_one hloop he c⟩
  have hV : 1 ≤ Fintype.card V := by have := hbound 1 hQ1; omega
  set M := Nat.findGreatest Q (Fintype.card V) with hMdef
  have hM : Q M := Nat.findGreatest_spec (P := Q) hV hQ1
  have hMmax : ∀ p, Q p → p ≤ M := fun p hp =>
    Nat.le_findGreatest (P := Q) (hbound p hp).le hp
  by_contra hlt
  have hM6 : M < 6 := by
    by_contra h6
    obtain ⟨e', he', c', hc', y, f, hT⟩ := hM
    exact hlt ⟨e', he', c', hc', y, f, M, hT, by omega⟩
  have maxOf : ∀ e' ∈ E, MaxOrder ends (E.erase e') e' k M := by
    intro e' he' c' y f p hc' hT
    exact hMmax p ⟨e', he', c', hc', y, f, hT⟩
  obtain ⟨e', he', c', hc', y, f, hT⟩ := hM
  have hno' := noExt_erase hno he'
  have he'' : e' ∉ E.erase e' := notMem_erase e' E
  have hcl := closed_of_max (maxOf e' he') hc' hT
  have hel := (tashkinov hloop hdeg hno' he'' hc' hT).elementary
  obtain ⟨a, ha⟩ := exists_misses hdeg (E.erase e') c' (y 0)
  have hodd := odd_card_of_closed hloop hc' hcl hel (mem_vertsOf_self (Nat.zero_le _)) ha
  rw [hT.card_vertsOf] at hodd
  have hM1 := hT.one_le
  have hEE : insert e' (E.erase e') = E := insert_erase he'
  have hM24 : M = 2 ∨ M = 4 := by
    obtain ⟨r, hr⟩ := hodd
    omega
  rcases hM24 with h2 | h4
  · -- `M = 2`: the only coloured tree edge has a colour missing at `y 0` or `y 1`
    rw [h2] at hT
    have hmax2 : MaxOrder ends (E.erase e') e' k 2 := h2 ▸ maxOf e' he'
    obtain ⟨l, hl, hm⟩ := hT.col 2 le_rfl le_rfl
    obtain ⟨b, hb⟩ := exists_misses hdeg (E.erase e') c' (y 1)
    interval_cases l
    · exact no_two_colour_max_tree hloop hdeg hρ hno' he'' hc' hT hmax2 hm hb
        (fun j h2' hj => by interval_cases j; left; rfl)
    · exact no_two_colour_max_tree hloop hdeg hρ hno' he'' hc' hT hmax2 ha hm
        (fun j h2' hj => by interval_cases j; right; rfl)
  · rw [h4] at hT
    refine no_max_tree_four hloop hdeg hρ hno' he'' hc' hT (fun e'' he''' => ?_)
    rw [hEE] at he''' ⊢
    exact h4 ▸ maxOf e'' he'''

end GoldbergSeymour
