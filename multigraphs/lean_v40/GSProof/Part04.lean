-- Adapted for Lean 4.34.1 from Juan Pablo Traverso Gianini's Apache-2.0 proofs.
-- See LICENSE. Imports narrowed, modules grouped, exposure markers removed.
-- jtraverso/shannon-edge-colouring d590cfeb50d88710b454905f896aab928fcb5156
-- jtraverso/goldberg-seymour 76b97d2544ab1d30f00833e99270c19f964055df
import GSProof.Part03

-- Source module GoldbergSeymour.LevelOrder
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The order of the vertices of a level

`LPre v b` (`v ≼ b`): `v` enters the levels no later than `b`: if `b` is in stage `n` so is `v`,
and every layer `layer (insert (w t) (L t)) r` (`t < m`) containing `b` contains `v`. For a
vertex `b` entering at level `i + 1` in the layer `r`, `v ≼ b` iff `v` is in that layer
(`LPre.iff_layer`); for `b` in stage `n`, iff `v` is in stage `n` (`LPre.iff_stage`). The
relation is reflexive, transitive and total on `L m` (`LPre.total`).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V}
  {w : ℕ → V} {m : ℕ}

/-- `v` enters the levels `L 0, …, L m` no later than `b`. -/
def LPre (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (e : ι) (α₀ : Fin k)
    (δ : ℕ → Fin k) (n : ℕ) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ) (v b : V) : Prop :=
  (b ∈ stage ends s c e α₀ δ n → v ∈ stage ends s c e α₀ δ n) ∧
    ∀ t < m, ∀ r, b ∈ layer ends s c (insert (w t) (L t)) r →
      v ∈ layer ends s c (insert (w t) (L t)) r

theorem LPre.refl (v : V) : LPre ends s c e α₀ δ n L w m v v :=
  ⟨id, fun _ _ _ h => h⟩

theorem LPre.trans {u v b : V} (h₁ : LPre ends s c e α₀ δ n L w m u v)
    (h₂ : LPre ends s c e α₀ δ n L w m v b) : LPre ends s c e α₀ δ n L w m u b :=
  ⟨fun h => h₁.1 (h₂.1 h), fun t ht r hb => h₁.2 t ht r (h₂.2 t ht r hb)⟩

theorem IsLevels.layer_subset_succ (hL : IsLevels ends s c e α₀ δ n L w m) {t : ℕ} (ht : t < m)
    (r : ℕ) : layer ends s c (insert (w t) (L t)) r ⊆ L (t + 1) := by
  rw [(hL.2 t ht).2]; exact layer_subset_clo _ r

theorem IsLevels.subset_layer (hL : IsLevels ends s c e α₀ δ n L w m) {i t : ℕ} (hit : i ≤ t)
    (htm : t ≤ m) (r : ℕ) : L i ⊆ layer ends s c (insert (w t) (L t)) r :=
  (hL.mono hit htm).trans ((subset_insert _ _).trans (GoldbergSeymour.subset_layer _ r))

/-- **The prefix of a vertex entering at a level is its layer.** -/
theorem LPre.iff_layer (hL : IsLevels ends s c e α₀ δ n L w m) {i r : ℕ} (hi : i < m) {b : V}
    (hbi : b ∉ L i) (hb : b ∈ layer ends s c (insert (w i) (L i)) r)
    (hbmin : ∀ r' < r, b ∉ layer ends s c (insert (w i) (L i)) r') (v : V) :
    LPre ends s c e α₀ δ n L w m v b ↔ v ∈ layer ends s c (insert (w i) (L i)) r := by
  constructor
  · intro h; exact h.2 i hi r hb
  · intro hv
    refine ⟨fun h => absurd (hL.stage_subset i hi.le h) hbi, fun t ht r' hb' => ?_⟩
    rcases Nat.lt_trichotomy t i with hti | rfl | hti
    · exact absurd ((hL.mono (by omega) hi.le) (hL.layer_subset_succ ht r' hb')) hbi
    · rcases Nat.lt_or_ge r' r with hr | hr
      · exact absurd hb' (hbmin r' hr)
      · exact layer_mono _ hr hv
    · exact hL.subset_layer (by omega) ht.le r' (hL.layer_subset_succ hi r hv)

/-- **The prefix of a vertex of the stage is the stage.** -/
theorem LPre.iff_stage (hL : IsLevels ends s c e α₀ δ n L w m) {b : V}
    (hb : b ∈ stage ends s c e α₀ δ n) (v : V) :
    LPre ends s c e α₀ δ n L w m v b ↔ v ∈ stage ends s c e α₀ δ n := by
  constructor
  · intro h; exact h.1 hb
  · intro hv
    exact ⟨fun _ => hv, fun t ht r _ =>
      hL.subset_layer (Nat.zero_le t) ht.le r (by rw [hL.1]; exact hv)⟩

/-- A vertex entering at level `i + 1` in layer `r` is preceded by every vertex of an earlier
level or of an earlier layer. -/
theorem LPre.of_pos (hL : IsLevels ends s c e α₀ δ n L w m) {iv rv ib rb : ℕ} (hiv : iv < m)
    (hib : ib < m) {v b : V} (hvr : v ∈ layer ends s c (insert (w iv) (L iv)) rv)
    (hbi : b ∉ L ib) (hbr : b ∈ layer ends s c (insert (w ib) (L ib)) rb)
    (hbmin : ∀ r' < rb, b ∉ layer ends s c (insert (w ib) (L ib)) r')
    (hle : iv < ib ∨ (iv = ib ∧ rv ≤ rb)) : LPre ends s c e α₀ δ n L w m v b := by
  refine (LPre.iff_layer hL hib hbi hbr hbmin v).mpr ?_
  rcases hle with hlt | ⟨rfl, hr⟩
  · exact hL.subset_layer (by omega) hib.le rb (hL.layer_subset_succ hiv rv hvr)
  · exact layer_mono _ hr hvr

/-- **The order is total on the last level.** -/
theorem LPre.total (hL : IsLevels ends s c e α₀ δ n L w m) {v b : V} (hv : v ∈ L m)
    (hb : b ∈ L m) : LPre ends s c e α₀ δ n L w m v b ∨ LPre ends s c e α₀ δ n L w m b v := by
  have hst : ∀ {u : V} {i : ℕ}, u ∈ stage ends s c e α₀ δ n → i ≤ m → ∀ r,
      u ∈ layer ends s c (insert (w i) (L i)) r := fun hu hi r =>
    hL.subset_layer (Nat.zero_le _) hi r (by rw [hL.1]; exact hu)
  rcases hL.exists_pos hb with hbT | ⟨ib, hib, hbi, rb, hbr, hbmin⟩
  · rcases hL.exists_pos hv with hvT | ⟨iv, hiv, hvi, rv, hvr, hvmin⟩
    · exact Or.inl ((LPre.iff_stage hL hbT v).mpr hvT)
    · exact Or.inr ((LPre.iff_layer hL hiv hvi hvr hvmin b).mpr (hst hbT hiv.le rv))
  · rcases hL.exists_pos hv with hvT | ⟨iv, hiv, hvi, rv, hvr, hvmin⟩
    · exact Or.inl ((LPre.iff_layer hL hib hbi hbr hbmin v).mpr (hst hvT hib.le rb))
    · by_cases hle : iv < ib ∨ (iv = ib ∧ rv ≤ rb)
      · exact Or.inl (LPre.of_pos hL hiv hib hvr hbi hbr hbmin hle)
      · refine Or.inr (LPre.of_pos hL hib hiv hbr hvi hvr hvmin ?_)
        omega

end GoldbergSeymour

-- Source module GoldbergSeymour.ChainUniq
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Uniqueness of maximal chain paths from a vertex missing a colour

Two maximal `π`/`α` chain paths starting at the same vertex, which misses `π`, coincide
(`IsChainPath.eq_of_start_miss`): the first edge is forced to be the `α`-edge at the start, and
afterwards the colours alternate.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}

/-- **Maximal chain paths from a vertex missing `π` are unique.** -/
theorem IsChainPath.eq_of_start_miss (hc : ProperOn ends s c) {π α : Fin k} {p p' : ℕ → V}
    {q q' : ℕ → ι} {M M' : ℕ} (hP : IsChainPath ends s c π α p q M)
    (hP' : IsChainPath ends s c π α p' q' M') (h0 : p 0 = p' 0)
    (hz : Misses ends s c (p 0) π) (hM : 1 ≤ M) (hM' : 1 ≤ M')
    (hend : MissAB ends s c π α (p M)) (hend' : MissAB ends s c π α (p' M')) :
    M = M' ∧ ∀ l ≤ M, p l = p' l := by
  have first : ∀ {x : ℕ → V} {g : ℕ → ι} {m : ℕ}, IsChainPath ends s c π α x g m → 1 ≤ m →
      x 0 = p 0 → c (g 1) = α := by
    intro x g m hX hm hx0
    have hJ := hX.joins 1 le_rfl hm
    simp only [Nat.sub_self] at hJ
    rcases hX.col 1 le_rfl hm with h | h
    · exact absurd h (hz _ (hX.mem 1 le_rfl hm) (hx0 ▸ hJ.incident_right))
    · exact h
  have agree : ∀ n, n ≤ M → n ≤ M' → p n = p' n ∧ (1 ≤ n → q n = q' n) := by
    intro n
    induction n with
    | zero => intro _ _; exact ⟨h0, fun h => absurd h (by omega)⟩
    | succ n ih =>
      intro hn hn'
      obtain ⟨hx, hg⟩ := ih (by omega) (by omega)
      have hJ := hP.joins (n + 1) (by omega) hn
      have hJ' := hP'.joins (n + 1) (by omega) hn'
      rw [Nat.add_sub_cancel] at hJ hJ'
      have hmem := hP.mem (n + 1) (by omega) hn
      have hmem' := hP'.mem (n + 1) (by omega) hn'
      have hcol : c (q (n + 1)) = c (q' (n + 1)) := by
        by_cases hn0 : n = 0
        · subst hn0
          rw [first hP hM rfl, first hP' hM' h0.symm]
        · have hgn := hg (by omega)
          have hA := hP.col_ne_succ hc (l := n) (by omega) hn
          have hB := hP'.col_ne_succ hc (l := n) (by omega) hn'
          rw [← hgn] at hB
          by_contra hab
          exact three_in_two (hP.col (n + 1) (by omega) hn)
            (hP'.col (n + 1) (by omega) hn') (hP.col n (by omega) (by omega)) hab
            (Ne.symm hA) (Ne.symm hB)
      have hgeq : q (n + 1) = q' (n + 1) := by
        by_contra hne
        exact hc _ hmem _ hmem' hne ⟨p n, hJ.incident_right, by rw [hx]; exact hJ'.incident_right⟩
          hcol
      refine ⟨?_, fun _ => hgeq⟩
      rw [hgeq] at hJ
      exact hJ.symm.eq_right (b' := p' (n + 1)) (by rw [hx]; exact hJ'.symm)
  have hMM : M = M' := by
    rcases lt_trichotomy M M' with hlt | heq | hgt
    · have := (agree M le_rfl hlt.le).1
      exact absurd (this ▸ hend) (hP'.not_missAB hc hM hlt)
    · exact heq
    · have := (agree M' hgt.le le_rfl).1
      exact absurd (this.symm ▸ hend') (hP.not_missAB hc hM' hgt)
  exact ⟨hMM, fun l hl => (agree l hl (hMM ▸ hl)).1⟩

end GoldbergSeymour

-- Source module GoldbergSeymour.LevelA3Frz
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's recursion on a level with frozen colours (for Lemma 4.6)

`FrzState` is `LevelA3State` with *frozen* colours `ε` and `Fm` (each colour of `Fm` missing in
the prefix): the edges coloured `ε` or a colour of `Fm` are the same as under a reference
colouring `c₀` (`FrozenOn c₀ c (insert ε Fm)`), the tracked edges `H`
may also be coloured `ε`, and the ends `u`, `v` may miss `ε`. As long as no `ε`-edge of
`F₁ ∪ F₂` is a boundary edge of the current rung and `ε` is missing nowhere in it, the step of
`LevelA3State` goes through and never touches the frozen colours (`FrzState.step`); iterating while a
continuation condition holds (`FrzState.run`) ends in a state violating it. Lemma 4.6 uses this
twice (phase 1: `ε = η`, `Fm ∋ τ`; phase 2: `ε = α_i`, `Fm ∋ π`).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}

/-- **Two `α`-coloured boundary edges, with a frozen colour.** As `two_alpha_boundary`, but only
the boundary edges of `F₁ ∪ F₂` need allowed colours, and the colours missing at `u`, `v` need to
be allowed only when `u`, `v` lie in `T`. -/
theorem two_alpha_boundary_frz {c : ι → Fin k} {T S : Finset V} (hcl : Closed ends s c T)
    (hel : Elementary ends s c T) (hST : S ⊆ T) {α a b : Fin k} {F₁ F₂ : Finset ι}
    {a₁ a₂ u v : V} (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S)
    (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hbcol : ∀ i ∈ F₁ ∪ F₂, i ∈ s → IsBoundary ends T i → Allowed ends s c S α (c i))
    (huS : u ∉ S) (hvS : v ∉ S) (huv : u ≠ v) (ha : u ∈ T → Allowed ends s c S α a)
    (hb : v ∈ T → Allowed ends s c S α b) (hua : Misses ends s c u a)
    (hvb : Misses ends s c v b) :
    u ∉ T ∧ v ∉ T ∧ (∀ w ∈ T, ¬ Misses ends s c w α) ∧
      (∃ i ∈ F₁, i ∈ s ∧ IsBoundary ends T i ∧ c i = α) ∧
      (∃ i ∈ F₂, i ∈ s ∧ IsBoundary ends T i ∧ c i = α) := by
  have hbd : ∀ i ∈ F₁ ∪ F₂, i ∈ s → IsBoundary ends T i → c i = α := fun i hiF hi hb =>
    Allowed.eq_of_boundary hcl hST hi hb (hbcol i hiF hi hb)
  have hnob : (∃ w ∈ T, Misses ends s c w α) → ∀ i ∈ F₁ ∪ F₂, i ∈ s → ¬ IsBoundary ends T i := by
    rintro ⟨w, hw, hwα⟩ i hiF hi hb
    exact hcl i hi hb w hw (by rw [hbd i hiF hi hb]; exact hwα)
  have hin₁ : (∃ w ∈ T, Misses ends s c w α) → u ∈ T := by
    intro h
    by_contra huT
    obtain ⟨i, hiF, hi, hb⟩ := hR₁ T (hST ha₁) huT
    exact hnob h i (mem_union_left _ hiF) hi hb
  have hin₂ : (∃ w ∈ T, Misses ends s c w α) → v ∈ T := by
    intro h
    by_contra hvT
    obtain ⟨i, hiF, hi, hb⟩ := hR₂ T (hST ha₂) hvT
    exact hnob h i (mem_union_right _ hiF) hi hb
  have hnoα : ∀ w ∈ T, ¬ Misses ends s c w α := by
    intro w hw hwα
    have hu := hin₁ ⟨w, hw, hwα⟩
    have hv := hin₂ ⟨w, hw, hwα⟩
    exact ends_allowed_false hel hST hu hv huS hvS huv (ha hu) (hb hv) hua hvb
  have huT : u ∉ T := fun hu =>
    hnoα u hu ((ha hu).misses_alpha hel hST hu huS hua)
  have hvT : v ∉ T := fun hv =>
    hnoα v hv ((hb hv).misses_alpha hel hST hv hvS hvb)
  obtain ⟨i₁, hiF₁, hi₁, hb₁⟩ := hR₁ T (hST ha₁) huT
  obtain ⟨i₂, hiF₂, hi₂, hb₂⟩ := hR₂ T (hST ha₂) hvT
  exact ⟨huT, hvT, hnoα, ⟨i₁, hiF₁, hi₁, hb₁, hbd i₁ (mem_union_left _ hiF₁) hi₁ hb₁⟩,
    ⟨i₂, hiF₂, hi₂, hb₂, hbd i₂ (mem_union_right _ hiF₂) hi₂ hb₂⟩⟩

/-- `c` and `c'` agree on every edge coloured, under one of them, with a colour of `Fz`. -/
def FrozenOn (ends : ι → V × V) (s : Finset ι) (c c' : ι → Fin k) (Fz : Finset (Fin k)) :
    Prop :=
  ∀ i ∈ s, (c i ∈ Fz ∨ c' i ∈ Fz) → c i = c' i

theorem FrozenOn.refl (c : ι → Fin k) (Fz : Finset (Fin k)) : FrozenOn ends s c c Fz :=
  fun _ _ _ => rfl

theorem FrozenOn.trans {c c₁ c₂ : ι → Fin k} {Fz : Finset (Fin k)} (h₁ : FrozenOn ends s c c₁ Fz)
    (h₂ : FrozenOn ends s c₁ c₂ Fz) : FrozenOn ends s c c₂ Fz := by
  intro i hi hcol
  rcases hcol with h | h
  · have e1 := h₁ i hi (Or.inl h)
    exact e1.trans (h₂ i hi (Or.inl (e1 ▸ h)))
  · have e2 := h₂ i hi (Or.inr h)
    exact (h₁ i hi (Or.inr (e2 ▸ h))).trans e2

theorem FrozenOn.misses_iff {c c' : ι → Fin k} {Fz : Finset (Fin k)} (h : FrozenOn ends s c c' Fz)
    (x : V) {d : Fin k} (hd : d ∈ Fz) : Misses ends s c x d ↔ Misses ends s c' x d := by
  constructor
  · intro hm i hi hI hci
    exact hm i hi hI ((h i hi (Or.inr (hci ▸ hd))).trans hci)
  · intro hm i hi hI hci
    exact hm i hi hI ((h i hi (Or.inl (hci ▸ hd))).symm.trans hci)

theorem FrozenOn.mono {c c' : ι → Fin k} {Fz Fz' : Finset (Fin k)} (h : FrozenOn ends s c c' Fz)
    (hsub : Fz' ⊆ Fz) : FrozenOn ends s c c' Fz' := fun i hi hcol =>
  h i hi (hcol.imp (fun h' => hsub h') (fun h' => hsub h'))

/-- The stop hook of `FrzState.advance`: an exit of the rung `clo c W` on the chain whose new
prefix contains a vertex missing `ε` is contradictory. -/
def FrzStop (ends : ι → V × V) (s : Finset ι) (e : ι) (α₀ : Fin k) (δ : ℕ → Fin k) (n : ℕ)
    (c : ι → Fin k) (π α : Fin k) (z : V) (H : Finset ι) (S W : Finset V) (ε : Fin k) : Prop :=
  ∀ (p : ℕ → V) (q : ℕ → ι) (M lx Lx r' : ℕ), IsChainPath ends s c π α p q M →
    p 0 = z → lx < Lx → Lx < M → (∀ l, lx < l → l ≤ M → p l ∉ S) →
    (∀ i ∈ H, i ∈ s → c i = α → ∃ l, lx < l ∧ l ≤ M ∧ q l = i) →
    (α = δ n → ∃ Z : Finset V, stage ends s c e α₀ δ n ⊆ Z ∧
      EarsIn ends s c α₀ (δ n) (stage ends s c e α₀ δ n) Z ∧ ∀ l, lx < l → l ≤ M →
        (∀ l', l ≤ l' → l' ≤ M → p l' ∉ clo ends s c W) → p l ∉ Z) →
    (∀ x ∈ clo ends s c W, ¬ Misses ends s c x α) →
    p Lx ∈ clo ends s c W → (∀ n', Lx < n' → n' ≤ M → p n' ∉ clo ends s c W) →
    IsExit ends s c π α (clo ends s c W) (fun n' => p (Lx + n')) (fun n' => q (Lx + n'))
      (M - Lx) →
    p Lx ∈ layer ends s c W r' → (∀ m < r', p Lx ∉ layer ends s c W m) →
    (∃ x ∈ layer ends s c W r', Misses ends s c x ε) → False

/-- Every maximal `π`/`α` chain path from `z` has its last vertex in `T` in `S'`. -/
def FrzExitIn (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (π α : Fin k) (z : V)
    (T S' : Finset V) : Prop :=
  ∀ (p' : ℕ → V) (q' : ℕ → ι) (M' L' : ℕ), IsChainPath ends s c π α p' q' M' → p' 0 = z →
    1 ≤ M' → MissAB ends s c π α (p' M') → L' ≤ M' → p' L' ∈ T →
    (∀ n', L' < n' → n' ≤ M' → p' n' ∉ T) → p' L' ∈ S'

/-- The invariants of Jing's recursion on a level, with frozen colours `ε` and `Fm`. -/
structure FrzState (ends : ι → V × V) (s : Finset ι) (e : ι) (α₀ : Fin k) (δ : ℕ → Fin k)
    (n : ℕ) (L : ℕ → Finset V) (w : ℕ → V) (j : ℕ) (z : V) (π : Fin k) (H : Finset ι)
    (a₁ a₂ u v ω : V) (ε : Fin k) (Fm : Finset (Fin k)) (Ω : Prop) (c₀ : ι → Fin k) (c : ι → Fin k)
    (S : Finset V) (α : Fin k) : Prop where
  proper : ProperOn ends s c
  adm : Adm ends s e c α₀ (n + 1)
  α₀miss : ∃ z₀ ∈ stage ends s c e α₀ δ n, Misses ends s c z₀ α₀
  levels : IsLevels ends s c e α₀ δ n L w j
  earStep : EarStep ends s c α₀ (δ n) (stage ends s c e α₀ δ n) (L j) (w j)
  pre : ∃ r, S = layer ends s c (insert (w j) (L j)) r
  zS : z ∈ S
  zπ : Misses ends s c z π
  πα : π ≠ α
  αα₀ : α ≠ α₀
  a₁S : a₁ ∈ S
  a₂S : a₂ ∈ S
  uS : u ∉ S
  vS : v ∉ S
  col : ∀ i ∈ H, i ∈ s → Allowed ends s c S α (c i) ∨ c i = ε
  uMiss : ∃ a, (Allowed ends s c S α a ∨ a = ε) ∧ Misses ends s c u a
  vMiss : ∃ b, (Allowed ends s c S α b ∨ b = ε) ∧ Misses ends s c v b
  chainE : ∃ (p : ℕ → V) (q : ℕ → ι) (M lx : ℕ), IsChainPath ends s c π α p q M ∧ 1 ≤ M ∧
    p 0 = z ∧ MissAB ends s c π α (p M) ∧ (∀ l, lx < l → l ≤ M → p l ∉ S) ∧
    (∀ i ∈ H, i ∈ s → c i = α → ∃ l, lx < l ∧ l ≤ M ∧ q l = i) ∧
    (α = δ n → ∃ Z : Finset V, stage ends s c e α₀ δ n ⊆ Z ∧
      EarsIn ends s c α₀ (δ n) (stage ends s c e α₀ δ n) Z ∧ ∀ l, lx < l → l ≤ M →
        (∀ l', l ≤ l' → l' ≤ M → p l' ∉ clo ends s c (insert (w j) (L j))) → p l ∉ Z)
  αε : α ≠ ε
  αFm : α ∉ Fm
  FmS : ∀ d ∈ Fm, ∃ r ∈ S, Misses ends s c r d
  frozen : FrozenOn ends s c₀ c (insert ε Fm)
  ωS : ω ∉ S
  ωMiss : ∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c ω d ∧ (Ω → d ≠ α ∧ d ≠ π) ∧
    (¬ Ω → d ≠ ε)

variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {j : ℕ}
  {z : V} {π : Fin k} {H F₁ F₂ : Finset ι} {a₁ a₂ u v ω : V} {ε : Fin k} {Fm : Finset (Fin k)} {Ω : Prop}
  {c₀ : ι → Fin k}

set_option maxHeartbeats 3000000 in
/-- **The core of one step of the frozen recursion on a level**: given two distinct tracked
`α`-coloured boundary edges of the current rung, `α` missing nowhere in it and `u`, `v`, `ω`
outside it, the recursion advances. -/
theorem FrzState.advance [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hEUn : ExitUniq ends s e k n) (hαδ : α₀ ≠ δ n) (hπα₀ : π ≠ α₀) (hπδ : π ≠ δ n)
    (helSt : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) →
      Elementary ends s c' (stage ends s c' e α₀ δ n))
    (helLev : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) → ∀ L',
      IsLevels ends s c' e α₀ δ n L' w (j + 1) → Elementary ends s c' (L' (j + 1)))
    (hπε : π ≠ ε) (hπFm : π ∉ Fm) {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : FrzState ends s e α₀ δ n L w j z π H a₁ a₂ u v ω ε Fm Ω c₀ c S α)
    (hnoα : ∀ x ∈ clo ends s c (insert (w j) (L j)), ¬ Misses ends s c x α)
    (hstop : FrzStop ends s e α₀ δ n c π α z H S (insert (w j) (L j)) ε)
    {i₁ i₂ : ι} (hi₁F : i₁ ∈ H) (hi₂F : i₂ ∈ H)
    (hi₁s : i₁ ∈ s) (hi₂s : i₂ ∈ s) (hb₁ : IsBoundary ends (clo ends s c (insert (w j) (L j))) i₁)
    (hb₂ : IsBoundary ends (clo ends s c (insert (w j) (L j))) i₂) (hc₁ : c i₁ = α)
    (hc₂ : c i₂ = α) (hne12 : i₁ ≠ i₂) :
    ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
      FrzState ends s e α₀ δ n L w j z π H a₁ a₂ u v ω ε Fm Ω c₀ c' S' α' ∧ S ⊂ S' ∧
        S' ⊆ clo ends s c (insert (w j) (L j)) ∧
        FrzExitIn ends s c π α z (clo ends s c (insert (w j) (L j))) S' := by
  obtain ⟨hc, hadm, ⟨z₀, hz₀, hz₀α⟩, hlev, hstep, ⟨r, hSeq⟩, hzS, hzπ, hπα, hαα₀, ha₁, ha₂,
    huS, hvS, hcol, ⟨a, ha, hua⟩, ⟨b, hb, hvb⟩,
    ⟨p, q, M, lx, hP, hM, hp0, hpM, havoid, hFe, hearsI⟩, hαε, hαFm, hFmS, hfrz, hωS,
    ⟨dω, hdω, hωd, hΩ, hΩn⟩⟩ := h
  set W := insert (w j) (L j) with hWdef
  set T := clo ends s c W with hTdef
  set T₀ := stage ends s c e α₀ δ n with hT₀def
  have hST : S ⊆ T := hSeq ▸ layer_subset_clo W r
  have hcl : Closed ends s c T := clo_closed W
  have hel : Elementary ends s c T := by
    have := helLev c hc hadm _ (hlev.succ hstep)
    simpa using this
  have hWS : W ⊆ S := hSeq ▸ subset_layer W r
  have hLjS : L j ⊆ S := (subset_insert _ _).trans hWS
  have hT₀S : T₀ ⊆ S := (hlev.stage_subset j le_rfl).trans hLjS
  have hzT : z ∈ T := hST hzS
  obtain ⟨l₁, hl₁, hl₁M, hq₁⟩ := hFe i₁ hi₁F hi₁s hc₁
  obtain ⟨l₂, hl₂, hl₂M, hq₂⟩ := hFe i₂ hi₂F hi₂s hc₂
  obtain ⟨Lx, hlxL, hLM, hpLT, hlast, hE⟩ :=
    exists_exit_after hel hP hM (hp0 ▸ hzT) (hp0 ▸ hzπ) hpM hnoα hl₁ hl₁M hl₂ hl₂M
      (hq₁ ▸ hb₁) (hq₂ ▸ hb₂) (by rw [hq₁, hq₂]; exact hne12)
  have hx'S : p Lx ∉ S := havoid Lx hlxL hLM.le
  have hzx' : z ≠ p Lx := fun h' => hx'S (h' ▸ hzS)
  obtain ⟨α', hα'⟩ := exists_misses hdeg s c (p Lx)
  have hα'π : α' ≠ π := fun h' => hel _ hpLT z hzT hzx'.symm α' hα' (h' ▸ hzπ)
  have hα'α : α' ≠ α := fun h' => hnoα _ hpLT (h' ▸ hα')
  have hα'α₀ : α' ≠ α₀ := fun h' =>
    hel _ hpLT z₀ (hST (hT₀S hz₀)) (fun h'' => hx'S (h'' ▸ hT₀S hz₀)) α' hα' (h' ▸ hz₀α)
  have hα'Fm : α' ∉ Fm := fun h' => by
    obtain ⟨rd, hrS, hrd⟩ := hFmS α' h'
    exact hel _ hpLT rd (hST hrS) (fun h'' => hx'S (h'' ▸ hrS)) α' hα' hrd
  -- the rank of the new exit vertex
  have hexr : ∃ m, p Lx ∈ layer ends s c W m := ⟨_, hpLT⟩
  obtain ⟨r', hr', hmin⟩ :
      ∃ r', p Lx ∈ layer ends s c W r' ∧ ∀ m < r', p Lx ∉ layer ends s c W m :=
    ⟨Nat.find hexr, Nat.find_spec hexr, fun m hm => Nat.find_min hexr hm⟩
  have hinε : ∀ y, y ∉ S → (∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c y d) →
      y ∈ T → Misses ends s c y ε := by
    rintro y hyS ⟨d, hd, hyd⟩ hyT
    rcases hd with (rfl | ⟨w', hw', hw'd⟩) | rfl
    · exact absurd hyd (hnoα y hyT)
    · exact (hel y hyT w' (hST hw') (fun h' => hyS (h' ▸ hw')) d hyd hw'd).elim
    · exact hyd
  have hnotin : ∀ y, y ∉ S → (∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c y d) →
      y ∉ layer ends s c W r' := fun y hyS hm hy =>
    hstop p q M lx Lx r' hP hp0 hlxL hLM havoid hFe hearsI hnoα hpLT hlast hE hr' hmin
      ⟨y, hy, hinε y hyS hm (layer_subset_clo W r' hy)⟩
  have hα'ε : α' ≠ ε := fun h' =>
    hstop p q M lx Lx r' hP hp0 hlxL hLM havoid hFe hearsI hnoα hpLT hlast hE hr' hmin ⟨p Lx, hr', h' ▸ hα'⟩
  have hωS' : ω ∉ layer ends s c W r' := hnotin ω hωS ⟨dω, hdω, hωd⟩
  have huS' : u ∉ layer ends s c W r' := hnotin u huS ⟨a, ha, hua⟩
  have hvS' : v ∉ layer ends s c W r' := hnotin v hvS ⟨b, hb, hvb⟩
  -- the two swaps at the exit vertex
  obtain ⟨c₂, hc₂p, hAt₂, hIn₂, hx'α₂, hnoα'₂, huniq₂, -, hJ1, hE1T, hcol₂, hπout₂, hmiss₂,
    hx'same₂, hchg₂⟩ := exit_swap_two hc hloop hcl hel hzT hzπ hπα hα'α hα'π hnoα hE hα'
  have hAt₂' : AgreeAt ends s c c₂ (T.erase (p Lx)) := hAt₂
  have hzE : z ∈ T.erase (p Lx) := mem_erase.mpr ⟨hzx', hzT⟩
  have hzπ₂ : Misses ends s c₂ z π := (hAt₂'.misses_iff hzE π).mp hzπ
  have hπuniq₂ : ∀ w ∈ T, Misses ends s c₂ w π → w = z := by
    intro w hw hwπ
    by_cases hwx : w = p Lx
    · subst hwx
      have := (hx'same₂ π hα'π.symm hπα).mp hwπ
      exact absurd (hel _ hpLT z hzT hzx'.symm π this hzπ) id
    · have hwπ' := (hAt₂'.misses_iff (mem_erase.mpr ⟨hwx, hw⟩) π).mpr hwπ
      by_contra hwz
      exact hel w hw z hzT hwz π hwπ' hzπ
  -- the new chain and the third swap
  obtain ⟨c₃, p₂, q₂, M₂, L₂, hc₃p, hA₃, hP₂, hM₂, hp₂0, hend₂, hL₂1, hL₂M, -, -, haft₂,
    hcol₃, hmiss₃, he₃, hchg₃⟩ :=
    new_chain_swap hc₂p hloop hα'π.symm hzT hzπ₂ hπuniq₂ hnoα'₂ huniq₂ hJ1 hpLT hE1T
  have hAt : AgreeAt ends s c c₃ (T.erase (p Lx)) :=
    hAt₂'.trans hA₃ _ Subset.rfl (erase_subset _ _)
  have hIn : AgreeIn ends s c c₃ T := hIn₂.trans hA₃.agreeIn
  have hx'α₃ : Misses ends s c₃ (p Lx) α := (hA₃.misses_iff hpLT α).mp hx'α₂
  -- the frozen colours are not touched
  have notFz : ∀ x : Fin k, (x = π ∨ x = α' ∨ x = α) → x ∉ insert ε Fm := by
    rintro x (rfl | rfl | rfl) hx <;> rcases mem_insert.mp hx with h' | h'
    · exact hπε h'
    · exact hπFm h'
    · exact hα'ε h'
    · exact hα'Fm h'
    · exact hαε h'
    · exact hαFm h'
  have hfr₂ : FrozenOn ends s c c₂ (insert ε Fm) := by
    intro i hi hcolI
    by_contra hne
    obtain ⟨hc1, hc2, -⟩ := hchg₂ i hi (Ne.symm hne)
    rcases hcolI with h' | h'
    · exact notFz _ hc1 h'
    · exact notFz _ hc2 h'
  have hfr₃ : FrozenOn ends s c₂ c₃ (insert ε Fm) := by
    intro i hi hcolI
    by_contra hne
    obtain ⟨hc1, hc2⟩ := hchg₃ i hi (Ne.symm hne)
    rcases hcolI with h' | h'
    · exact notFz _ (hc1.imp_right Or.inl) h'
    · exact notFz _ (hc2.imp_right Or.inl) h'
  have hfr : FrozenOn ends s c c₃ (insert ε Fm) := hfr₂.trans hfr₃
  have hrr' : r < r' := by
    by_contra hle
    push Not at hle
    exact hx'S (hSeq ▸ layer_mono W hle hr')
  have hSE : S ⊆ T.erase (p Lx) := fun w hw =>
    mem_erase.mpr ⟨fun h' => hx'S (h' ▸ hw), hST hw⟩
  have hr : AgreeAt ends s c c₃ (layer ends s c W (r' - 1)) := hAt.mono fun w hw =>
    mem_erase.mpr ⟨fun h' => hmin (r' - 1) (by omega) (h' ▸ hw), layer_subset_clo W (r' - 1) hw⟩
  set S' := layer ends s c₃ W r' with hS'def
  have hS' : S' = layer ends s c W r' := layer_congr hr r' (by omega)
  have hSS' : S ⊆ S' := hS' ▸ hSeq ▸ layer_mono W hrr'.le
  have hS'T : S' ⊆ T := hS' ▸ layer_subset_clo W r'
  have hx'S' : p Lx ∈ S' := hS' ▸ hr'
  -- the stage, the admissibility and the levels under `c₃`
  have hAgT₀ : AgreeAt ends s c c₃ T₀ := hAt.mono (hT₀S.trans hSE)
  have hAgLj : AgreeAt ends s c c₃ (L j) := hAt.mono (hLjS.trans hSE)
  have hst₃ : stage ends s c₃ e α₀ δ n = T₀ :=
    stage_eq_of_agree_adm hc hloop hadm.lower hEU hAgT₀ n le_rfl
  have hadm₃ : Adm ends s e c₃ α₀ (n + 1) := hadm.of_agreeAt' hAgT₀
  have hclT₀ : Closed ends s c T₀ := stage_closed n
  have hclT₀' : Closed ends s c₃ T₀ := by rw [← hst₃]; exact stage_closed n
  have hz₀α₃ : Misses ends s c₃ z₀ α₀ := (hAgT₀.misses_iff hz₀ α₀).mp hz₀α
  have hT₀T : T₀ ⊆ T := hT₀S.trans hST
  -- every stage-`n` exit under `c₃` starts where one starts under `c`
  have hEx : ∀ (y : ℕ → V) (h : ℕ → ι) (M' : ℕ), IsExit ends s c₃ α₀ (δ n) T₀ y h M' →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ), IsExit ends s c α₀ (δ n) T₀ y₁ h₁ M₁ ∧
        y₁ 0 = y 0 := by
    by_cases hA : α' = δ n
    · -- the ears lie in `T`, where nothing changes
      have hears : EarsIn ends s c α₀ (δ n) T₀ T :=
        earsIn_of_closed hT₀T hcl (hT₀T hz₀) hpLT hz₀α (hA ▸ hα')
      exact exitStart_of_earsIn hc hloop hc₃p hclT₀ hclT₀' ⟨z₀, hz₀, hz₀α⟩ hαδ hAgT₀
        (hIn.cols _ _) hears
    by_cases hB : α = δ n
    · -- the ears lie in `Z`, which the swapped exit path avoids
      obtain ⟨Z, -, hearsZ, hZav⟩ := hearsI hB
      have hcols : AgreeCols ends s c c₃ Z α₀ (δ n) := by
        intro i hi h1 h2 hcolI
        have h21 : c₂ i = c i := by
          by_contra hne
          obtain ⟨hc1, -, hpath⟩ := hchg₂ i hi hne
          rcases hpath with h' | h' | ⟨hE1, hE2⟩
          · rcases hcolI with h'' | h''
            · exact hπα₀ (h'.symm.trans h'')
            · exact hπδ (h'.symm.trans h'')
          · rcases hcolI with h'' | h''
            · exact hα'α₀ (h'.symm.trans h'')
            · exact hA (h'.symm.trans h'')
          · obtain ⟨l, hl, hl'⟩ := mem_pathSet.mp hE1
            obtain ⟨l', hl'M, hl''⟩ := mem_pathSet.mp hE2
            have key : ∀ t, 1 ≤ t → t ≤ M - Lx → p (Lx + t) ∉ Z := fun t ht1 ht2 =>
              hZav (Lx + t) (by omega) (by omega) (fun l₀ h₁ h₂ => hlast l₀ (by omega) h₂)
            rcases Nat.eq_zero_or_pos l with rfl | hl0
            · rcases Nat.eq_zero_or_pos l' with rfl | hl0'
              · exact hloop i (hl'.symm.trans hl'')
              · exact key l' hl0' hl'M (by rw [show p (Lx + l') = _ from hl'']; exact h2)
            · exact key l hl0 hl (by rw [show p (Lx + l) = _ from hl']; exact h1)
        have h32 : c₃ i = c₂ i := by
          by_contra hne
          obtain ⟨hc2, -⟩ := hchg₃ i hi hne
          rw [h21] at hc2
          rcases hc2 with h' | h' <;> rcases hcolI with h'' | h''
          · exact hπα₀ (h'.symm.trans h'')
          · exact hπδ (h'.symm.trans h'')
          · exact hα'α₀ (h'.symm.trans h'')
          · exact hA (h'.symm.trans h'')
        exact (h32.trans h21).symm
      exact exitStart_of_earsIn hc hloop hc₃p hclT₀ hclT₀' ⟨z₀, hz₀, hz₀α⟩ hαδ hAgT₀ hcols hearsZ
    · -- neither colour is `δ n`: the colours `α₀`, `δ n` are not touched
      have hS₂ : SameOn ends s c c₂ α₀ (δ n) := by
        intro i hi hcolI
        by_contra hne
        obtain ⟨hc1, hc2, -⟩ := hchg₂ i hi (Ne.symm hne)
        have bad : ∀ x : Fin k, (x = π ∨ x = α' ∨ x = α) → x ≠ α₀ ∧ x ≠ δ n := by
          rintro x (rfl | rfl | rfl)
          · exact ⟨hπα₀, hπδ⟩
          · exact ⟨hα'α₀, hA⟩
          · exact ⟨hαα₀, hB⟩
        rcases hcolI with h' | h' | h' | h'
        · exact (bad _ hc1).1 h'
        · exact (bad _ hc1).2 h'
        · exact (bad _ hc2).1 h'
        · exact (bad _ hc2).2 h'
      have hS₃ : SameOn ends s c₂ c₃ α₀ (δ n) := by
        intro i hi hcolI
        by_contra hne
        obtain ⟨hc1, hc2⟩ := hchg₃ i hi (Ne.symm hne)
        have bad : ∀ x : Fin k, (x = π ∨ x = α') → x ≠ α₀ ∧ x ≠ δ n := by
          rintro x (rfl | rfl)
          · exact ⟨hπα₀, hπδ⟩
          · exact ⟨hα'α₀, hA⟩
        rcases hcolI with h' | h' | h' | h'
        · exact (bad _ hc1).1 h'
        · exact (bad _ hc1).2 h'
        · exact (bad _ hc2).1 h'
        · exact (bad _ hc2).2 h'
      exact fun y h M' hF => ⟨y, h, M', hF.of_sameOn (hS₂.trans hS₃).symm, rfl⟩
  have hlev₃ : IsLevels ends s c₃ e α₀ δ n L w j :=
    hlev.of_agree hc hloop hc₃p hst₃ hAgLj ⟨z₀, hz₀, hz₀α⟩ hαδ hEx
  have hstep₃ : EarStep ends s c₃ α₀ (δ n) (stage ends s c₃ e α₀ δ n) (L j) (w j) := by
    rw [hst₃]
    exact hstep.of_agree hc hloop hc₃p (hlev.stage_subset j le_rfl) hclT₀ hclT₀' hAgLj
      ⟨z₀, hz₀, hz₀α⟩ hαδ hEx
  -- allowed colours
  have hallowed : ∀ d, (Allowed ends s c S α d ∨ d = π ∨ d = α' ∨ d = α) →
      Allowed ends s c₃ S' α' d := by
    rintro d (hA | rfl | rfl | rfl)
    · rcases hA with rfl | ⟨w, hw, hwd⟩
      · exact Or.inr ⟨p Lx, hx'S', hx'α₃⟩
      · have hwE : w ∈ T.erase (p Lx) := mem_erase.mpr ⟨fun h' => hx'S (h' ▸ hw), hST hw⟩
        exact Or.inr ⟨w, hSS' hw, (hAt.misses_iff hwE d).mp hwd⟩
    · exact Or.inr ⟨z, hSS' hzS, (hAt.misses_iff hzE _).mp hzπ⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨p Lx, hx'S', hx'α₃⟩
  have hcolF : ∀ i ∈ H, i ∈ s → c i ≠ α' := by
    intro i hiF hi hci
    rcases hcol i hiF hi with (h' | ⟨w, hw, hwd⟩) | h'
    · exact hα'α (hci.symm.trans h')
    · exact hel w (hST hw) (p Lx) hpLT (fun h' => hx'S (h' ▸ hw)) α' (hci ▸ hwd) hα'
    · exact hα'ε (hci.symm.trans h')
  have hmissT₀ : ∀ x d, Misses ends s c x d → Allowed ends s c S α d →
      ∃ d', Allowed ends s c₃ S' α' d' ∧ Misses ends s c₃ x d' := by
    intro x d hxd hd
    obtain ⟨d₁, hd₁, hx₁⟩ := hmiss₂ x d hxd
    obtain ⟨d₂, hd₂, hx₂⟩ := hmiss₃ x d₁ hx₁
    refine ⟨d₂, hallowed d₂ ?_, hx₂⟩
    rcases hd₂ with h2 | h2 | h2
    · rcases hd₁ with h1 | h1 | h1 | h1
      · exact Or.inl (by rw [h2, h1]; exact hd)
      · exact Or.inr (Or.inl (h2.trans h1))
      · exact Or.inr (Or.inr (Or.inl (h2.trans h1)))
      · exact Or.inr (Or.inr (Or.inr (h2.trans h1)))
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h2))
  have hmissT : ∀ x d, Misses ends s c x d → (Allowed ends s c S α d ∨ d = ε) →
      ∃ d', (Allowed ends s c₃ S' α' d' ∨ d' = ε) ∧ Misses ends s c₃ x d' := by
    rintro x d hxd (hd | rfl)
    · obtain ⟨d', hd', h'⟩ := hmissT₀ x d hxd hd
      exact ⟨d', Or.inl hd', h'⟩
    · exact ⟨d, Or.inr rfl, (hfr.misses_iff x (mem_insert_self _ _)).mp hxd⟩
  -- the colours other than `π`, `α'`, `α` are not touched
  have hfrd : ∀ d, d ≠ π → d ≠ α' → d ≠ α → FrozenOn ends s c c₃ {d} := by
    intro d h1 h2 h3
    have nz : ∀ x : Fin k, (x = π ∨ x = α' ∨ x = α) → x ∉ ({d} : Finset (Fin k)) := by
      rintro x (rfl | rfl | rfl) hx <;> rw [mem_singleton] at hx
      · exact h1 hx.symm
      · exact h2 hx.symm
      · exact h3 hx.symm
    have f2 : FrozenOn ends s c c₂ {d} := by
      intro i hi hcolI
      by_contra hne
      obtain ⟨hc1, hc2, -⟩ := hchg₂ i hi (Ne.symm hne)
      rcases hcolI with h' | h'
      · exact nz _ hc1 h'
      · exact nz _ hc2 h'
    have f3 : FrozenOn ends s c₂ c₃ {d} := by
      intro i hi hcolI
      by_contra hne
      obtain ⟨hc1, hc2⟩ := hchg₃ i hi (Ne.symm hne)
      rcases hcolI with h' | h'
      · exact nz _ (hc1.imp_right Or.inl) h'
      · exact nz _ (hc2.imp_right Or.inl) h'
    exact f2.trans f3
  -- the uniqueness of the stage-`n` exit start under `c`
  have huniqc : ∀ (y y' : ℕ → V) (h h' : ℕ → ι) (N N' : ℕ),
      IsExit ends s c α₀ (δ n) T₀ y h N → IsExit ends s c α₀ (δ n) T₀ y' h' N' → y 0 = y' 0 :=
    fun y y' h h' N N' hF hF' => exit_start_eq hc hEUn hadm.lower ⟨z₀, hz₀, hz₀α⟩ hF hF'
  refine ⟨c₃, S', α', ⟨hc₃p, hadm₃, ⟨z₀, by rw [hst₃]; exact hz₀, hz₀α₃⟩, hlev₃, hstep₃,
    ⟨r', rfl⟩, hSS' hzS, (hAt.misses_iff hzE π).mp hzπ, hα'π.symm, hα'α₀, hSS' ha₁, hSS' ha₂,
    hS' ▸ huS', hS' ▸ hvS', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_⟩
  · intro i hiF hi
    rcases hcol₃ i with h' | h' | h'
    · rcases hcol₂ i with h'' | h'' | h'' | h''
      · rcases hcol i hiF hi with hA | hE
        · exact Or.inl (hallowed _ (Or.inl (by rw [h', h'']; exact hA)))
        · exact Or.inr (by rw [h', h'']; exact hE)
      · exact Or.inl (hallowed _ (Or.inr (Or.inl (h'.trans h''))))
      · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inl (h'.trans h'')))))
      · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inr (h'.trans h'')))))
    · exact Or.inl (hallowed _ (Or.inr (Or.inl h')))
    · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inl h'))))
  · obtain ⟨d', hd', hud'⟩ := hmissT u a hua ha
    exact ⟨d', hd', hud'⟩
  · obtain ⟨d', hd', hvd'⟩ := hmissT v b hvb hb
    exact ⟨d', hd', hvd'⟩
  · refine ⟨p₂, q₂, M₂, L₂ - 1, hP₂, hM₂, hp₂0, hend₂, fun l hl hlM h' =>
      haft₂ l (by omega) hlM (hS'T h'), ?_, ?_⟩
    · intro i hiF hi hci
      have hπT : c₂ i = π → (ends i).1 ∈ T := by
        intro hπ
        by_contra h1
        exact hcolF i hiF hi (hπout₂ i hi hπ h1)
      have hnin : ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) := by
        rintro ⟨h1, h2⟩
        exact hcolF i hiF hi ((hIn i hi h1 h2).trans hci)
      obtain ⟨l, hl, hlM, hql⟩ := he₃ i hi hci hπT hnin
      exact ⟨l, by omega, hlM, hql⟩
    · intro hA
      refine ⟨T, by rw [hst₃]; exact hT₀T, ?_, fun l hl hlM _ h' => haft₂ l (by omega) hlM h'⟩
      rw [hst₃]
      have hears : EarsIn ends s c α₀ (δ n) T₀ T :=
        earsIn_of_closed hT₀T hcl (hT₀T hz₀) hpLT hz₀α (hA ▸ hα')
      have hel₃ : Elementary ends s c₃ T₀ := by
        have := helSt c₃ hc₃p hadm₃
        rwa [hst₃] at this
      exact EarsIn.transfer hc hloop hc₃p hT₀T hclT₀ hclT₀' hel₃ hz₀ hz₀α hαδ hAgT₀
        (hIn.cols _ _) hears huniqc
  · exact hα'ε
  · exact hα'Fm
  · intro d hd
    obtain ⟨rd, hrS, hrd⟩ := hFmS d hd
    have hrE : rd ∈ T.erase (p Lx) := mem_erase.mpr ⟨fun h' => hx'S (h' ▸ hrS), hST hrS⟩
    exact ⟨rd, hSS' hrS, (hAt.misses_iff hrE d).mp hrd⟩
  · exact hfrz.trans hfr
  · exact hS' ▸ hωS'
  · by_cases hΩ' : Ω
    · obtain ⟨hdα, hdπ⟩ := hΩ hΩ'
      rcases hdω with (rfl | ⟨y, hy, hyd⟩) | rfl
      · exact absurd rfl hdα
      · have hdα' : dω ≠ α' := fun h' =>
          hel _ hpLT y (hST hy) (fun h'' => hx'S (h'' ▸ hy)) α' hα' (h' ▸ hyd)
        have hF := hfrd dω hdπ hdα' hdα
        exact ⟨dω, Or.inl (Or.inr ⟨y, hSS' hy, (hF.misses_iff y (mem_singleton_self _)).mp hyd⟩),
          (hF.misses_iff ω (mem_singleton_self _)).mp hωd, fun _ => ⟨hdα', hdπ⟩,
          fun h'' => absurd hΩ' h''⟩
      · exact ⟨dω, Or.inr rfl, (hfr.misses_iff ω (mem_insert_self _ _)).mp hωd,
          fun _ => ⟨fun h' => hα'ε h'.symm, fun h' => hπε h'.symm⟩, fun h'' => absurd hΩ' h''⟩
    · have hdA : Allowed ends s c S α dω := hdω.resolve_right (hΩn hΩ')
      obtain ⟨d', hd', h'⟩ := hmissT₀ ω dω hωd hdA
      refine ⟨d', Or.inl hd', h', fun h'' => absurd h'' hΩ', fun _ hd'ε => ?_⟩
      rcases hd' with h1 | ⟨y, hy, hyd⟩
      · exact hα'ε (h1.symm.trans hd'ε)
      · have hyε : Misses ends s c y ε :=
          (hfr.misses_iff y (mem_insert_self _ _)).mpr (hd'ε ▸ hyd)
        exact hstop p q M lx Lx r' hP hp0 hlxL hLM havoid hFe hearsI hnoα hpLT hlast hE hr' hmin
          ⟨y, hS' ▸ hy, hyε⟩
  · refine ⟨(Finset.ssubset_iff_of_subset hSS').mpr ⟨p Lx, hx'S', hx'S⟩, hS'T, ?_⟩
    intro p' q' M' L' hP' hp'0 hM' hend' hL'M hL'T hL'last
    obtain ⟨hMM, hpp⟩ := hP.eq_of_start_miss hc hP' (hp0.trans hp'0.symm) (hp0 ▸ hzπ) hM hM'
      hpM hend'
    have hLL : L' = Lx := by
      rcases lt_trichotomy L' Lx with hlt | heq | hgt
      · exact absurd (by rw [← hpp Lx hLM.le]; exact hpLT) (hL'last Lx hlt (by omega))
      · exact heq
      · exact absurd (by rw [hpp L' (by omega)]; exact hL'T) (hlast L' hgt (by omega))
    rw [hLL, ← hpp Lx hLM.le]
    exact hx'S'

/-- **One step of the frozen recursion on a level** (phase 1 of Lemma 4.6): the two tracked
paths `F₁`, `F₂` give the two boundary edges. -/
theorem FrzState.step [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hEUn : ExitUniq ends s e k n) (hαδ : α₀ ≠ δ n) (hπα₀ : π ≠ α₀) (hπδ : π ≠ δ n)
    (helSt : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) →
      Elementary ends s c' (stage ends s c' e α₀ δ n))
    (helLev : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) → ∀ L',
      IsLevels ends s c' e α₀ δ n L' w (j + 1) → Elementary ends s c' (L' (j + 1)))
    (huv : u ≠ v) (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) (hFH : F₁ ∪ F₂ ⊆ H) (hπε : π ≠ ε) (hπFm : π ∉ Fm)
    {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (hcont : ∀ i ∈ F₁ ∪ F₂, i ∈ s → c i = ε →
      ¬ IsBoundary ends (clo ends s c (insert (w j) (L j))) i)
    (hεT : ∀ x ∈ clo ends s c (insert (w j) (L j)), ¬ Misses ends s c x ε)
    (h : FrzState ends s e α₀ δ n L w j z π H a₁ a₂ u v ω ε Fm Ω c₀ c S α) :
    ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
      FrzState ends s e α₀ δ n L w j z π H a₁ a₂ u v ω ε Fm Ω c₀ c' S' α' ∧ S ⊂ S' ∧
        S' ⊆ clo ends s c (insert (w j) (L j)) ∧
        FrzExitIn ends s c π α z (clo ends s c (insert (w j) (L j))) S' := by
  obtain ⟨r, hSeq⟩ := h.pre
  have hST : S ⊆ clo ends s c (insert (w j) (L j)) := hSeq ▸ layer_subset_clo _ r
  have hel : Elementary ends s c (clo ends s c (insert (w j) (L j))) := by
    have := helLev c h.proper h.adm _ (h.levels.succ h.earStep)
    simpa using this
  obtain ⟨a, ha, hua⟩ := h.uMiss
  obtain ⟨b, hb, hvb⟩ := h.vMiss
  obtain ⟨huT, hvT, hnoα, ⟨i₁, hi₁F, hi₁s, hb₁, hc₁⟩, ⟨i₂, hi₂F, hi₂s, hb₂, hc₂⟩⟩ :=
    two_alpha_boundary_frz (clo_closed _) hel hST h.a₁S h.a₂S hR₁ hR₂
      (fun i hiF hi hbd => (h.col i (hFH hiF) hi).resolve_right fun hε => hcont i hiF hi hε hbd)
      h.uS h.vS huv (fun hu => ha.resolve_right fun hε => hεT u hu (hε ▸ hua))
      (fun hv => hb.resolve_right fun hε => hεT v hv (hε ▸ hvb)) hua hvb
  have hωT : ω ∉ clo ends s c (insert (w j) (L j)) := by
    intro hω
    obtain ⟨dω, hdω, hωd, -, -⟩ := h.ωMiss
    rcases hdω with (rfl | ⟨w', hw', hw'd⟩) | rfl
    · exact hnoα ω hω hωd
    · exact hel ω hω w' (hST hw') (fun h' => h.ωS (h' ▸ hw')) dω hωd hw'd
    · exact hεT ω hω hωd
  exact h.advance hloop hdeg hEU hEUn hαδ hπα₀ hπδ helSt helLev hπε hπFm hnoα
    (fun _ _ _ _ _ r' _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨x, hx, hxε⟩ =>
      hεT x (layer_subset_clo _ r' hx) hxε)
    (hFH (mem_union_left _ hi₁F)) (hFH (mem_union_right _ hi₂F)) hi₁s hi₂s hb₁ hb₂ hc₁ hc₂
    (fun h12 => Finset.disjoint_left.mp hdisj hi₁F (h12 ▸ hi₂F))

/-- **Running the frozen recursion** while a continuation condition (implying the hypotheses of
the step) holds ends in a state violating it. -/
theorem FrzState.run [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hEUn : ExitUniq ends s e k n) (hαδ : α₀ ≠ δ n) (hπα₀ : π ≠ α₀) (hπδ : π ≠ δ n)
    (helSt : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) →
      Elementary ends s c' (stage ends s c' e α₀ δ n))
    (helLev : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) → ∀ L',
      IsLevels ends s c' e α₀ δ n L' w (j + 1) → Elementary ends s c' (L' (j + 1)))
    (huv : u ≠ v) (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) (hFH : F₁ ∪ F₂ ⊆ H) (hπε : π ≠ ε) (hπFm : π ∉ Fm)
    (Cont : (ι → Fin k) → Finset V → Fin k → Prop)
    (hCont : ∀ c S α, FrzState ends s e α₀ δ n L w j z π H a₁ a₂ u v ω ε Fm Ω c₀ c S α →
      Cont c S α →
      (∀ i ∈ F₁ ∪ F₂, i ∈ s → c i = ε →
        ¬ IsBoundary ends (clo ends s c (insert (w j) (L j))) i) ∧
      ∀ x ∈ clo ends s c (insert (w j) (L j)), ¬ Misses ends s c x ε)
    {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : FrzState ends s e α₀ δ n L w j z π H a₁ a₂ u v ω ε Fm Ω c₀ c S α) :
    ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
      FrzState ends s e α₀ δ n L w j z π H a₁ a₂ u v ω ε Fm Ω c₀ c' S' α' ∧ ¬ Cont c' S' α' := by
  suffices key : ∀ N, ∀ (c : ι → Fin k) (S : Finset V) (α : Fin k),
      Fintype.card V - S.card ≤ N →
      FrzState ends s e α₀ δ n L w j z π H a₁ a₂ u v ω ε Fm Ω c₀ c S α →
      ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
        FrzState ends s e α₀ δ n L w j z π H a₁ a₂ u v ω ε Fm Ω c₀ c' S' α' ∧
          ¬ Cont c' S' α' from key _ c S α le_rfl h
  intro N
  induction N with
  | zero =>
    intro c S α hN hS
    by_cases hC : Cont c S α
    · obtain ⟨h1, h2⟩ := hCont c S α hS hC
      obtain ⟨c', S', α', hS', hlt, -⟩ :=
        hS.step hloop hdeg hEU hEUn hαδ hπα₀ hπδ helSt helLev huv hR₁ hR₂ hdisj hFH hπε hπFm h1 h2
      have h3 := Finset.card_lt_card hlt
      have h4 := Finset.card_le_univ S'
      omega
    · exact ⟨c, S, α, hS, hC⟩
  | succ N ih =>
    intro c S α hN hS
    by_cases hC : Cont c S α
    · obtain ⟨h1, h2⟩ := hCont c S α hS hC
      obtain ⟨c', S', α', hS', hlt, -⟩ :=
        hS.step hloop hdeg hEU hEUn hαδ hπα₀ hπδ helSt helLev huv hR₁ hR₂ hdisj hFH hπε hπFm h1 h2
      have h3 := Finset.card_lt_card hlt
      exact ih c' S' α' (by omega) hS'
    · exact ⟨c, S, α, hS, hC⟩

end GoldbergSeymour

-- Source module GoldbergSeymour.StageFrz
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's recursion on a stage with frozen colours (Lemma 4.6, stage version)

`FrzStateS` is `A3State` (Jing's recursion on stage `j`, prefix a layer of `Wset j`) with a
tracked edge set `H`, frozen colours `insert ε Fm` (`FrozenOn c₀ c`), and a tracked vertex `ω`,
exactly as `FrzState` is `LevelA3State` with these additions. The stage version needs no ear
invariant: all `α₀`/`δ (j - 1)` paths of stage `j - 1` lie in stage `j`, where nothing changes.
`FrzStateS.advance` is the core step, with the stop hook `FrzStopS` (Jing's stopping rule).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}

/-- The stop hook of `FrzStateS.advance`. -/
def FrzStopS (ends : ι → V × V) (s : Finset ι) (e : ι) (α₀ : Fin k) (δ : ℕ → Fin k) (j : ℕ)
    (c : ι → Fin k) (π α : Fin k) (z : V) (H : Finset ι) (S : Finset V) (ε : Fin k) : Prop :=
  ∀ (p : ℕ → V) (q : ℕ → ι) (M lx Lx r' : ℕ), IsChainPath ends s c π α p q M →
    p 0 = z → lx < Lx → Lx < M → (∀ l, lx < l → l ≤ M → p l ∉ S) →
    (∀ i ∈ H, i ∈ s → c i = α → ∃ l, lx < l ∧ l ≤ M ∧ q l = i) →
    (∀ x ∈ stage ends s c e α₀ δ j, ¬ Misses ends s c x α) →
    p Lx ∈ stage ends s c e α₀ δ j →
    (∀ n', Lx < n' → n' ≤ M → p n' ∉ stage ends s c e α₀ δ j) →
    IsExit ends s c π α (stage ends s c e α₀ δ j) (fun n' => p (Lx + n'))
      (fun n' => q (Lx + n')) (M - Lx) →
    p Lx ∈ layer ends s c (Wset ends s c e α₀ δ j) r' →
    (∀ m < r', p Lx ∉ layer ends s c (Wset ends s c e α₀ δ j) m) →
    (∃ x ∈ layer ends s c (Wset ends s c e α₀ δ j) r', Misses ends s c x ε) → False

/-- The invariants of Jing's recursion on a stage, with frozen colours `ε` and `Fm`. -/
structure FrzStateS (ends : ι → V × V) (s : Finset ι) (e : ι) (α₀ : Fin k) (δ : ℕ → Fin k)
    (j : ℕ) (z : V) (π : Fin k) (H : Finset ι) (a₁ a₂ u v ω : V) (ε : Fin k)
    (Fm : Finset (Fin k)) (Ω : Prop) (c₀ : ι → Fin k) (c : ι → Fin k) (S : Finset V) (α : Fin k) :
    Prop where
  proper : ProperOn ends s c
  adm : Adm ends s e c α₀ j
  pre : ∃ r, S = layer ends s c (Wset ends s c e α₀ δ j) r
  zS : z ∈ S
  zπ : Misses ends s c z π
  πα : π ≠ α
  a₁S : a₁ ∈ S
  a₂S : a₂ ∈ S
  uS : u ∉ S
  vS : v ∉ S
  col : ∀ i ∈ H, i ∈ s → Allowed ends s c S α (c i) ∨ c i = ε
  uMiss : ∃ a, (Allowed ends s c S α a ∨ a = ε) ∧ Misses ends s c u a
  vMiss : ∃ b, (Allowed ends s c S α b ∨ b = ε) ∧ Misses ends s c v b
  chainE : ∃ (p : ℕ → V) (q : ℕ → ι) (M lx : ℕ), IsChainPath ends s c π α p q M ∧ 1 ≤ M ∧
    p 0 = z ∧ MissAB ends s c π α (p M) ∧ (∀ l, lx < l → l ≤ M → p l ∉ S) ∧
    (∀ i ∈ H, i ∈ s → c i = α → ∃ l, lx < l ∧ l ≤ M ∧ q l = i)
  αε : α ≠ ε
  αFm : α ∉ Fm
  FmS : ∀ d ∈ Fm, ∃ r ∈ S, Misses ends s c r d
  frozen : FrozenOn ends s c₀ c (insert ε Fm)
  ωS : ω ∉ S
  ωMiss : ∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c ω d ∧ (Ω → d ≠ α ∧ d ≠ π) ∧
    (¬ Ω → d ≠ ε)

variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ}
  {z : V} {π : Fin k} {H F₁ F₂ : Finset ι} {a₁ a₂ u v ω : V} {ε : Fin k} {Fm : Finset (Fin k)}
  {Ω : Prop} {c₀ : ι → Fin k}

set_option maxHeartbeats 3000000 in
/-- **The core of one step of the frozen recursion on a stage.** -/
theorem FrzStateS.advance [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    (hπε : π ≠ ε) (hπFm : π ∉ Fm) {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm Ω c₀ c S α)
    (hnoα : ∀ x ∈ stage ends s c e α₀ δ j, ¬ Misses ends s c x α)
    (hstop : FrzStopS ends s e α₀ δ j c π α z H S ε)
    {i₁ i₂ : ι} (hi₁F : i₁ ∈ H) (hi₂F : i₂ ∈ H)
    (hi₁s : i₁ ∈ s) (hi₂s : i₂ ∈ s) (hb₁ : IsBoundary ends (stage ends s c e α₀ δ j) i₁)
    (hb₂ : IsBoundary ends (stage ends s c e α₀ δ j) i₂) (hc₁ : c i₁ = α)
    (hc₂ : c i₂ = α) (hne12 : i₁ ≠ i₂) :
    ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm Ω c₀ c' S' α' ∧ S ⊂ S' ∧
        S' ⊆ stage ends s c e α₀ δ j ∧
        FrzExitIn ends s c π α z (stage ends s c e α₀ δ j) S' := by
  obtain ⟨hc, hadm, ⟨r, hSeq⟩, hzS, hzπ, hπα, ha₁, ha₂, huS, hvS, hcol, ⟨a, ha, hua⟩,
    ⟨b, hb, hvb⟩, ⟨p, q, M, lx, hP, hM, hp0, hpM, havoid, hFe⟩, hαε, hαFm, hFmS, hfrz, hωS,
    ⟨dω, hdω, hωd, hΩ, hΩn⟩⟩ := h
  set W := Wset ends s c e α₀ δ j with hWdef
  set T := stage ends s c e α₀ δ j with hTdef
  have hST : S ⊆ T := hSeq ▸ layer_Wset_subset_stage j r
  have hcl : Closed ends s c T := stage_closed j
  have hel : Elementary ends s c T := elementary_stage hloop hdeg hno he hNB hc hadm hjn
  have hzT : z ∈ T := hST hzS
  obtain ⟨l₁, hl₁, hl₁M, hq₁⟩ := hFe i₁ hi₁F hi₁s hc₁
  obtain ⟨l₂, hl₂, hl₂M, hq₂⟩ := hFe i₂ hi₂F hi₂s hc₂
  obtain ⟨Lx, hlxL, hLM, hpLT, hlast, hE⟩ :=
    exists_exit_after hel hP hM (hp0 ▸ hzT) (hp0 ▸ hzπ) hpM hnoα hl₁ hl₁M hl₂ hl₂M
      (hq₁ ▸ hb₁) (hq₂ ▸ hb₂) (by rw [hq₁, hq₂]; exact hne12)
  have hx'S : p Lx ∉ S := havoid Lx hlxL hLM.le
  have hzx' : z ≠ p Lx := fun h' => hx'S (h' ▸ hzS)
  obtain ⟨α', hα'⟩ := exists_misses hdeg s c (p Lx)
  have hα'π : α' ≠ π := fun h' => hel _ hpLT z hzT hzx'.symm α' hα' (h' ▸ hzπ)
  have hα'α : α' ≠ α := fun h' => hnoα _ hpLT (h' ▸ hα')
  have hα'Fm : α' ∉ Fm := fun h' => by
    obtain ⟨rd, hrS, hrd⟩ := hFmS α' h'
    exact hel _ hpLT rd (hST hrS) (fun h'' => hx'S (h'' ▸ hrS)) α' hα' hrd
  -- the rank of the new exit vertex
  have hexr : ∃ m, p Lx ∈ layer ends s c W m := by
    have := hpLT
    rw [hTdef, stage_eq_clo_Wset] at this
    exact ⟨_, this⟩
  obtain ⟨r', hr', hmin⟩ :
      ∃ r', p Lx ∈ layer ends s c W r' ∧ ∀ m < r', p Lx ∉ layer ends s c W m :=
    ⟨Nat.find hexr, Nat.find_spec hexr, fun m hm => Nat.find_min hexr hm⟩
  have hinε : ∀ y, y ∉ S → (∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c y d) →
      y ∈ T → Misses ends s c y ε := by
    rintro y hyS ⟨d, hd, hyd⟩ hyT
    rcases hd with (rfl | ⟨w', hw', hw'd⟩) | rfl
    · exact absurd hyd (hnoα y hyT)
    · exact (hel y hyT w' (hST hw') (fun h' => hyS (h' ▸ hw')) d hyd hw'd).elim
    · exact hyd
  have hnotin : ∀ y, y ∉ S → (∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c y d) →
      y ∉ layer ends s c W r' := fun y hyS hm hy =>
    hstop p q M lx Lx r' hP hp0 hlxL hLM havoid hFe hnoα hpLT hlast hE hr' hmin
      ⟨y, hy, hinε y hyS hm (layer_Wset_subset_stage j r' hy)⟩
  have hα'ε : α' ≠ ε := fun h' =>
    hstop p q M lx Lx r' hP hp0 hlxL hLM havoid hFe hnoα hpLT hlast hE hr' hmin
      ⟨p Lx, hr', h' ▸ hα'⟩
  have hωS' : ω ∉ layer ends s c W r' := hnotin ω hωS ⟨dω, hdω, hωd⟩
  have huS' : u ∉ layer ends s c W r' := hnotin u huS ⟨a, ha, hua⟩
  have hvS' : v ∉ layer ends s c W r' := hnotin v hvS ⟨b, hb, hvb⟩
  -- the two swaps at the exit vertex
  obtain ⟨c₂, hc₂p, hAt₂, hIn₂, hx'α₂, hnoα'₂, huniq₂, -, hJ1, hE1T, hcol₂, hπout₂, hmiss₂,
    hx'same₂, hchg₂⟩ := exit_swap_two hc hloop hcl hel hzT hzπ hπα hα'α hα'π hnoα hE hα'
  have hAt₂' : AgreeAt ends s c c₂ (T.erase (p Lx)) := hAt₂
  have hzE : z ∈ T.erase (p Lx) := mem_erase.mpr ⟨hzx', hzT⟩
  have hzπ₂ : Misses ends s c₂ z π := (hAt₂'.misses_iff hzE π).mp hzπ
  have hπuniq₂ : ∀ w ∈ T, Misses ends s c₂ w π → w = z := by
    intro w hw hwπ
    by_cases hwx : w = p Lx
    · subst hwx
      have := (hx'same₂ π hα'π.symm hπα).mp hwπ
      exact absurd (hel _ hpLT z hzT hzx'.symm π this hzπ) id
    · have hwπ' := (hAt₂'.misses_iff (mem_erase.mpr ⟨hwx, hw⟩) π).mpr hwπ
      by_contra hwz
      exact hel w hw z hzT hwz π hwπ' hzπ
  -- the new chain and the third swap
  obtain ⟨c₃, p₂, q₂, M₂, L₂, hc₃p, hA₃, hP₂, hM₂, hp₂0, hend₂, hL₂1, hL₂M, -, -, haft₂,
    hcol₃, hmiss₃, he₃, hchg₃⟩ :=
    new_chain_swap hc₂p hloop hα'π.symm hzT hzπ₂ hπuniq₂ hnoα'₂ huniq₂ hJ1 hpLT hE1T
  have hAt : AgreeAt ends s c c₃ (T.erase (p Lx)) :=
    hAt₂'.trans hA₃ _ Subset.rfl (erase_subset _ _)
  have hIn : AgreeIn ends s c c₃ T := hIn₂.trans hA₃.agreeIn
  have hx'α₃ : Misses ends s c₃ (p Lx) α := (hA₃.misses_iff hpLT α).mp hx'α₂
  -- the frozen colours are not touched
  have notFz : ∀ x : Fin k, (x = π ∨ x = α' ∨ x = α) → x ∉ insert ε Fm := by
    rintro x (rfl | rfl | rfl) hx <;> rcases mem_insert.mp hx with h' | h'
    · exact hπε h'
    · exact hπFm h'
    · exact hα'ε h'
    · exact hα'Fm h'
    · exact hαε h'
    · exact hαFm h'
  have hfr₂ : FrozenOn ends s c c₂ (insert ε Fm) := by
    intro i hi hcolI
    by_contra hne
    obtain ⟨hc1, hc2, -⟩ := hchg₂ i hi (Ne.symm hne)
    rcases hcolI with h' | h'
    · exact notFz _ hc1 h'
    · exact notFz _ hc2 h'
  have hfr₃ : FrozenOn ends s c₂ c₃ (insert ε Fm) := by
    intro i hi hcolI
    by_contra hne
    obtain ⟨hc1, hc2⟩ := hchg₃ i hi (Ne.symm hne)
    rcases hcolI with h' | h'
    · exact notFz _ (hc1.imp_right Or.inl) h'
    · exact notFz _ (hc2.imp_right Or.inl) h'
  have hfr : FrozenOn ends s c c₃ (insert ε Fm) := hfr₂.trans hfr₃
  -- the new prefix
  have hrr' : r < r' := by
    by_contra hle
    push Not at hle
    exact hx'S (hSeq ▸ layer_mono W hle hr')
  have hWS : W ⊆ S := hSeq ▸ subset_layer W r
  have hYsub : 1 ≤ j → stage ends s c e α₀ δ (j - 1) ⊆ T.erase (p Lx) := by
    intro hj1 w hw
    have hwS : w ∈ S := hWS (stage_pred_subset_Wset hj1 hw)
    exact mem_erase.mpr ⟨fun h' => hx'S (h' ▸ hwS), hST hwS⟩
  have hr : AgreeAt ends s c c₃ (layer ends s c W (r' - 1)) := hAt.mono fun w hw =>
    mem_erase.mpr ⟨fun h' => hmin (r' - 1) (by omega) (h' ▸ hw),
      layer_Wset_subset_stage j (r' - 1) hw⟩
  set S' := layer ends s c₃ (Wset ends s c₃ e α₀ δ j) r' with hS'def
  have hS' : S' = layer ends s c W r' := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      exact layer_congr hr r' (by omega)
    · obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
      exact layer_wset_eq_of_agree hc hloop hc₃p hαE h7 hEU (hYsub hj1) hAt hIn hr r' (by omega)
  have hSS' : S ⊆ S' := hS' ▸ hSeq ▸ layer_mono W hrr'.le
  have hS'T : S' ⊆ T := hS' ▸ layer_Wset_subset_stage j r'
  have hx'S' : p Lx ∈ S' := hS' ▸ hr'
  -- allowed colours
  have hallowed : ∀ d, (Allowed ends s c S α d ∨ d = π ∨ d = α' ∨ d = α) →
      Allowed ends s c₃ S' α' d := by
    rintro d (hA | rfl | rfl | rfl)
    · rcases hA with rfl | ⟨w, hw, hwd⟩
      · exact Or.inr ⟨p Lx, hx'S', hx'α₃⟩
      · have hwE : w ∈ T.erase (p Lx) := mem_erase.mpr ⟨fun h' => hx'S (h' ▸ hw), hST hw⟩
        exact Or.inr ⟨w, hSS' hw, (hAt.misses_iff hwE d).mp hwd⟩
    · exact Or.inr ⟨z, hSS' hzS, (hAt.misses_iff hzE _).mp hzπ⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨p Lx, hx'S', hx'α₃⟩
  have hcolF : ∀ i ∈ H, i ∈ s → c i ≠ α' := by
    intro i hiF hi hci
    rcases hcol i hiF hi with (h' | ⟨w, hw, hwd⟩) | h'
    · exact hα'α (hci.symm.trans h')
    · exact hel w (hST hw) (p Lx) hpLT (fun h' => hx'S (h' ▸ hw)) α' (hci ▸ hwd) hα'
    · exact hα'ε (hci.symm.trans h')
  have hmissT₀ : ∀ x d, Misses ends s c x d → Allowed ends s c S α d →
      ∃ d', Allowed ends s c₃ S' α' d' ∧ Misses ends s c₃ x d' := by
    intro x d hxd hd
    obtain ⟨d₁, hd₁, hx₁⟩ := hmiss₂ x d hxd
    obtain ⟨d₂, hd₂, hx₂⟩ := hmiss₃ x d₁ hx₁
    refine ⟨d₂, hallowed d₂ ?_, hx₂⟩
    rcases hd₂ with h2 | h2 | h2
    · rcases hd₁ with h1 | h1 | h1 | h1
      · exact Or.inl (by rw [h2, h1]; exact hd)
      · exact Or.inr (Or.inl (h2.trans h1))
      · exact Or.inr (Or.inr (Or.inl (h2.trans h1)))
      · exact Or.inr (Or.inr (Or.inr (h2.trans h1)))
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h2))
  have hmissT : ∀ x d, Misses ends s c x d → (Allowed ends s c S α d ∨ d = ε) →
      ∃ d', (Allowed ends s c₃ S' α' d' ∨ d' = ε) ∧ Misses ends s c₃ x d' := by
    rintro x d hxd (hd | rfl)
    · obtain ⟨d', hd', h'⟩ := hmissT₀ x d hxd hd
      exact ⟨d', Or.inl hd', h'⟩
    · exact ⟨d, Or.inr rfl, (hfr.misses_iff x (mem_insert_self _ _)).mp hxd⟩
  -- the colours other than `π`, `α'`, `α` are not touched
  have hfrd : ∀ d, d ≠ π → d ≠ α' → d ≠ α → FrozenOn ends s c c₃ {d} := by
    intro d h1 h2 h3
    have nz : ∀ x : Fin k, (x = π ∨ x = α' ∨ x = α) → x ∉ ({d} : Finset (Fin k)) := by
      rintro x (rfl | rfl | rfl) hx <;> rw [mem_singleton] at hx
      · exact h1 hx.symm
      · exact h2 hx.symm
      · exact h3 hx.symm
    have f2 : FrozenOn ends s c c₂ {d} := by
      intro i hi hcolI
      by_contra hne
      obtain ⟨hc1, hc2, -⟩ := hchg₂ i hi (Ne.symm hne)
      rcases hcolI with h' | h'
      · exact nz _ hc1 h'
      · exact nz _ hc2 h'
    have f3 : FrozenOn ends s c₂ c₃ {d} := by
      intro i hi hcolI
      by_contra hne
      obtain ⟨hc1, hc2⟩ := hchg₃ i hi (Ne.symm hne)
      rcases hcolI with h' | h'
      · exact nz _ (hc1.imp_right Or.inl) h'
      · exact nz _ (hc2.imp_right Or.inl) h'
    exact f2.trans f3
  -- base and `α₀`
  have hadm₃ : Adm ends s e c₃ α₀ j := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · exact Or.inl hj0
    obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
    have hst0 : stage ends s c e α₀ δ 0 ⊆ T.erase (p Lx) :=
      (stage_mono (Nat.zero_le _)).trans (hYsub hj1)
    have hends : endsSet ends e ⊆ T.erase (p Lx) := (endsSet_subset_stage 0).trans hst0
    have hαE₃ : MissEnd ends s c₃ e α₀ := by
      rcases hαE with h' | h'
      · exact Or.inl ((hAt.misses_iff (hends (by simp [endsSet])) α₀).mp h')
      · exact Or.inr ((hAt.misses_iff (hends (by simp [endsSet])) α₀).mp h')
    have hbase : clo ends s c₃ (endsSet ends e) = clo ends s c (endsSet ends e) :=
      clo_congr (stage_closed 0) (endsSet_subset_stage 0) (hAt.mono hst0)
    exact Or.inr ⟨hαE₃, hbase ▸ h7⟩
  refine ⟨c₃, S', α', ⟨hc₃p, hadm₃, ⟨r', rfl⟩, hSS' hzS,
    (hAt.misses_iff hzE π).mp hzπ, hα'π.symm, hSS' ha₁, hSS' ha₂, hS' ▸ huS', hS' ▸ hvS',
    ?_, ?_, ?_, ?_, hα'ε, hα'Fm, ?_, hfrz.trans hfr, hS' ▸ hωS', ?_⟩, ?_⟩
  · intro i hiF hi
    rcases hcol₃ i with h' | h' | h'
    · rcases hcol₂ i with h'' | h'' | h'' | h''
      · rcases hcol i hiF hi with hA | hE'
        · exact Or.inl (hallowed _ (Or.inl (by rw [h', h'']; exact hA)))
        · exact Or.inr (by rw [h', h'']; exact hE')
      · exact Or.inl (hallowed _ (Or.inr (Or.inl (h'.trans h''))))
      · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inl (h'.trans h'')))))
      · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inr (h'.trans h'')))))
    · exact Or.inl (hallowed _ (Or.inr (Or.inl h')))
    · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inl h'))))
  · exact hmissT u a hua ha
  · exact hmissT v b hvb hb
  · refine ⟨p₂, q₂, M₂, L₂ - 1, hP₂, hM₂, hp₂0, hend₂, fun l hl hlM h' =>
      haft₂ l (by omega) hlM (hS'T h'), ?_⟩
    intro i hiF hi hci
    have hπT : c₂ i = π → (ends i).1 ∈ T := by
      intro hπ
      by_contra h1
      exact hcolF i hiF hi (hπout₂ i hi hπ h1)
    have hnin : ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) := by
      rintro ⟨h1, h2⟩
      exact hcolF i hiF hi ((hIn i hi h1 h2).trans hci)
    obtain ⟨l, hl, hlM, hql⟩ := he₃ i hi hci hπT hnin
    exact ⟨l, by omega, hlM, hql⟩
  · intro d hd
    obtain ⟨rd, hrS, hrd⟩ := hFmS d hd
    have hrE : rd ∈ T.erase (p Lx) := mem_erase.mpr ⟨fun h' => hx'S (h' ▸ hrS), hST hrS⟩
    exact ⟨rd, hSS' hrS, (hAt.misses_iff hrE d).mp hrd⟩
  · by_cases hΩ' : Ω
    · obtain ⟨hdα, hdπ⟩ := hΩ hΩ'
      rcases hdω with (rfl | ⟨y, hy, hyd⟩) | rfl
      · exact absurd rfl hdα
      · have hdα' : dω ≠ α' := fun h' =>
          hel _ hpLT y (hST hy) (fun h'' => hx'S (h'' ▸ hy)) α' hα' (h' ▸ hyd)
        have hF := hfrd dω hdπ hdα' hdα
        exact ⟨dω, Or.inl (Or.inr ⟨y, hSS' hy, (hF.misses_iff y (mem_singleton_self _)).mp hyd⟩),
          (hF.misses_iff ω (mem_singleton_self _)).mp hωd, fun _ => ⟨hdα', hdπ⟩,
          fun h'' => absurd hΩ' h''⟩
      · exact ⟨dω, Or.inr rfl, (hfr.misses_iff ω (mem_insert_self _ _)).mp hωd,
          fun _ => ⟨fun h' => hα'ε h'.symm, fun h' => hπε h'.symm⟩, fun h'' => absurd hΩ' h''⟩
    · have hdA : Allowed ends s c S α dω := hdω.resolve_right (hΩn hΩ')
      obtain ⟨d', hd', h'⟩ := hmissT₀ ω dω hωd hdA
      refine ⟨d', Or.inl hd', h', fun h'' => absurd h'' hΩ', fun _ hd'ε => ?_⟩
      rcases hd' with h1 | ⟨y, hy, hyd⟩
      · exact hα'ε (h1.symm.trans hd'ε)
      · have hyε : Misses ends s c y ε :=
          (hfr.misses_iff y (mem_insert_self _ _)).mpr (hd'ε ▸ hyd)
        exact hstop p q M lx Lx r' hP hp0 hlxL hLM havoid hFe hnoα hpLT hlast hE hr' hmin
          ⟨y, hS' ▸ hy, hyε⟩
  · refine ⟨(Finset.ssubset_iff_of_subset hSS').mpr ⟨p Lx, hx'S', hx'S⟩, hS'T, ?_⟩
    intro p' q' M' L' hP' hp'0 hM' hend' hL'M hL'T hL'last
    obtain ⟨hMM, hpp⟩ := hP.eq_of_start_miss hc hP' (hp0.trans hp'0.symm) (hp0 ▸ hzπ) hM hM'
      hpM hend'
    have hLL : L' = Lx := by
      rcases lt_trichotomy L' Lx with hlt | heq | hgt
      · exact absurd (by rw [← hpp Lx hLM.le]; exact hpLT) (hL'last Lx hlt (by omega))
      · exact heq
      · exact absurd (by rw [hpp L' (by omega)]; exact hL'T) (hlast L' hgt (by omega))
    rw [hLL, ← hpp Lx hLM.le]
    exact hx'S'

end GoldbergSeymour

-- Source module GoldbergSeymour.LevelA46Phase1
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The first phase of Lemma 4.6 (Jing's colourings `φ_i`)

`P₁` is the `τ`/`ε` chain from `r` (Jing's `P_r(η, τ)`, with `ε = η`) and `ω = P₁(lw)` is Jing's
`w`; the colours `τ` and `ε` are frozen in this phase, so `P₁` stays a chain. The phase runs while
`ε` is missing nowhere in the rung and `P₁[w, r']` avoids it (`FrzState.run1`); the prefix never
meets `P₁[w, r']`. At the end, `ε` missing in the rung is contradictory (`FrzState.phase1_eta`),
so `P₁[w, r']` meets the rung (Jing's (10)).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}

theorem IsChainPath.of_frozen {c₀ c : ι → Fin k} {Fz : Finset (Fin k)}
    (hF : FrozenOn ends s c₀ c Fz) {a b : Fin k} (ha : a ∈ Fz) (hb : b ∈ Fz) {x : ℕ → V}
    {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c₀ a b x g m) : IsChainPath ends s c a b x g m where
  inj := hP.inj
  mem := hP.mem
  col l h1 h2 := by
    have hcol := hP.col l h1 h2
    have hin : c₀ (g l) ∈ Fz := by rcases hcol with h | h <;> rw [h] <;> assumption
    rw [← hF _ (hP.mem l h1 h2) (Or.inl hin)]
    exact hcol
  joins := hP.joins

theorem MissAB.of_frozen {c₀ c : ι → Fin k} {Fz : Finset (Fin k)}
    (hF : FrozenOn ends s c₀ c Fz) {a b : Fin k} (ha : a ∈ Fz) (hb : b ∈ Fz) {v : V}
    (h : MissAB ends s c₀ a b v) : MissAB ends s c a b v := by
  rcases h with h | h
  · exact Or.inl ((hF.misses_iff v ha).mp h)
  · exact Or.inr ((hF.misses_iff v hb).mp h)

variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {j : ℕ}
  {z : V} {π : Fin k} {H F₁ F₂ : Finset ι} {a₁ a₂ u v ω : V} {ε τ : Fin k}
  {Fm : Finset (Fin k)} {c₀ : ι → Fin k} {p₁ : ℕ → V} {q₁ : ℕ → ι} {M₁ lw : ℕ}

/-- **Running the first phase** while `ε` is missing nowhere in the rung and `P₁[w, r']` avoids
it; the prefix keeps avoiding `P₁[w, r']`. -/
theorem FrzState.run1 [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hEUn : ExitUniq ends s e k n) (hαδ : α₀ ≠ δ n) (hπα₀ : π ≠ α₀) (hπδ : π ≠ δ n)
    (helSt : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) →
      Elementary ends s c' (stage ends s c' e α₀ δ n))
    (helLev : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) → ∀ L',
      IsLevels ends s c' e α₀ δ n L' w (j + 1) → Elementary ends s c' (L' (j + 1)))
    (huv : u ≠ v) (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) (hFH : F₁ ∪ F₂ ⊆ H) (hπε : π ≠ ε) (hπFm : π ∉ Fm)
    (hP₁ : IsChainPath ends s c₀ τ ε p₁ q₁ M₁)
    (hηH : ∀ i ∈ H, i ∈ s → c₀ i = ε → ∃ l, lw < l ∧ l ≤ M₁ ∧ q₁ l = i)
    {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : FrzState ends s e α₀ δ n L w j z π H a₁ a₂ u v ω ε Fm False c₀ c S α)
    (hInv : ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ S) :
    ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
      FrzState ends s e α₀ δ n L w j z π H a₁ a₂ u v ω ε Fm False c₀ c' S' α' ∧
      (∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ S') ∧ S ⊆ S' ∧
      ¬ ((∀ x ∈ clo ends s c' (insert (w j) (L j)), ¬ Misses ends s c' x ε) ∧
        ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ clo ends s c' (insert (w j) (L j))) := by
  suffices key : ∀ N, ∀ (c : ι → Fin k) (S : Finset V) (α : Fin k),
      Fintype.card V - S.card ≤ N →
      FrzState ends s e α₀ δ n L w j z π H a₁ a₂ u v ω ε Fm False c₀ c S α →
      (∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ S) →
      ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
        FrzState ends s e α₀ δ n L w j z π H a₁ a₂ u v ω ε Fm False c₀ c' S' α' ∧
        (∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ S') ∧ S ⊆ S' ∧
        ¬ ((∀ x ∈ clo ends s c' (insert (w j) (L j)), ¬ Misses ends s c' x ε) ∧
          ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ clo ends s c' (insert (w j) (L j))) from
    key _ c S α le_rfl h hInv
  intro N
  induction N with
  | zero =>
    intro c S α hN hS hI
    by_cases hC : (∀ x ∈ clo ends s c (insert (w j) (L j)), ¬ Misses ends s c x ε) ∧
        ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ clo ends s c (insert (w j) (L j))
    · exfalso
      have hcont : ∀ i ∈ F₁ ∪ F₂, i ∈ s → c i = ε →
          ¬ IsBoundary ends (clo ends s c (insert (w j) (L j))) i := by
        intro i hiF hi hci
        have hc₀ : c₀ i = ε :=
          (hS.frozen i hi (Or.inr (by rw [hci]; exact mem_insert_self _ _))).trans hci
        obtain ⟨l, hl, hlM, rfl⟩ := hηH _ (hFH hiF) hi hc₀
        have hn : ∀ y, (y = p₁ l ∨ y = p₁ (l - 1)) → y ∉ clo ends s c (insert (w j) (L j)) := by
          rintro y (rfl | rfl)
          · exact hC.2 l (by omega) hlM
          · exact hC.2 (l - 1) (by omega) (by omega)
        have hn1 : (ends (q₁ l)).1 ∉ clo ends s c (insert (w j) (L j)) := hn _ (by
          rcases hP₁.joins l (by omega) hlM with ⟨e1, -⟩ | ⟨e1, -⟩
          · exact Or.inl e1
          · exact Or.inr e1)
        have hn2 : (ends (q₁ l)).2 ∉ clo ends s c (insert (w j) (L j)) := hn _ (by
          rcases hP₁.joins l (by omega) hlM with ⟨-, e2⟩ | ⟨-, e2⟩
          · exact Or.inr e2
          · exact Or.inl e2)
        exact fun hb => hb.elim (fun h' => hn1 h'.1) (fun h' => hn2 h'.2)
      obtain ⟨c', S', α', -, hlt, -⟩ := hS.step hloop hdeg hEU hEUn hαδ hπα₀ hπδ helSt helLev
        huv hR₁ hR₂ hdisj hFH hπε hπFm hcont hC.1
      have h3 := Finset.card_lt_card hlt
      have h4 := Finset.card_le_univ S'
      omega
    · exact ⟨c, S, α, hS, hI, Subset.rfl, hC⟩
  | succ N ih =>
    intro c S α hN hS hI
    by_cases hC : (∀ x ∈ clo ends s c (insert (w j) (L j)), ¬ Misses ends s c x ε) ∧
        ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ clo ends s c (insert (w j) (L j))
    · have hcont : ∀ i ∈ F₁ ∪ F₂, i ∈ s → c i = ε →
          ¬ IsBoundary ends (clo ends s c (insert (w j) (L j))) i := by
        intro i hiF hi hci
        have hc₀ : c₀ i = ε :=
          (hS.frozen i hi (Or.inr (by rw [hci]; exact mem_insert_self _ _))).trans hci
        obtain ⟨l, hl, hlM, rfl⟩ := hηH _ (hFH hiF) hi hc₀
        have hn : ∀ y, (y = p₁ l ∨ y = p₁ (l - 1)) → y ∉ clo ends s c (insert (w j) (L j)) := by
          rintro y (rfl | rfl)
          · exact hC.2 l (by omega) hlM
          · exact hC.2 (l - 1) (by omega) (by omega)
        have hn1 : (ends (q₁ l)).1 ∉ clo ends s c (insert (w j) (L j)) := hn _ (by
          rcases hP₁.joins l (by omega) hlM with ⟨e1, -⟩ | ⟨e1, -⟩
          · exact Or.inl e1
          · exact Or.inr e1)
        have hn2 : (ends (q₁ l)).2 ∉ clo ends s c (insert (w j) (L j)) := hn _ (by
          rcases hP₁.joins l (by omega) hlM with ⟨-, e2⟩ | ⟨-, e2⟩
          · exact Or.inr e2
          · exact Or.inl e2)
        exact fun hb => hb.elim (fun h' => hn1 h'.1) (fun h' => hn2 h'.2)
      obtain ⟨c', S', α', hS', hlt, hS'T, -⟩ := hS.step hloop hdeg hEU hEUn hαδ hπα₀ hπδ helSt
        helLev huv hR₁ hR₂ hdisj hFH hπε hπFm hcont hC.1
      have h3 := Finset.card_lt_card hlt
      obtain ⟨c'', S'', α'', hS'', hI'', hsub, hC''⟩ := ih c' S' α' (by omega) hS'
        (fun l h1 h2 h' => hC.2 l h1 h2 (hS'T h'))
      exact ⟨c'', S'', α'', hS'', hI'', hlt.subset.trans hsub, hC''⟩
    · exact ⟨c, S, α, hS, hI, Subset.rfl, hC⟩

/-- **End of the first phase, `ε` present** (Jing: "We first consider the case that
`η ∈ μ̄(T^i)`"): contradictory. -/
theorem FrzState.phase1_eta [Fintype ι]
    (helLev : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) → ∀ L',
      IsLevels ends s c' e α₀ δ n L' w (j + 1) → Elementary ends s c' (L' (j + 1)))
    (huv : u ≠ v) (huω : u ≠ ω) (hvω : v ≠ ω)
    (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v) (hFH : F₁ ∪ F₂ ⊆ H)
    (hτFm : τ ∈ Fm) (hP₁ : IsChainPath ends s c₀ τ ε p₁ q₁ M₁) (hlw : lw ≤ M₁)
    (hω : p₁ lw = ω) (hr₀τ : Misses ends s c₀ (p₁ 0) τ)
    {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : FrzState ends s e α₀ δ n L w j z π H a₁ a₂ u v ω ε Fm False c₀ c S α)
    (hr₀S : p₁ 0 ∈ S)
    (hx : ∃ x ∈ clo ends s c (insert (w j) (L j)), Misses ends s c x ε) : False := by
  set T := clo ends s c (insert (w j) (L j)) with hTdef
  obtain ⟨r, hSeq⟩ := h.pre
  have hST : S ⊆ T := hSeq ▸ layer_subset_clo _ r
  have hcl : Closed ends s c T := clo_closed _
  have hel : Elementary ends s c T := by
    have := helLev c h.proper h.adm _ (h.levels.succ h.earStep)
    simpa using this
  obtain ⟨x, hxT, hxε⟩ := hx
  have hτz : τ ∈ insert ε Fm := mem_insert_of_mem hτFm
  have hεz : ε ∈ insert ε Fm := mem_insert_self _ _
  have hP₁c := hP₁.of_frozen h.frozen hτz hεz
  have hr₀τ' : Misses ends s c (p₁ 0) τ := (h.frozen.misses_iff _ hτz).mp hr₀τ
  have hK : KempeClosed ends s c τ ε {y | y ∈ T} := hcl.kempeClosed (hST hr₀S) hxT hr₀τ' hxε
  have hωT : ω ∈ T := hω ▸ (hP₁c.mem_iff_of_closed hK lw hlw).mpr (hST hr₀S)
  -- `ω` misses `α`
  obtain ⟨d, hd, hωd, -, hne⟩ := h.ωMiss
  have hdα : d = α := by
    rcases hd with (h1 | ⟨y, hy, hyd⟩) | h1
    · exact h1
    · exact (hel ω hωT y (hST hy) (fun h' => h.ωS (h' ▸ hy)) d hωd hyd).elim
    · exact absurd h1 (hne not_false)
  have hωα : Misses ends s c ω α := hdα ▸ hωd
  -- `u`, `v` lie in `T` and miss `ε`
  have hin : ∀ (Fx : Finset ι) (ax y : V), Fx ⊆ H → ax ∈ S → Reaches ends s Fx ax y → y ∈ T := by
    intro Fx ax y hFx hax hR
    by_contra hyT
    obtain ⟨i, hiF, hi, hbi⟩ := hR T (hST hax) hyT
    rcases h.col i (hFx hiF) hi with hA | hεc
    · exact hcl i hi hbi ω hωT (by rw [Allowed.eq_of_boundary hcl hST hi hbi hA]; exact hωα)
    · exact hcl i hi hbi x hxT (by rw [hεc]; exact hxε)
  have huT := hin F₁ a₁ u (subset_union_left.trans hFH) h.a₁S hR₁
  have hvT := hin F₂ a₂ v (subset_union_right.trans hFH) h.a₂S hR₂
  have hmε : ∀ y, y ∈ T → y ∉ S → y ≠ ω →
      (∃ a, (Allowed ends s c S α a ∨ a = ε) ∧ Misses ends s c y a) → Misses ends s c y ε := by
    rintro y hyT hyS hyω ⟨a, ha, hya⟩
    rcases ha with (rfl | ⟨y', hy', hy'a⟩) | rfl
    · exact (hel y hyT ω hωT hyω a hya hωα).elim
    · exact (hel y hyT y' (hST hy') (fun h' => hyS (h' ▸ hy')) a hya hy'a).elim
    · exact hya
  exact hel u huT v hvT huv ε (hmε u huT h.uS huω h.uMiss) (hmε v hvT h.vS hvω h.vMiss)

end GoldbergSeymour

-- Source module GoldbergSeymour.StageFrzPhases
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The two phases of Lemma 4.6 on a stage

Stage versions of `FrzState.step`, `run1`, `phase1_eta`, `step2`, `run2`: the rung is the whole
stage `j`, elementary by `NoBad`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ}
  {z : V} {π : Fin k} {H F₁ F₂ G₁ G₂ : Finset ι} {a₁ a₂ b₁ b₂ u v ω : V} {ε τ : Fin k}
  {Fm : Finset (Fin k)} {Ω : Prop} {c₀ : ι → Fin k} {p₁ : ℕ → V} {q₁ : ℕ → ι} {M₁ lw : ℕ}

/-- **One step of the first phase on a stage.** -/
theorem FrzStateS.step [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    (huv : u ≠ v) (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) (hFH : F₁ ∪ F₂ ⊆ H) (hπε : π ≠ ε) (hπFm : π ∉ Fm)
    {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (hcont : ∀ i ∈ F₁ ∪ F₂, i ∈ s → c i = ε →
      ¬ IsBoundary ends (stage ends s c e α₀ δ j) i)
    (hεT : ∀ x ∈ stage ends s c e α₀ δ j, ¬ Misses ends s c x ε)
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm Ω c₀ c S α) :
    ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm Ω c₀ c' S' α' ∧ S ⊂ S' ∧
        S' ⊆ stage ends s c e α₀ δ j ∧
        FrzExitIn ends s c π α z (stage ends s c e α₀ δ j) S' := by
  obtain ⟨r, hSeq⟩ := h.pre
  have hST : S ⊆ stage ends s c e α₀ δ j := hSeq ▸ layer_Wset_subset_stage j r
  have hel : Elementary ends s c (stage ends s c e α₀ δ j) :=
    elementary_stage hloop hdeg hno he hNB h.proper h.adm hjn
  obtain ⟨a, ha, hua⟩ := h.uMiss
  obtain ⟨b, hb, hvb⟩ := h.vMiss
  obtain ⟨huT, hvT, hnoα, ⟨i₁, hi₁F, hi₁s, hb₁, hc₁⟩, ⟨i₂, hi₂F, hi₂s, hb₂, hc₂⟩⟩ :=
    two_alpha_boundary_frz (stage_closed j) hel hST h.a₁S h.a₂S hR₁ hR₂
      (fun i hiF hi hbd => (h.col i (hFH hiF) hi).resolve_right fun hε => hcont i hiF hi hε hbd)
      h.uS h.vS huv (fun hu => ha.resolve_right fun hε => hεT u hu (hε ▸ hua))
      (fun hv => hb.resolve_right fun hε => hεT v hv (hε ▸ hvb)) hua hvb
  exact h.advance hloop hdeg hno he hNB hEU hjn hπε hπFm hnoα
    (fun _ _ _ _ _ r' _ _ _ _ _ _ _ _ _ _ _ _ ⟨x, hx, hxε⟩ =>
      hεT x (layer_Wset_subset_stage j r' hx) hxε)
    (hFH (mem_union_left _ hi₁F)) (hFH (mem_union_right _ hi₂F)) hi₁s hi₂s hb₁ hb₂ hc₁ hc₂
    (fun h12 => Finset.disjoint_left.mp hdisj hi₁F (h12 ▸ hi₂F))

/-- **Running the first phase on a stage.** -/
theorem FrzStateS.run1 [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    (huv : u ≠ v) (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) (hFH : F₁ ∪ F₂ ⊆ H) (hπε : π ≠ ε) (hπFm : π ∉ Fm)
    (hP₁ : IsChainPath ends s c₀ τ ε p₁ q₁ M₁)
    (hηH : ∀ i ∈ H, i ∈ s → c₀ i = ε → ∃ l, lw < l ∧ l ≤ M₁ ∧ q₁ l = i)
    {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm False c₀ c S α)
    (hInv : ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ S) :
    ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm False c₀ c' S' α' ∧
      (∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ S') ∧ S ⊆ S' ∧
      ¬ ((∀ x ∈ stage ends s c' e α₀ δ j, ¬ Misses ends s c' x ε) ∧
        ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ stage ends s c' e α₀ δ j) := by
  suffices key : ∀ N, ∀ (c : ι → Fin k) (S : Finset V) (α : Fin k),
      Fintype.card V - S.card ≤ N →
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm False c₀ c S α →
      (∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ S) →
      ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
        FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm False c₀ c' S' α' ∧
        (∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ S') ∧ S ⊆ S' ∧
        ¬ ((∀ x ∈ stage ends s c' e α₀ δ j, ¬ Misses ends s c' x ε) ∧
          ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ stage ends s c' e α₀ δ j) from
    key _ c S α le_rfl h hInv
  have hcontOf : ∀ (c : ι → Fin k) (S : Finset V) (α : Fin k),
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm False c₀ c S α →
      (∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ stage ends s c e α₀ δ j) →
      ∀ i ∈ F₁ ∪ F₂, i ∈ s → c i = ε → ¬ IsBoundary ends (stage ends s c e α₀ δ j) i := by
    intro c S α hS hC2 i hiF hi hci
    have hc₀ : c₀ i = ε :=
      (hS.frozen i hi (Or.inr (by rw [hci]; exact mem_insert_self _ _))).trans hci
    obtain ⟨l, hl, hlM, rfl⟩ := hηH _ (hFH hiF) hi hc₀
    have hn : ∀ y, (y = p₁ l ∨ y = p₁ (l - 1)) → y ∉ stage ends s c e α₀ δ j := by
      rintro y (rfl | rfl)
      · exact hC2 l (by omega) hlM
      · exact hC2 (l - 1) (by omega) (by omega)
    have hn1 : (ends (q₁ l)).1 ∉ stage ends s c e α₀ δ j := hn _ (by
      rcases hP₁.joins l (by omega) hlM with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact Or.inl e1
      · exact Or.inr e1)
    have hn2 : (ends (q₁ l)).2 ∉ stage ends s c e α₀ δ j := hn _ (by
      rcases hP₁.joins l (by omega) hlM with ⟨-, e2⟩ | ⟨-, e2⟩
      · exact Or.inr e2
      · exact Or.inl e2)
    exact fun hb => hb.elim (fun h' => hn1 h'.1) (fun h' => hn2 h'.2)
  intro N
  induction N with
  | zero =>
    intro c S α hN hS hI
    by_cases hC : (∀ x ∈ stage ends s c e α₀ δ j, ¬ Misses ends s c x ε) ∧
        ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ stage ends s c e α₀ δ j
    · exfalso
      obtain ⟨c', S', α', -, hlt, -⟩ := hS.step hloop hdeg hno he hNB hEU hjn huv hR₁ hR₂ hdisj
        hFH hπε hπFm (hcontOf c S α hS hC.2) hC.1
      have h3 := Finset.card_lt_card hlt
      have h4 := Finset.card_le_univ S'
      omega
    · exact ⟨c, S, α, hS, hI, Subset.rfl, hC⟩
  | succ N ih =>
    intro c S α hN hS hI
    by_cases hC : (∀ x ∈ stage ends s c e α₀ δ j, ¬ Misses ends s c x ε) ∧
        ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ stage ends s c e α₀ δ j
    · obtain ⟨c', S', α', hS', hlt, hS'T, -⟩ := hS.step hloop hdeg hno he hNB hEU hjn huv hR₁
        hR₂ hdisj hFH hπε hπFm (hcontOf c S α hS hC.2) hC.1
      have h3 := Finset.card_lt_card hlt
      obtain ⟨c'', S'', α'', hS'', hI'', hsub, hC''⟩ := ih c' S' α' (by omega) hS'
        (fun l h1 h2 h' => hC.2 l h1 h2 (hS'T h'))
      exact ⟨c'', S'', α'', hS'', hI'', hlt.subset.trans hsub, hC''⟩
    · exact ⟨c, S, α, hS, hI, Subset.rfl, hC⟩

/-- **End of the first phase on a stage, `ε` present**: contradictory. -/
theorem FrzStateS.phase1_eta [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hjn : j ≤ n)
    (huv : u ≠ v) (huω : u ≠ ω) (hvω : v ≠ ω)
    (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v) (hFH : F₁ ∪ F₂ ⊆ H)
    (hτFm : τ ∈ Fm) (hP₁ : IsChainPath ends s c₀ τ ε p₁ q₁ M₁) (hlw : lw ≤ M₁)
    (hω : p₁ lw = ω) (hr₀τ : Misses ends s c₀ (p₁ 0) τ)
    {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm False c₀ c S α)
    (hr₀S : p₁ 0 ∈ S)
    (hx : ∃ x ∈ stage ends s c e α₀ δ j, Misses ends s c x ε) : False := by
  set T := stage ends s c e α₀ δ j with hTdef
  obtain ⟨r, hSeq⟩ := h.pre
  have hST : S ⊆ T := hSeq ▸ layer_Wset_subset_stage j r
  have hcl : Closed ends s c T := stage_closed j
  have hel : Elementary ends s c T := elementary_stage hloop hdeg hno he hNB h.proper h.adm hjn
  obtain ⟨x, hxT, hxε⟩ := hx
  have hτz : τ ∈ insert ε Fm := mem_insert_of_mem hτFm
  have hεz : ε ∈ insert ε Fm := mem_insert_self _ _
  have hP₁c := hP₁.of_frozen h.frozen hτz hεz
  have hr₀τ' : Misses ends s c (p₁ 0) τ := (h.frozen.misses_iff _ hτz).mp hr₀τ
  have hK : KempeClosed ends s c τ ε {y | y ∈ T} := hcl.kempeClosed (hST hr₀S) hxT hr₀τ' hxε
  have hωT : ω ∈ T := hω ▸ (hP₁c.mem_iff_of_closed hK lw hlw).mpr (hST hr₀S)
  obtain ⟨d, hd, hωd, -, hne⟩ := h.ωMiss
  have hdα : d = α := by
    rcases hd with (h1 | ⟨y, hy, hyd⟩) | h1
    · exact h1
    · exact (hel ω hωT y (hST hy) (fun h' => h.ωS (h' ▸ hy)) d hωd hyd).elim
    · exact absurd h1 (hne not_false)
  have hωα : Misses ends s c ω α := hdα ▸ hωd
  have hin : ∀ (Fx : Finset ι) (ax y : V), Fx ⊆ H → ax ∈ S → Reaches ends s Fx ax y → y ∈ T := by
    intro Fx ax y hFx hax hR
    by_contra hyT
    obtain ⟨i, hiF, hi, hbi⟩ := hR T (hST hax) hyT
    rcases h.col i (hFx hiF) hi with hA | hεc
    · exact hcl i hi hbi ω hωT (by rw [Allowed.eq_of_boundary hcl hST hi hbi hA]; exact hωα)
    · exact hcl i hi hbi x hxT (by rw [hεc]; exact hxε)
  have huT := hin F₁ a₁ u (subset_union_left.trans hFH) h.a₁S hR₁
  have hvT := hin F₂ a₂ v (subset_union_right.trans hFH) h.a₂S hR₂
  have hmε : ∀ y, y ∈ T → y ∉ S → y ≠ ω →
      (∃ a, (Allowed ends s c S α a ∨ a = ε) ∧ Misses ends s c y a) → Misses ends s c y ε := by
    rintro y hyT hyS hyω ⟨a, ha, hya⟩
    rcases ha with (rfl | ⟨y', hy', hy'a⟩) | rfl
    · exact (hel y hyT ω hωT hyω a hya hωα).elim
    · exact (hel y hyT y' (hST hy') (fun h' => hyS (h' ▸ hy')) a hya hy'a).elim
    · exact hya
  exact hel u huT v hvT huv ε (hmε u huT h.uS huω h.uMiss) (hmε v hvT h.vS hvω h.vMiss)

set_option maxHeartbeats 1600000 in
/-- **One step of the second phase on a stage.** -/
theorem FrzStateS.step2 [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    (huv : u ≠ v) (huω : u ≠ ω) (hvω : v ≠ ω)
    (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) (hFH : F₁ ∪ F₂ ⊆ H)
    (hG₁ : Reaches ends s G₁ b₁ ω) (hG₂ : Reaches ends s G₂ b₂ ω)
    (hdisjG : Disjoint G₁ G₂) (hGH : G₁ ∪ G₂ ⊆ H)
    (hGε : ∀ i ∈ G₁ ∪ G₂, i ∈ s → c₀ i ≠ ε)
    (hπε : π ≠ ε) (hπFm : π ∉ Fm) {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm True c₀ c S α)
    (hb₁ : b₁ ∈ stage ends s c e α₀ δ j) (hb₂ : b₂ ∈ stage ends s c e α₀ δ j)
    (hstop : FrzStopS ends s e α₀ δ j c π α z H S ε) :
    ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm True c₀ c' S' α' ∧ S ⊂ S' ∧
        S' ⊆ stage ends s c e α₀ δ j ∧
        FrzExitIn ends s c π α z (stage ends s c e α₀ δ j) S' := by
  set T := stage ends s c e α₀ δ j with hTdef
  obtain ⟨r, hSeq⟩ := h.pre
  have hST : S ⊆ T := hSeq ▸ layer_Wset_subset_stage j r
  have hcl : Closed ends s c T := stage_closed j
  have hel : Elementary ends s c T := elementary_stage hloop hdeg hno he hNB h.proper h.adm hjn
  obtain ⟨dω, hdω, hωd, hΩ, -⟩ := h.ωMiss
  obtain ⟨hdα, -⟩ := hΩ trivial
  obtain ⟨a, ha, hua⟩ := h.uMiss
  obtain ⟨b, hb, hvb⟩ := h.vMiss
  have hGε' : ∀ i ∈ G₁ ∪ G₂, i ∈ s → c i ≠ ε := by
    intro i hiG hi hci
    have := h.frozen i hi (Or.inr (by rw [hci]; exact mem_insert_self _ _))
    exact hGε i hiG hi (this.trans hci)
  have hωε : ω ∈ T → Misses ends s c ω ε := by
    intro hωT
    rcases hdω with (rfl | ⟨y, hy, hyd⟩) | rfl
    · exact absurd rfl hdα
    · exact (hel ω hωT y (hST hy) (fun h' => h.ωS (h' ▸ hy)) dω hωd hyd).elim
    · exact hωd
  have hin : ∀ y d, y ∉ S → (Allowed ends s c S α d ∨ d = ε) → Misses ends s c y d → y ∈ T →
      Misses ends s c y α ∨ Misses ends s c y ε := by
    intro y d hyS hd hyd hyT
    rcases hd with (rfl | ⟨y', hy', hy'd⟩) | rfl
    · exact Or.inl hyd
    · exact (hel y hyT y' (hST hy') (fun h' => hyS (h' ▸ hy')) d hyd hy'd).elim
    · exact Or.inr hyd
  have hbd : ∀ i ∈ H, i ∈ s → IsBoundary ends T i → c i = α ∨ c i = ε := by
    intro i hiH hi hbd
    rcases h.col i hiH hi with hA | hE
    · exact Or.inl (Allowed.eq_of_boundary hcl hST hi hbd hA)
    · exact Or.inr hE
  have hbG : ∀ i ∈ G₁ ∪ G₂, i ∈ s → IsBoundary ends T i → c i = α := fun i hiG hi hbd' =>
    (hbd i (hGH hiG) hi hbd').resolve_right (hGε' i hiG hi)
  have hnoα : ∀ x ∈ T, ¬ Misses ends s c x α := by
    intro x₀ hx₀ hx₀α
    have hωT : ω ∈ T := by
      by_contra hωT
      obtain ⟨i, hiG, hi, hbi⟩ := hG₁ T hb₁ hωT
      exact hcl i hi hbi x₀ hx₀ (by rw [hbG i (mem_union_left _ hiG) hi hbi]; exact hx₀α)
    have hωε' := hωε hωT
    have hinT : ∀ (Fx : Finset ι) (ax y : V), Fx ⊆ H → ax ∈ S → Reaches ends s Fx ax y →
        y ∈ T := by
      intro Fx ax y hFx hax hR
      by_contra hyT
      obtain ⟨i, hiF, hi, hbi⟩ := hR T (hST hax) hyT
      rcases hbd i (hFx hiF) hi hbi with hc' | hc'
      · exact hcl i hi hbi x₀ hx₀ (by rw [hc']; exact hx₀α)
      · exact hcl i hi hbi ω hωT (by rw [hc']; exact hωε')
    have huT := hinT F₁ a₁ u (subset_union_left.trans hFH) h.a₁S hR₁
    have hvT := hinT F₂ a₂ v (subset_union_right.trans hFH) h.a₂S hR₂
    have huα : Misses ends s c u α := (hin u a h.uS ha hua huT).resolve_right
      fun h' => hel u huT ω hωT huω ε h' hωε'
    have hvα : Misses ends s c v α := (hin v b h.vS hb hvb hvT).resolve_right
      fun h' => hel v hvT ω hωT hvω ε h' hωε'
    exact hel u huT v hvT huv α huα hvα
  by_cases hωT : ω ∈ T
  · have hωε' := hωε hωT
    have hout : ∀ y d, y ∉ S → y ≠ ω → (Allowed ends s c S α d ∨ d = ε) →
        Misses ends s c y d → y ∉ T := by
      intro y d hyS hyω hd hyd hyT
      rcases hin y d hyS hd hyd hyT with h' | h'
      · exact hnoα y hyT h'
      · exact hel y hyT ω hωT hyω ε h' hωε'
    have huT := hout u a h.uS huω ha hua
    have hvT := hout v b h.vS hvω hb hvb
    have hcF : ∀ i ∈ F₁ ∪ F₂, i ∈ s → IsBoundary ends T i → c i = α := fun i hiF hi hbi =>
      (hbd i (hFH hiF) hi hbi).resolve_right fun hc' =>
        hcl i hi hbi ω hωT (by rw [hc']; exact hωε')
    obtain ⟨i₁, hi₁F, hi₁s, hb₁'⟩ := hR₁ T (hST h.a₁S) huT
    obtain ⟨i₂, hi₂F, hi₂s, hb₂'⟩ := hR₂ T (hST h.a₂S) hvT
    exact h.advance hloop hdeg hno he hNB hEU hjn hπε hπFm hnoα hstop
      (hFH (mem_union_left _ hi₁F)) (hFH (mem_union_right _ hi₂F)) hi₁s hi₂s hb₁' hb₂'
      (hcF i₁ (mem_union_left _ hi₁F) hi₁s hb₁') (hcF i₂ (mem_union_right _ hi₂F) hi₂s hb₂')
      (fun h12 => Finset.disjoint_left.mp hdisj hi₁F (h12 ▸ hi₂F))
  · obtain ⟨i₁, hi₁G, hi₁s, hb₁'⟩ := hG₁ T hb₁ hωT
    obtain ⟨i₂, hi₂G, hi₂s, hb₂'⟩ := hG₂ T hb₂ hωT
    exact h.advance hloop hdeg hno he hNB hEU hjn hπε hπFm hnoα hstop
      (hGH (mem_union_left _ hi₁G)) (hGH (mem_union_right _ hi₂G)) hi₁s hi₂s hb₁' hb₂'
      (hbG i₁ (mem_union_left _ hi₁G) hi₁s hb₁') (hbG i₂ (mem_union_right _ hi₂G) hi₂s hb₂')
      (fun h12 => Finset.disjoint_left.mp hdisjG hi₁G (h12 ▸ hi₂G))

/-- **Running the second phase on a stage.** -/
theorem FrzStateS.run2 [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    (huv : u ≠ v) (huω : u ≠ ω) (hvω : v ≠ ω)
    (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) (hFH : F₁ ∪ F₂ ⊆ H)
    (hG₁ : Reaches ends s G₁ b₁ ω) (hG₂ : Reaches ends s G₂ b₂ ω)
    (hdisjG : Disjoint G₁ G₂) (hGH : G₁ ∪ G₂ ⊆ H)
    (hGε : ∀ i ∈ G₁ ∪ G₂, i ∈ s → c₀ i ≠ ε) (hπε : π ≠ ε) (hπFm : π ∉ Fm)
    (Good : (ι → Fin k) → Finset V → Fin k → Prop)
    (hGood : ∀ c S α, FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm True c₀ c S α →
      Good c S α → (b₁ ∈ stage ends s c e α₀ δ j ∧ b₂ ∈ stage ends s c e α₀ δ j) ∧
        FrzStopS ends s e α₀ δ j c π α z H S ε)
    (hGoodS : ∀ c S α c' S' α',
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm True c₀ c S α → Good c S α →
      S ⊂ S' → S' ⊆ stage ends s c e α₀ δ j →
      FrzExitIn ends s c π α z (stage ends s c e α₀ δ j) S' → Good c' S' α')
    {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm True c₀ c S α)
    (hG : Good c S α) : False := by
  suffices key : ∀ N, ∀ (c : ι → Fin k) (S : Finset V) (α : Fin k),
      Fintype.card V - S.card ≤ N →
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm True c₀ c S α → Good c S α → False
    from key _ c S α le_rfl h hG
  intro N
  induction N with
  | zero =>
    intro c S α hN hS hG
    obtain ⟨⟨hb₁, hb₂⟩, hst⟩ := hGood c S α hS hG
    obtain ⟨c', S', α', -, hlt, -⟩ := hS.step2 hloop hdeg hno he hNB hEU hjn huv
      huω hvω hR₁ hR₂ hdisj hFH hG₁ hG₂ hdisjG hGH hGε hπε hπFm hb₁ hb₂ hst
    have h3 := Finset.card_lt_card hlt
    have h4 := Finset.card_le_univ S'
    omega
  | succ N ih =>
    intro c S α hN hS hG
    obtain ⟨⟨hb₁, hb₂⟩, hst⟩ := hGood c S α hS hG
    obtain ⟨c', S', α', hS', hlt, hS'T, hex⟩ := hS.step2 hloop hdeg hno he hNB hEU hjn huv
      huω hvω hR₁ hR₂ hdisj hFH hG₁ hG₂ hdisjG hGH hGε hπε hπFm hb₁ hb₂ hst
    have h3 := Finset.card_lt_card hlt
    exact ih c' S' α' (by omega) hS' (hGoodS c S α c' S' α' hS hG hlt hS'T hex)

end GoldbergSeymour

-- Source module GoldbergSeymour.PathWalk
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Walks of edges (for the path surgery in Jing's Lemma 4.6)

`IsWalk ends s x g m`: the edges `g 1, …, g m` of `s` join `x 0, x 1, …, x m` in turn (no colour
condition, no injectivity). Segments of walks connect their ends (`IsWalk.reaches_seg`); walks
can be reversed (`IsWalk.rev`) and concatenated (`IsWalk.append`).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}

/-- The edges `g 1, …, g m` of `s` join `x 0, …, x m` in turn. -/
structure IsWalk (ends : ι → V × V) (s : Finset ι) (x : ℕ → V) (g : ℕ → ι) (m : ℕ) : Prop where
  mem : ∀ l, 1 ≤ l → l ≤ m → g l ∈ s
  joins : ∀ l, 1 ≤ l → l ≤ m → Joins ends (g l) (x l) (x (l - 1))

theorem IsChainPath.isWalk {a b : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c a b x g m) : IsWalk ends s x g m :=
  ⟨hP.mem, hP.joins⟩

/-- The edges of the segment `lo..hi` of a walk. -/
noncomputable def segE (g : ℕ → ι) (lo hi : ℕ) : Finset ι := (Icc (lo + 1) hi).image g

theorem mem_segE {g : ℕ → ι} {lo hi : ℕ} {i : ι} :
    i ∈ segE g lo hi ↔ ∃ l, lo + 1 ≤ l ∧ l ≤ hi ∧ g l = i := by
  simp [segE, and_assoc]

/-- A segment of a walk connects its two ends. -/
theorem IsWalk.reaches_seg {x : ℕ → V} {g : ℕ → ι} {m : ℕ} [Fintype V]
    (hW : IsWalk ends s x g m) {lo hi : ℕ} (hlh : lo ≤ hi) (hhm : hi ≤ m) :
    Reaches ends s (segE g lo hi) (x lo) (x hi) := by
  intro X hlo hhi
  have hex : ∃ n, lo ≤ n ∧ x n ∉ X := ⟨hi, hlh, hhi⟩
  obtain ⟨n, ⟨hln, hn⟩, hmin⟩ : ∃ n, (lo ≤ n ∧ x n ∉ X) ∧ ∀ n' < n, ¬ (lo ≤ n' ∧ x n' ∉ X) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun n' h => Nat.find_min hex h⟩
  have hnhi : n ≤ hi := by
    by_contra h
    exact hmin hi (by omega) ⟨hlh, hhi⟩
  have hlon : lo < n := by
    rcases Nat.lt_or_ge lo n with h | h
    · exact h
    · exact absurd (show n = lo by omega ▸ hlo) hn
  have hprev : x (n - 1) ∈ X := by
    by_contra h
    exact hmin (n - 1) (by omega) ⟨by omega, h⟩
  refine ⟨g n, mem_segE.mpr ⟨n, by omega, hnhi, rfl⟩, hW.mem n (by omega) (by omega), ?_⟩
  rcases hW.joins n (by omega) (by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inr ⟨by rw [e1]; exact hn, by rw [e2]; exact hprev⟩
  · exact Or.inl ⟨by rw [e1]; exact hprev, by rw [e2]; exact hn⟩

/-- Both ends of an edge of a walk are vertices of it, at positions `l - 1` and `l`. -/
theorem IsWalk.ends_at {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hW : IsWalk ends s x g m) {l : ℕ}
    (h1 : 1 ≤ l) (hl : l ≤ m) :
    ((ends (g l)).1 = x (l - 1) ∧ (ends (g l)).2 = x l) ∨
      ((ends (g l)).1 = x l ∧ (ends (g l)).2 = x (l - 1)) := by
  rcases hW.joins l h1 hl with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inr ⟨e1, e2⟩
  · exact Or.inl ⟨e1, e2⟩

/-- The reversed walk. -/
theorem IsWalk.rev {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hW : IsWalk ends s x g m) :
    IsWalk ends s (fun l => x (m - l)) (fun l => g (m + 1 - l)) m := by
  refine ⟨fun l h1 hl => hW.mem _ (by omega) (by omega), fun l h1 hl => ?_⟩
  have hJ := hW.joins (m + 1 - l) (by omega) (by omega)
  have e1 : m + 1 - l - 1 = m - l := by omega
  have e2 : m + 1 - l = m - (l - 1) := by omega
  rw [e1] at hJ
  show Joins ends (g (m + 1 - l)) (x (m - l)) (x (m - (l - 1)))
  rw [← e2]
  exact hJ.symm

/-- The concatenation of two walks. -/
theorem IsWalk.append {x y : ℕ → V} {g h : ℕ → ι} {m n : ℕ} (hW : IsWalk ends s x g m)
    (hW' : IsWalk ends s y h n) (hxy : x m = y 0) :
    IsWalk ends s (fun l => if l ≤ m then x l else y (l - m))
      (fun l => if l ≤ m then g l else h (l - m)) (m + n) := by
  refine ⟨fun l h1 hl => ?_, fun l h1 hl => ?_⟩
  · by_cases hlm : l ≤ m
    · rw [if_pos hlm]; exact hW.mem l h1 hlm
    · rw [if_neg hlm]; exact hW'.mem (l - m) (by omega) (by omega)
  · by_cases hlm : l ≤ m
    · have hl1 : l - 1 ≤ m := by omega
      rw [if_pos hlm, if_pos hlm, if_pos hl1]; exact hW.joins l h1 hlm
    · have hJ := hW'.joins (l - m) (by omega) (by omega)
      show Joins ends (if l ≤ m then g l else h (l - m)) (if l ≤ m then x l else y (l - m))
        (if l - 1 ≤ m then x (l - 1) else y (l - 1 - m))
      rw [if_neg hlm, if_neg hlm]
      by_cases hl1 : l - 1 ≤ m
      · have hl1' : l - 1 = m := by omega
        rw [if_pos hl1]
        rw [hl1', hxy]
        have : l - m - 1 = 0 := by omega
        rw [this] at hJ
        exact hJ
      · rw [if_neg hl1]
        have : l - 1 - m = l - m - 1 := by omega
        rw [this]
        exact hJ

end GoldbergSeymour

-- Source module GoldbergSeymour.PathSplice
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Splicing two walks onto a chain (the paths `P₅`, `P₆` of Jing's Lemma 4.6)

Let `p` be a walk whose vertices after position `Lx` lie outside a set `T`, and let `x₁`, `x₂`
be two edge-disjoint walks from `T` to two different vertices outside `T`, each of whose
boundary edges of `T` is an edge of `p`. For each walk take the last position `t` at which it
visits `p 0, …, p Lx` (it visits it at its last vertex in `T`); its tail after `t` meets
`p 0, …, p Lx` no more and leaves `T` for good. If `p n₁`, `p n₂` are the two visited vertices
with `n₁ ≤ n₂`, then `p[0, n₁] ∪ tail₁` and `p[n₂, Lx] ∪ tail₂` are edge-disjoint and connect
`p 0` and `p Lx` to the two ends (`splice_two`). This is Jing's choice of `u*`, `v*`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι}

omit [Fintype V] in
/-- An end of an edge of a walk at position `l` is `x (l - 1)` or `x l`. -/
theorem IsWalk.end_cases {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hW : IsWalk ends s x g m) {l : ℕ}
    (h1 : 1 ≤ l) (hl : l ≤ m) {y : V} (hy : (ends (g l)).1 = y ∨ (ends (g l)).2 = y) :
    y = x (l - 1) ∨ y = x l := by
  rcases hW.ends_at h1 hl with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hy with h | h
  · exact Or.inl (h ▸ e1)
  · exact Or.inr (h ▸ e2)
  · exact Or.inr (h ▸ e1)
  · exact Or.inl (h ▸ e2)

omit [Fintype V] in
/-- The vertex `x l` is an end of the edge at position `l` of a walk. -/
theorem IsWalk.end_right {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hW : IsWalk ends s x g m) {l : ℕ}
    (h1 : 1 ≤ l) (hl : l ≤ m) : (ends (g l)).1 = x l ∨ (ends (g l)).2 = x l := by
  rcases hW.ends_at h1 hl with ⟨_, e2⟩ | ⟨e1, _⟩
  · exact Or.inr e2
  · exact Or.inl e1

omit [Fintype V] in
/-- The vertex `x (l - 1)` is an end of the edge at position `l` of a walk. -/
theorem IsWalk.end_left {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hW : IsWalk ends s x g m) {l : ℕ}
    (h1 : 1 ≤ l) (hl : l ≤ m) : (ends (g l)).1 = x (l - 1) ∨ (ends (g l)).2 = x (l - 1) := by
  rcases hW.ends_at h1 hl with ⟨e1, _⟩ | ⟨_, e2⟩
  · exact Or.inl e1
  · exact Or.inr e2

/-- **The tail of a walk after its last visit to `p 0, …, p Lx`.** -/
theorem walk_tail {p : ℕ → V} {q : ℕ → ι} {M Lx : ℕ} (hP : IsWalk ends s p q M) (hLM : Lx ≤ M)
    {T : Finset V} (hout : ∀ n, Lx < n → n ≤ M → p n ∉ T) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hW : IsWalk ends s x g m) (h0 : x 0 ∈ T) (hm : x m ∉ T)
    (hbd : ∀ l, 1 ≤ l → l ≤ m → IsBoundary ends T (g l) → ∃ l', 1 ≤ l' ∧ l' ≤ M ∧ q l' = g l) :
    ∃ t n, t ≤ m ∧ n ≤ Lx ∧ x t = p n ∧ (∀ l, t < l → l ≤ m → x l ∉ T) ∧
      (∀ l, t < l → l ≤ m → ∀ n' ≤ Lx, x l ≠ p n') := by
  -- the last vertex in `T`
  set tl := Nat.findGreatest (fun t => x t ∈ T) m with htl
  have htlT : x tl ∈ T := Nat.findGreatest_spec (P := fun t => x t ∈ T) (Nat.zero_le m) h0
  have htlm : tl ≤ m := Nat.findGreatest_le m
  have hafter : ∀ l, tl < l → l ≤ m → x l ∉ T := fun l h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  have htlm' : tl < m := by
    rcases Nat.lt_or_ge tl m with h | h
    · exact h
    · exact absurd (show tl = m by omega ▸ htlT) hm
  -- its edge out of `T` is an edge of `p`, so `x tl` is a vertex `p n` with `n ≤ Lx`
  have hb : IsBoundary ends T (g (tl + 1)) := by
    have hJ := hW.joins (tl + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hJ
    have h1 := hafter (tl + 1) (by omega) (by omega)
    unfold IsBoundary
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨h1, htlT⟩
    · left; rw [e1, e2]; exact ⟨htlT, h1⟩
  obtain ⟨l', hl'1, hl'M, hq⟩ := hbd (tl + 1) (by omega) (by omega) hb
  have hend : (ends (q l')).1 = x tl ∨ (ends (q l')).2 = x tl := by
    rw [hq]; simpa using hW.end_left (l := tl + 1) (by omega) (by omega)
  have hA : ∃ n ≤ Lx, x tl = p n := by
    rcases hP.end_cases hl'1 hl'M hend with h | h
    · refine ⟨l' - 1, ?_, h⟩
      by_contra hc
      exact hout (l' - 1) (by omega) (by omega) (h ▸ htlT)
    · refine ⟨l', ?_, h⟩
      by_contra hc
      exact hout l' (by omega) hl'M (h ▸ htlT)
  -- the last visit to `p 0, …, p Lx`
  set ts := Nat.findGreatest (fun t => ∃ n ≤ Lx, x t = p n) m with hts
  have htsA : ∃ n ≤ Lx, x ts = p n :=
    Nat.findGreatest_spec (P := fun t => ∃ n ≤ Lx, x t = p n) htlm hA
  have htsm : ts ≤ m := Nat.findGreatest_le m
  have htlts : tl ≤ ts := Nat.le_findGreatest htlm hA
  obtain ⟨n, hn, hxn⟩ := htsA
  refine ⟨ts, n, htsm, hn, hxn, fun l h1 h2 => hafter l (by omega) h2, fun l h1 h2 n' hn' h => ?_⟩
  exact Nat.findGreatest_is_greatest (P := fun t => ∃ n ≤ Lx, x t = p n) h1 h2 ⟨n', hn', h⟩

/-- **Splicing two walks onto a chain** (Jing's `P₅`, `P₆`). -/
theorem splice_two {p : ℕ → V} {q : ℕ → ι} {M Lx : ℕ} (hP : IsWalk ends s p q M)
    (hqinj : ∀ a b, 1 ≤ a → a ≤ M → 1 ≤ b → b ≤ M → q a = q b → a = b) (hLM : Lx ≤ M)
    {T : Finset V} (hout : ∀ n, Lx < n → n ≤ M → p n ∉ T) {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι}
    {m₁ m₂ : ℕ} (hW₁ : IsWalk ends s x₁ g₁ m₁) (hW₂ : IsWalk ends s x₂ g₂ m₂)
    (h₁0 : x₁ 0 ∈ T) (h₁m : x₁ m₁ ∉ T) (h₂0 : x₂ 0 ∈ T) (h₂m : x₂ m₂ ∉ T)
    (hbd₁ : ∀ l, 1 ≤ l → l ≤ m₁ → IsBoundary ends T (g₁ l) → ∃ l', 1 ≤ l' ∧ l' ≤ M ∧ q l' = g₁ l)
    (hbd₂ : ∀ l, 1 ≤ l → l ≤ m₂ → IsBoundary ends T (g₂ l) → ∃ l', 1 ≤ l' ∧ l' ≤ M ∧ q l' = g₂ l)
    (hdisj : ∀ l₁ l₂, 1 ≤ l₁ → l₁ ≤ m₁ → 1 ≤ l₂ → l₂ ≤ m₂ → g₁ l₁ ≠ g₂ l₂) :
    ∃ (F₅ F₆ : Finset ι) (e₅ e₆ : V), Reaches ends s F₅ (p 0) e₅ ∧ Reaches ends s F₆ (p Lx) e₆ ∧
      Disjoint F₅ F₆ ∧ ((e₅ = x₁ m₁ ∧ e₆ = x₂ m₂) ∨ (e₅ = x₂ m₂ ∧ e₆ = x₁ m₁)) ∧
      ∀ i ∈ F₅ ∪ F₆, (∃ l, 1 ≤ l ∧ l ≤ Lx ∧ q l = i) ∨
        (((∃ l, 1 ≤ l ∧ l ≤ m₁ ∧ g₁ l = i) ∨ (∃ l, 1 ≤ l ∧ l ≤ m₂ ∧ g₂ l = i)) ∧
          ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T)) := by
  obtain ⟨t₁, n₁, ht₁, hn₁, hx₁, hT₁, hN₁⟩ := walk_tail hP hLM hout hW₁ h₁0 h₁m hbd₁
  obtain ⟨t₂, n₂, ht₂, hn₂, hx₂, hT₂, hN₂⟩ := walk_tail hP hLM hout hW₂ h₂0 h₂m hbd₂
  -- tail edges are not edges of `p 0, …, p Lx`
  have tailNot : ∀ {x : ℕ → V} {g : ℕ → ι} {m t : ℕ}, IsWalk ends s x g m →
      (∀ l, t < l → l ≤ m → ∀ n' ≤ Lx, x l ≠ p n') →
      ∀ l, t < l → l ≤ m → ∀ l', 1 ≤ l' → l' ≤ Lx → g l ≠ q l' := by
    intro x g m t hW hN l hl hlm l' hl'1 hl'L heq
    have h := hW.end_right (l := l) (by omega) hlm
    rw [heq] at h
    rcases hP.end_cases hl'1 (by omega) h with h' | h'
    · exact hN l hl hlm (l' - 1) (by omega) h'
    · exact hN l hl hlm l' hl'L h'
  -- tail edges are not inside `T`
  have tailOut : ∀ {x : ℕ → V} {g : ℕ → ι} {m t : ℕ}, IsWalk ends s x g m →
      (∀ l, t < l → l ≤ m → x l ∉ T) → ∀ l, t < l → l ≤ m →
        ¬ ((ends (g l)).1 ∈ T ∧ (ends (g l)).2 ∈ T) := by
    intro x g m t hW hT' l hl hlm ⟨h1, h2⟩
    rcases hW.end_right (l := l) (by omega) hlm with h | h
    · exact hT' l hl hlm (h ▸ h1)
    · exact hT' l hl hlm (h ▸ h2)
  have hR₁ : Reaches ends s (segE g₁ t₁ m₁) (p n₁) (x₁ m₁) := hx₁ ▸ hW₁.reaches_seg ht₁ le_rfl
  have hR₂ : Reaches ends s (segE g₂ t₂ m₂) (p n₂) (x₂ m₂) := hx₂ ▸ hW₂.reaches_seg ht₂ le_rfl
  -- the generic assembly, for `na ≤ nb`
  have assemble : ∀ (xa xb : ℕ → V) (ga gb : ℕ → ι) (ma mb ta tb na nb : ℕ),
      IsWalk ends s xa ga ma → IsWalk ends s xb gb mb → na ≤ nb → nb ≤ Lx →
      (∀ l, ta < l → l ≤ ma → ∀ n' ≤ Lx, xa l ≠ p n') →
      (∀ l, tb < l → l ≤ mb → ∀ n' ≤ Lx, xb l ≠ p n') →
      (∀ l, ta < l → l ≤ ma → xa l ∉ T) → (∀ l, tb < l → l ≤ mb → xb l ∉ T) →
      (∀ la lb, 1 ≤ la → la ≤ ma → 1 ≤ lb → lb ≤ mb → ga la ≠ gb lb) →
      Reaches ends s (segE ga ta ma) (p na) (xa ma) →
      Reaches ends s (segE gb tb mb) (p nb) (xb mb) →
      Reaches ends s (segE q 0 na ∪ segE ga ta ma) (p 0) (xa ma) ∧
        Reaches ends s (segE q nb Lx ∪ segE gb tb mb) (p Lx) (xb mb) ∧
        Disjoint (segE q 0 na ∪ segE ga ta ma) (segE q nb Lx ∪ segE gb tb mb) ∧
        ∀ i ∈ (segE q 0 na ∪ segE ga ta ma) ∪ (segE q nb Lx ∪ segE gb tb mb),
          (∃ l, 1 ≤ l ∧ l ≤ Lx ∧ q l = i) ∨
            (((∃ l, 1 ≤ l ∧ l ≤ ma ∧ ga l = i) ∨ (∃ l, 1 ≤ l ∧ l ≤ mb ∧ gb l = i)) ∧
              ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T)) := by
    intro xa xb ga gb ma mb ta tb na nb hWa hWb hab hbL hNa hNb hTa hTb hdab hRa hRb
    refine ⟨(hP.reaches_seg (Nat.zero_le _) (by omega)).trans hRa,
      ((hP.reaches_seg hbL hLM).symm).trans hRb, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro i hi hi'
      rw [mem_union, mem_segE, mem_segE] at hi hi'
      rcases hi with ⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩ <;>
        rcases hi' with ⟨l', hl1', hl2', h'⟩ | ⟨l', hl1', hl2', h'⟩
      · have := hqinj l' l (by omega) (by omega) (by omega) (by omega) h'
        omega
      · exact tailNot hWb hNb l' (by omega) hl2' l (by omega) (by omega) h'
      · exact tailNot hWa hNa l (by omega) hl2 l' (by omega) (by omega) h'.symm
      · exact hdab l l' (by omega) hl2 (by omega) hl2' h'.symm
    · intro i hi
      simp only [mem_union, mem_segE] at hi
      rcases hi with (⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩) |
          (⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩)
      · exact Or.inl ⟨l, by omega, by omega, rfl⟩
      · exact Or.inr ⟨Or.inl ⟨l, by omega, hl2, rfl⟩, tailOut hWa hTa l (by omega) hl2⟩
      · exact Or.inl ⟨l, by omega, hl2, rfl⟩
      · exact Or.inr ⟨Or.inr ⟨l, by omega, hl2, rfl⟩, tailOut hWb hTb l (by omega) hl2⟩
  rcases le_total n₁ n₂ with h12 | h21
  · obtain ⟨hA, hB, hD, hC⟩ := assemble x₁ x₂ g₁ g₂ m₁ m₂ t₁ t₂ n₁ n₂ hW₁ hW₂ h12 hn₂ hN₁ hN₂
      hT₁ hT₂ hdisj hR₁ hR₂
    exact ⟨_, _, _, _, hA, hB, hD, Or.inl ⟨rfl, rfl⟩, hC⟩
  · obtain ⟨hA, hB, hD, hC⟩ := assemble x₂ x₁ g₂ g₁ m₂ m₁ t₂ t₁ n₂ n₁ hW₂ hW₁ h21 hn₁ hN₂ hN₁
      hT₂ hT₁ (fun la lb h1 h2 h3 h4 h => hdisj lb la h3 h4 h1 h2 h.symm) hR₂ hR₁
    refine ⟨_, _, _, _, hA, hB, hD, Or.inr ⟨rfl, rfl⟩, fun i hi => ?_⟩
    rcases hC i hi with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, h'⟩

end GoldbergSeymour

-- Source module GoldbergSeymour.StageFrzFinal
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The final step of Lemma 4.6 on a stage

Stage version of `FrzState.final`: at a stop, splice the two walks onto the chain, interchange
`π`/`α'` outside the stage, and apply `A3State.init` and `A3State.false` (Lemma 4.5 on stages).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ}
  {z : V} {π : Fin k} {H : Finset ι} {a₁ a₂ u v ω : V} {ε : Fin k}
  {Fm : Finset (Fin k)} {Ω : Prop} {c₀ : ι → Fin k}

set_option maxHeartbeats 4000000 in
/-- **The final step of Lemma 4.6 on a stage.** -/
theorem FrzStateS.final [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm Ω c₀ c S α)
    {p : ℕ → V} {q : ℕ → ι} {M lx Lx r' : ℕ} (hP : IsChainPath ends s c π α p q M)
    (hp0 : p 0 = z) (hlxL : lx < Lx) (hLM : Lx < M)
    (havoid : ∀ l, lx < l → l ≤ M → p l ∉ S)
    (hFe : ∀ i ∈ H, i ∈ s → c i = α → ∃ l, lx < l ∧ l ≤ M ∧ q l = i)
    (hnoα : ∀ x ∈ stage ends s c e α₀ δ j, ¬ Misses ends s c x α)
    (hpLT : p Lx ∈ stage ends s c e α₀ δ j)
    (hlast : ∀ n', Lx < n' → n' ≤ M → p n' ∉ stage ends s c e α₀ δ j)
    (hE : IsExit ends s c π α (stage ends s c e α₀ δ j) (fun n' => p (Lx + n'))
      (fun n' => q (Lx + n')) (M - Lx))
    (hr' : p Lx ∈ layer ends s c (Wset ends s c e α₀ δ j) r')
    (hmin : ∀ m < r', p Lx ∉ layer ends s c (Wset ends s c e α₀ δ j) m)
    (hεS' : ∃ x ∈ layer ends s c (Wset ends s c e α₀ δ j) r', Misses ends s c x ε)
    (hεin : ∀ i ∈ H, i ∈ s → c i = ε →
      (ends i).1 ∈ stage ends s c e α₀ δ j ∧ (ends i).2 ∈ stage ends s c e α₀ δ j)
    {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ} (hW₁ : IsWalk ends s x₁ g₁ m₁)
    (hW₂ : IsWalk ends s x₂ g₂ m₂)
    (h₁0 : x₁ 0 ∈ stage ends s c e α₀ δ j) (h₁m : x₁ m₁ ∉ stage ends s c e α₀ δ j)
    (h₂0 : x₂ 0 ∈ stage ends s c e α₀ δ j) (h₂m : x₂ m₂ ∉ stage ends s c e α₀ δ j)
    (hg₁H : ∀ l, 1 ≤ l → l ≤ m₁ → g₁ l ∈ H) (hg₂H : ∀ l, 1 ≤ l → l ≤ m₂ → g₂ l ∈ H)
    (hdisj : ∀ l₁ l₂, 1 ≤ l₁ → l₁ ≤ m₁ → 1 ≤ l₂ → l₂ ≤ m₂ → g₁ l₁ ≠ g₂ l₂)
    (hne : x₁ m₁ ≠ x₂ m₂)
    (hm₁ : ∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c (x₁ m₁) d)
    (hm₂ : ∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c (x₂ m₂) d) : False := by
  set W := Wset ends s c e α₀ δ j with hWdef
  set T := stage ends s c e α₀ δ j with hTdef
  obtain ⟨r, hSeq⟩ := h.pre
  have hc := h.proper
  have hadm := h.adm
  have hST : S ⊆ T := hSeq ▸ layer_Wset_subset_stage j r
  have hcl : Closed ends s c T := stage_closed j
  have hel : Elementary ends s c T := elementary_stage hloop hdeg hno he hNB hc hadm hjn
  have hWS : W ⊆ S := hSeq ▸ subset_layer W r
  have hzS := h.zS
  have hzT : z ∈ T := hST hzS
  have hzπ := h.zπ
  have hx'S : p Lx ∉ S := havoid Lx hlxL hLM.le
  -- the prefix up to `p Lx`
  have hrr' : r < r' := by
    by_contra hle
    push Not at hle
    exact hx'S (hSeq ▸ layer_mono W hle hr')
  set S' := layer ends s c W r' with hS'def
  have hSS' : S ⊆ S' := hSeq ▸ layer_mono W hrr'.le
  have hS'T : S' ⊆ T := layer_Wset_subset_stage j r'
  -- Jing's `P₅`, `P₆`
  have hbd : ∀ {x : ℕ → V} {g : ℕ → ι} {m : ℕ}, (∀ l, 1 ≤ l → l ≤ m → g l ∈ H) →
      IsWalk ends s x g m → ∀ l, 1 ≤ l → l ≤ m → IsBoundary ends T (g l) →
        ∃ l', 1 ≤ l' ∧ l' ≤ M ∧ q l' = g l := by
    intro x g m hgH hW l h1 hlm hb
    have hi := hW.mem l h1 hlm
    have hcα : c (g l) = α := by
      rcases h.col _ (hgH l h1 hlm) hi with hA | hεc
      · exact Allowed.eq_of_boundary hcl hST hi hb hA
      · exfalso
        obtain ⟨x0, hx0, hx0ε⟩ := hεS'
        exact hcl _ hi hb x0 (hS'T hx0) (by rw [hεc]; exact hx0ε)
    obtain ⟨l', hl', hl'M, hq⟩ := hFe _ (hgH l h1 hlm) hi hcα
    exact ⟨l', by omega, hl'M, hq⟩
  obtain ⟨F₅, F₆, e₅, e₆, hR₅, hR₆, hD, hends, hF⟩ :=
    splice_two hP.isWalk (fun a b ha1 ha2 hb1 hb2 hab => hP.edge_inj ha1 ha2 hb1 hb2 hab) hLM.le
      (T := T) hlast hW₁ hW₂ h₁0 h₁m h₂0 h₂m (hbd hg₁H hW₁) (hbd hg₂H hW₂) hdisj
  have he₅T : e₅ ∉ T := by rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have he₆T : e₆ ∉ T := by rcases hends with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
  have he56 : e₅ ≠ e₆ := by
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact hne.symm
  have hm₅ : ∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c e₅ d := by
    rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have hm₆ : ∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c e₆ d := by
    rcases hends with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
  -- colours of the edges of `P₅ ∪ P₆` under `c`
  have hcolF : ∀ i ∈ F₅ ∪ F₆, i ∈ s → ((c i = π ∨ c i = α) ∧ ∃ l, 1 ≤ l ∧ l ≤ Lx ∧ q l = i) ∨
      (Allowed ends s c S α (c i) ∧ ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T)) := by
    intro i hiF hi
    rcases hF i hiF with ⟨l, hl1, hl2, rfl⟩ | ⟨hw, hnot⟩
    · exact Or.inl ⟨hP.col l hl1 (by omega), l, hl1, hl2, rfl⟩
    · refine Or.inr ⟨?_, hnot⟩
      have hiH : i ∈ H := by
        rcases hw with ⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩
        · exact hg₁H l hl1 hl2
        · exact hg₂H l hl1 hl2
      rcases h.col i hiH hi with hA | hεc
      · exact hA
      · exact absurd (hεin i hiH hi hεc) hnot
  -- Jing's `ϕ`: interchange `π` and `α'` outside `T`
  obtain ⟨α', hα'⟩ := exists_misses hdeg s c (p Lx)
  have hzx' : z ≠ p Lx := fun h' => hx'S (h' ▸ hzS)
  have hα'π : α' ≠ π := fun h' => hel _ hpLT z hzT hzx'.symm α' hα' (h' ▸ hzπ)
  have hα'α : α' ≠ α := fun h' => hnoα _ hpLT (h' ▸ hα')
  have hα'S : ∀ y ∈ S, ¬ Misses ends s c y α' := fun y hy hyα =>
    hel _ hpLT y (hST hy) (fun h' => hx'S (h' ▸ hy)) α' hα' hyα
  have hK : KempeClosed ends s c π α' {v | v ∉ T} := hcl.kempeClosed_compl hzT hpLT hzπ hα'
  set φ := kempeSwap ends c π α' {v | v ∉ T} with hφdef
  have hφp : ProperOn ends s φ := hc.kempeSwap hK
  have hA : AgreeAt ends s c φ T := agreeAt_kempeSwap_of_disjoint hK (fun v hv h => h hv)
  have hIn : AgreeIn ends s c φ T := hA.agreeIn
  have hcl' : Closed ends s φ T := hA.closed_iff.mp hcl
  have hel' : Elementary ends s φ T := hA.elementary_iff.mp hel
  -- the stage and its layers under `φ`
  have hstall : ∀ i ≤ j, stage ends s φ e α₀ δ i = stage ends s c e α₀ δ i :=
    stage_eq_of_agree_adm hc hloop hadm hEU hA
  have hst : stage ends s φ e α₀ δ j = T := hstall j le_rfl
  have hadm' : Adm ends s e φ α₀ j := hadm.of_agreeAt hA
  have hlay : ∀ m ≤ r' + 1, layer ends s φ (Wset ends s φ e α₀ δ j) m = layer ends s c W m := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      exact layer_congr (hA.mono (layer_Wset_subset_stage 0 r'))
    · obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
      exact layer_wset_eq_of_agree hc hloop hφp hαE h7 hEU (stage_mono (Nat.sub_le j 1)) hA hIn
        (hA.mono (layer_Wset_subset_stage j r'))
  have hS'φ : layer ends s φ (Wset ends s φ e α₀ δ j) r' = S' := hlay r' (by omega)
  -- the exit under `φ`
  have hE' : IsExit ends s φ α' α T (fun n' => p (Lx + n')) (fun n' => q (Lx + n')) (M - Lx) := by
    have := hE.swap_out' hcl hzT hpLT hzπ hα'
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h.πα.symm hα'α.symm] at this
  have hxj1 : 1 ≤ j → p Lx ∉ stage ends s φ e α₀ δ (j - 1) := fun hj1 h' => by
    rw [hstall (j - 1) (by omega)] at h'
    exact hx'S (hWS (stage_pred_subset_Wset hj1 h'))
  have hxr' : p Lx ∈ layer ends s φ (Wset ends s φ e α₀ δ j) r' := by rw [hS'φ]; exact hr'
  have hxmin' : ∀ m < r', p Lx ∉ layer ends s φ (Wset ends s φ e α₀ δ j) m := fun m hm => by
    rw [hlay m (by omega)]; exact hmin m hm
  have hzS' : z ∈ layer ends s φ (Wset ends s φ e α₀ δ j) r' := by rw [hS'φ]; exact hSS' hzS
  have hzπ' : Misses ends s φ z π := (hA.misses_iff hzT π).mp hzπ
  have hα'φ : Misses ends s φ (p Lx) α' := (hA.misses_iff hpLT α').mp hα'
  have hnoα' : ∀ x ∈ T, ¬ Misses ends s φ x α := fun x hx h' =>
    hnoα x hx ((hA.misses_iff hx α).mpr h')
  -- allowed colours under `φ`
  have hAll : ∀ d, (d = π ∨ d = α' ∨ d = α ∨ ∃ y ∈ S', Misses ends s c y d) →
      Allowed ends s φ (layer ends s φ (Wset ends s φ e α₀ δ j) r') α d := by
    rw [hS'φ]
    rintro d (rfl | rfl | rfl | ⟨y, hy, hyd⟩)
    · exact Or.inr ⟨z, hSS' hzS, hzπ'⟩
    · exact Or.inr ⟨p Lx, hr', hα'φ⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y, hy, (hA.misses_iff (hS'T hy) d).mp hyd⟩
  have hAllS : ∀ d, Allowed ends s c S α d → (d = α ∨ ∃ y ∈ S', Misses ends s c y d) := by
    rintro d (rfl | ⟨y, hy, hyd⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨y, hSS' hy, hyd⟩
  -- `π`-edges not inside `T` become `α'`
  have hπout : ∀ i ∈ s, c i = π → ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) → φ i = α' := by
    intro i hi hci hnot
    have h1 : (ends i).1 ∉ T := by
      intro h1
      have h2 : (ends i).2 ∉ T := fun h2 => hnot ⟨h1, h2⟩
      exact hcl i hi (Or.inl ⟨h1, h2⟩) z hzT (by rw [hci]; exact hzπ)
    rw [hφdef, kempeSwap_mem_or (Or.inl hci), if_pos (show (ends i).1 ∈ {v | v ∉ T} from h1), hci,
      Equiv.swap_apply_left]
  have hmissφ : ∀ x, x ∉ T → (∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c x d) →
      ∃ a, Allowed ends s φ (layer ends s φ (Wset ends s φ e α₀ δ j) r') α a ∧ Misses ends s φ x a := by
    rintro x hxT ⟨d, hd, hxd⟩
    have hxC : x ∈ {v | v ∉ T} := hxT
    refine ⟨Equiv.swap π α' d, ?_, (misses_kempeSwap_of_mem_iff hK hxC _).mpr
      (by rw [Equiv.swap_apply_self]; exact hxd)⟩
    by_cases h1 : d = π
    · rw [h1, Equiv.swap_apply_left]; exact hAll _ (Or.inr (Or.inl rfl))
    by_cases h2 : d = α'
    · rw [h2, Equiv.swap_apply_right]; exact hAll _ (Or.inl rfl)
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    apply hAll
    rcases hd with hA' | rfl
    · rcases hAllS _ hA' with h'' | h''
      · exact Or.inr (Or.inr (Or.inl h''))
      · exact Or.inr (Or.inr (Or.inr h''))
    · obtain ⟨x0, hx0, hx0ε⟩ := hεS'
      exact Or.inr (Or.inr (Or.inr ⟨x0, hx0, hx0ε⟩))
  have hF1 : ∀ i ∈ F₅ ∪ F₆, i ∈ s → Allowed ends s φ (layer ends s φ (Wset ends s φ e α₀ δ j) r') α (φ i) := by
    intro i hiF hi
    have hcases : φ i = c i ∨ φ i = π ∨ φ i = α' := kempeSwap_col_cases i
    rcases hcases with h' | h' | h'
    · rw [h']
      apply hAll
      rcases hcolF i hiF hi with ⟨hc' | hc', -⟩ | ⟨hA', -⟩
      · exact Or.inl hc'
      · exact Or.inr (Or.inr (Or.inl hc'))
      · rcases hAllS _ hA' with h'' | h''
        · exact Or.inr (Or.inr (Or.inl h''))
        · exact Or.inr (Or.inr (Or.inr h''))
    · rw [h']; exact hAll _ (Or.inl rfl)
    · rw [h']; exact hAll _ (Or.inr (Or.inl rfl))
  have hF2 : ∀ i ∈ F₅ ∪ F₆, i ∈ s → (ends i).1 ∈ T → (ends i).2 ∈ T → φ i ≠ α' := by
    intro i hiF hi h1 h2
    rw [← hIn i hi h1 h2]
    rcases hcolF i hiF hi with ⟨hc' | hc', -⟩ | ⟨-, hnot⟩
    · rw [hc']; exact hα'π.symm
    · rw [hc']; exact hα'α.symm
    · exact absurd ⟨h1, h2⟩ hnot
  have hF3 : ∀ i ∈ F₅ ∪ F₆, i ∈ s → ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) → φ i ≠ π := by
    intro i hiF hi hnot hφπ
    have hpair : φ i = c i ∨ φ i = Equiv.swap π α' (c i) := kempeSwap_mem_pair
    rcases hpair with h' | h'
    · have hci : c i = π := h'.symm.trans hφπ
      rw [hπout i hi hci hnot] at hφπ
      exact hα'π hφπ
    · have hci : c i = α' := by
        rw [h'] at hφπ
        have := congrArg (Equiv.swap π α') hφπ
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
      rcases hcolF i hiF hi with ⟨hc' | hc', -⟩ | ⟨hA', -⟩
      · exact hα'π (hci.symm.trans hc')
      · exact hα'α (hci.symm.trans hc')
      · rcases hA' with h'' | ⟨y, hy, hyd⟩
        · exact hα'α (hci.symm.trans h'')
        · exact hα'S y hy (hci ▸ hyd)
  obtain ⟨c', S'', α'', hst''⟩ := A3State.init (F₁ := F₅) (F₂ := F₆) (a₁ := p 0)
    (a₂ := p Lx) (u := e₅) (v := e₆) (z := z) (π := π) (N := j) hloop hdeg hno he hNB hEU le_rfl
    hjn hφp hadm' (by rw [hst]; exact hE') hα'φ (by rw [hst]; exact hnoα') hxj1 hxr' hxmin' hzS'
    hzπ' hα'π.symm (by rw [hp0]; exact hzS') hxr' (by rw [hst]; exact he₅T)
    (by rw [hst]; exact he₆T) hF1 (by rw [hst]; exact hF2) (by rw [hst]; exact hF3)
    (hmissφ e₅ he₅T hm₅) (hmissφ e₆ he₆T hm₆)
  exact hst''.false hloop hdeg hno he hNB hEU hjn he56 hR₅ hR₆ hD

end GoldbergSeymour

-- Source module GoldbergSeymour.PathSplice2
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Splicing a walk at its first meeting with a chain (Jing's `Q₂`, `Q₃` in Lemma 4.6)

Let `p` be a walk with injective edges and `lb ≤ lw ≤ ly` positions on it. A walk `X` ending
at `p lw` first meets `p lb, …, p ly` at some `p k₀`. Cutting `X` there and using the pieces
of `p` on both sides of `lw` gives two edge-disjoint walks from `p lb` and `p ly` (in some order)
to `p lw` and to the start of `X` (`splice_first_meet`).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι}

omit [DecidableEq V] in
/-- A segment of a walk is a walk. -/
theorem IsWalk.seg {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hW : IsWalk ends s x g m) {lo hi : ℕ}
    (hlh : lo ≤ hi) (hhm : hi ≤ m) :
    IsWalk ends s (fun l => x (lo + l)) (fun l => g (lo + l)) (hi - lo) := by
  refine ⟨fun l h1 hl => hW.mem _ (by omega) (by omega), fun l h1 hl => ?_⟩
  have hJ := hW.joins (lo + l) (by omega) (by omega)
  have e : lo + l - 1 = lo + (l - 1) := by omega
  rw [e] at hJ
  exact hJ

/-- All edges `f 1, …, f n` lie in `E`. -/
def EdgesIn (f : ℕ → ι) (n : ℕ) (E : Set ι) : Prop := ∀ a, 1 ≤ a → a ≤ n → f a ∈ E

theorem EdgesIn.rev {f : ℕ → ι} {n : ℕ} {E : Set ι} (h : EdgesIn f n E) :
    EdgesIn (fun l => f (n + 1 - l)) n E := fun a h1 h2 => h _ (by omega) (by omega)

theorem EdgesIn.append {f g : ℕ → ι} {m n : ℕ} {E F : Set ι} (hf : EdgesIn f m E)
    (hg : EdgesIn g n F) :
    EdgesIn (fun l => if l ≤ m then f l else g (l - m)) (m + n) (E ∪ F) := by
  intro a h1 h2
  by_cases ha : a ≤ m
  · simp only [ha, if_true]; exact Or.inl (hf a h1 ha)
  · simp only [ha, if_false]; exact Or.inr (hg (a - m) (by omega) (by omega))

theorem EdgesIn.seg {g : ℕ → ι} {lo hi : ℕ} :
    EdgesIn (fun l => g (lo + l)) (hi - lo) {i | ∃ l, lo < l ∧ l ≤ hi ∧ g l = i} :=
  fun a h1 h2 => ⟨lo + a, by omega, by omega, rfl⟩

theorem EdgesIn.disj {f₁ f₂ : ℕ → ι} {n₁ n₂ : ℕ} {E₁ E₂ : Set ι} (h₁ : EdgesIn f₁ n₁ E₁)
    (h₂ : EdgesIn f₂ n₂ E₂) (hE : ∀ i ∈ E₁, i ∉ E₂) :
    ∀ a b, 1 ≤ a → a ≤ n₁ → 1 ≤ b → b ≤ n₂ → f₁ a ≠ f₂ b := fun a b ha1 ha2 hb1 hb2 h =>
  hE _ (h₁ a ha1 ha2) (h ▸ h₂ b hb1 hb2)

theorem EdgesIn.mono {f : ℕ → ι} {n : ℕ} {E F : Set ι} (h : EdgesIn f n E) (hEF : E ⊆ F) :
    EdgesIn f n F := fun a h1 h2 => hEF (h a h1 h2)

theorem append_end {x y : ℕ → V} {m n : ℕ} (hxy : x m = y 0) :
    (fun l => if l ≤ m then x l else y (l - m)) (m + n) = y n := by
  simp only
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hxy]
  · rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem append_start {x y : ℕ → V} {m : ℕ} :
    (fun l => if l ≤ m then x l else y (l - m)) 0 = x 0 := by simp

/-- **Splicing a walk at its first meeting with `p lb, …, p ly`.** -/
theorem splice_first_meet {p : ℕ → V} {q : ℕ → ι} {M : ℕ} (hP : IsWalk ends s p q M)
    (hqinj : ∀ a b, 1 ≤ a → a ≤ M → 1 ≤ b → b ≤ M → q a = q b → a = b) {lb lw ly : ℕ}
    (h1 : lb ≤ lw) (h2 : lw ≤ ly) (h3 : ly ≤ M) {X : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hX : IsWalk ends s X g m) (hXm : X m = p lw) :
    ∃ (Y₁ Y₂ : ℕ → V) (f₁ f₂ : ℕ → ι) (n₁ n₂ : ℕ), IsWalk ends s Y₁ f₁ n₁ ∧
      IsWalk ends s Y₂ f₂ n₂ ∧ ((Y₁ 0 = p lb ∧ Y₂ 0 = p ly) ∨ (Y₁ 0 = p ly ∧ Y₂ 0 = p lb)) ∧
      Y₁ n₁ = p lw ∧ Y₂ n₂ = X 0 ∧
      (∀ a b, 1 ≤ a → a ≤ n₁ → 1 ≤ b → b ≤ n₂ → f₁ a ≠ f₂ b) ∧
      EdgesIn f₁ n₁ ({i | ∃ l, lb < l ∧ l ≤ ly ∧ q l = i} ∪ {i | ∃ l, 0 < l ∧ l ≤ m ∧ g l = i}) ∧
      EdgesIn f₂ n₂ ({i | ∃ l, lb < l ∧ l ≤ ly ∧ q l = i} ∪ {i | ∃ l, 0 < l ∧ l ≤ m ∧ g l = i}) := by
  have hex : ∃ t, t ≤ m ∧ ∃ k, lb ≤ k ∧ k ≤ ly ∧ X t = p k := ⟨m, le_rfl, lw, h1, h2, hXm⟩
  set t₀ := Nat.find hex with ht₀
  obtain ⟨ht₀m, k₀, hk₀1, hk₀2, hXk⟩ := Nat.find_spec hex
  have hfirst : ∀ t < t₀, ∀ k, lb ≤ k → k ≤ ly → X t ≠ p k := fun t ht k hk1 hk2 h =>
    Nat.find_min hex ht ⟨by omega, k, hk1, hk2, h⟩
  -- the reversed first piece of `X`, from `p k₀` to `X 0`
  have hR : IsWalk ends s (fun l => X (t₀ - l)) (fun l => g (t₀ + 1 - l)) t₀ :=
    (IsWalk.mk (fun l h1 hl => hX.mem l h1 (by omega)) (fun l h1 hl => hX.joins l h1 (by omega))).rev
  have hRE : EdgesIn (fun l => g (t₀ + 1 - l)) t₀ {i | ∃ l, 0 < l ∧ l ≤ t₀ ∧ g l = i} :=
    EdgesIn.rev (fun a h1 h2 => ⟨a, by omega, h2, rfl⟩)
  -- edges of `X` before `t₀` are not edges of `p lb, …, p ly`
  have hXq : ∀ i ∈ {i | ∃ l, 0 < l ∧ l ≤ t₀ ∧ g l = i},
      ∀ lo hi, lb ≤ lo → hi ≤ ly → i ∉ {i | ∃ l, lo < l ∧ l ≤ hi ∧ q l = i} := by
    rintro i ⟨l, hl1, hl2, rfl⟩ lo hi hlo hhi ⟨l', hl'1, hl'2, heq⟩
    have hend := hX.end_left (l := l) (by omega) (by omega)
    rw [← heq] at hend
    rcases hP.end_cases (l := l') (by omega) (by omega) hend with h | h
    · exact hfirst (l - 1) (by omega) (l' - 1) (by omega) (by omega) h
    · exact hfirst (l - 1) (by omega) l' (by omega) (by omega) h
  have hqq : ∀ lo hi lo' hi', hi ≤ lo' → ∀ i ∈ {i | ∃ l, lo < l ∧ l ≤ hi ∧ q l = i},
      hi' ≤ M → i ∉ {i | ∃ l, lo' < l ∧ l ≤ hi' ∧ q l = i} := by
    rintro lo hi lo' hi' hle i ⟨l, hl1, hl2, rfl⟩ hM ⟨l', hl'1, hl'2, heq⟩
    have := hqinj l' l (by omega) (by omega) (by omega) (by omega) heq
    omega
  have hsub : ∀ lo hi, lb ≤ lo → hi ≤ ly → {i | ∃ l, lo < l ∧ l ≤ hi ∧ q l = i} ⊆
      {i | ∃ l, lb < l ∧ l ≤ ly ∧ q l = i} ∪ {i | ∃ l, 0 < l ∧ l ≤ m ∧ g l = i} := by
    rintro lo hi hlo hhi i ⟨l, hl1, hl2, rfl⟩
    exact Or.inl ⟨l, by omega, by omega, rfl⟩
  have hsubX : {i | ∃ l, 0 < l ∧ l ≤ t₀ ∧ g l = i} ⊆
      {i | ∃ l, lb < l ∧ l ≤ ly ∧ q l = i} ∪ {i | ∃ l, 0 < l ∧ l ≤ m ∧ g l = i} := by
    rintro i ⟨l, hl1, hl2, rfl⟩
    exact Or.inr ⟨l, hl1, by omega, rfl⟩
  rcases le_or_gt k₀ lw with hk | hk
  · -- `Y₁ = p[ly → lw]`, `Y₂ = p[lb → k₀] ++ X[t₀ → 0]`
    have hA := (hP.seg h2 h3).rev
    have hxy : (fun l => p (lb + l)) (k₀ - lb) = (fun l => X (t₀ - l)) 0 := by
      simp only [Nat.sub_zero]; rw [Nat.add_sub_cancel' hk₀1, hXk]
    have hB := (hP.seg hk₀1 (by omega)).append hR hxy
    have hAE := (EdgesIn.seg (g := q) (lo := lw) (hi := ly)).rev
    have hBE := (EdgesIn.seg (g := q) (lo := lb) (hi := k₀)).append hRE
    refine ⟨_, _, _, _, _, _, hA, hB, Or.inr ⟨?_, ?_⟩, ?_, ?_, hAE.disj hBE ?_,
      hAE.mono (hsub lw ly (by omega) le_rfl), hBE.mono (Set.union_subset (hsub lb k₀ le_rfl hk₀2)
        hsubX)⟩
    · simp only [Nat.sub_zero]; rw [Nat.add_sub_cancel' h2]
    · rw [if_pos (Nat.zero_le _), Nat.add_zero]
    · simp only [Nat.sub_self, Nat.add_zero]
    · split_ifs with hc
      · have h0 : t₀ = 0 := by omega
        rw [show lb + (k₀ - lb + t₀) = k₀ by omega, ← hXk]; exact congrArg X h0
      · rw [show t₀ - (k₀ - lb + t₀ - (k₀ - lb)) = 0 by omega]
    · rintro i hi (hi' | hi')
      · exact hqq lb k₀ lw ly hk i hi' h3 hi
      · exact hXq i hi' lw ly (by omega) le_rfl hi
  · -- `Y₁ = p[lb → lw]`, `Y₂ = p[ly → k₀] ++ X[t₀ → 0]`
    have hA := hP.seg h1 (by omega)
    have hxy : (fun l => (fun l => p (k₀ + l)) (ly - k₀ - l)) (ly - k₀) =
        (fun l => X (t₀ - l)) 0 := by
      simp only [Nat.sub_self, Nat.add_zero, Nat.sub_zero]; exact hXk.symm
    have hB := (hP.seg hk₀2 h3).rev.append hR hxy
    have hAE := EdgesIn.seg (g := q) (lo := lb) (hi := lw)
    have hBE := (EdgesIn.seg (g := q) (lo := k₀) (hi := ly)).rev.append hRE
    refine ⟨_, _, _, _, _, _, hA, hB, Or.inl ⟨?_, ?_⟩, ?_, ?_, hAE.disj hBE ?_,
      hAE.mono (hsub lb lw le_rfl h2), hBE.mono (Set.union_subset (hsub k₀ ly hk₀1 le_rfl)
        hsubX)⟩
    · simp
    · rw [if_pos (Nat.zero_le _), Nat.sub_zero, Nat.add_sub_cancel' hk₀2]
    · show p (lb + (lw - lb)) = p lw
      rw [Nat.add_sub_cancel' h1]
    · split_ifs with hc
      · have h0 : t₀ = 0 := by omega
        rw [show k₀ + (ly - k₀ - (ly - k₀ + t₀)) = k₀ by omega, ← hXk]; exact congrArg X h0
      · rw [show t₀ - (ly - k₀ + t₀ - (ly - k₀)) = 0 by omega]
    · rintro i hi (hi' | hi')
      · exact hqq lb lw k₀ ly hk.le i hi h3 hi'
      · exact hXq i hi' lb lw le_rfl h2 hi

end GoldbergSeymour

-- Source module GoldbergSeymour.StageA46Phase2
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The second phase of Lemma 4.6 on a stage

Stage version of `FrzState.phase2_false` (no ear invariant is needed).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}

variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ}
  {z : V} {π τ η : Fin k} {H F₁ F₂ : Finset ι} {a₁ a₂ u v ω : V}
  {Fm : Finset (Fin k)} {c₀ : ι → Fin k} {p₁ : ℕ → V} {q₁ : ℕ → ι} {M₁ lw : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The second phase of Lemma 4.6 is contradictory.** -/
theorem FrzStateS.phase2_false [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    (hτη : τ ≠ η) (hπη : π ≠ η) (hπFm : π ∉ Fm)
    {c : ι → Fin k} {S : Finset V} {αi : Fin k}
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω η Fm False c₀ c S αi)
    (hτFm : τ ∈ Fm)
    (hP₁ : IsChainPath ends s c₀ τ η p₁ q₁ M₁) (hM₁ : 1 ≤ M₁)
    (hend₁ : MissAB ends s c₀ τ η (p₁ M₁)) (hr₀ : Misses ends s c₀ (p₁ 0) τ)
    (hr₀S : p₁ 0 ∈ S) (hlw : lw ≤ M₁) (hω : p₁ lw = ω)
    (hInv : ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ S)
    (hηT : ∀ x ∈ stage ends s c e α₀ δ j, ¬ Misses ends s c x η)
    (hmeet : ∃ l, lw ≤ l ∧ l ≤ M₁ ∧ p₁ l ∈ stage ends s c e α₀ δ j)
    (hηH : ∀ i ∈ H, i ∈ s → c₀ i = η → ∃ l, lw < l ∧ l ≤ M₁ ∧ q₁ l = i)
    (huv : u ≠ v) (huω : u ≠ ω) (hvω : v ≠ ω)
    (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) (hFH : F₁ ∪ F₂ ⊆ H)
    {xu xv xpu xpv : ℕ → V} {gu gv gpu gpv : ℕ → ι} {mu mv mpu mpv : ℕ}
    (hXu : IsWalk ends s xu gu mu) (hXv : IsWalk ends s xv gv mv)
    (hXu0 : xu 0 = a₁) (hXum : xu mu = u) (hXv0 : xv 0 = a₂) (hXvm : xv mv = v)
    (hXuH : EdgesIn gu mu H) (hXvH : EdgesIn gv mv H)
    (hXuv : ∀ a b, 1 ≤ a → a ≤ mu → 1 ≤ b → b ≤ mv → gu a ≠ gv b)
    (hXpu : IsWalk ends s xpu gpu mpu) (hXpv : IsWalk ends s xpv gpv mpv)
    (hXpu0 : xpu 0 = u) (hXpum : xpu mpu = ω) (hXpv0 : xpv 0 = v) (hXpvm : xpv mpv = ω)
    (hXpuH : EdgesIn gpu mpu H) (hXpvH : EdgesIn gpv mpv H) : False := by
  set T₁ := stage ends s c e α₀ δ j with hT₁def
  obtain ⟨r, hSeq⟩ := h.pre
  have hST : S ⊆ T₁ := hSeq ▸ layer_Wset_subset_stage j r
  have hc := h.proper
  have hel₁ : Elementary ends s c T₁ := elementary_stage hloop hdeg hno he hNB hc h.adm hjn
  -- the frozen chain `P₁` under `c`
  have hτz : τ ∈ insert η Fm := mem_insert_of_mem hτFm
  have hηz : η ∈ insert η Fm := mem_insert_self _ _
  have hP₁c : IsChainPath ends s c τ η p₁ q₁ M₁ := hP₁.of_frozen h.frozen hτz hηz
  have hend₁c : MissAB ends s c τ η (p₁ M₁) := hend₁.of_frozen h.frozen hτz hηz
  have hr₀c : Misses ends s c (p₁ 0) τ := (h.frozen.misses_iff _ hτz).mp hr₀
  have hqinj : ∀ a b, 1 ≤ a → a ≤ M₁ → 1 ≤ b → b ≤ M₁ → q₁ a = q₁ b → a = b :=
    fun a b ha1 ha2 hb1 hb2 hab => hP₁c.edge_inj ha1 ha2 hb1 hb2 hab
  -- `lb`: the last vertex of `P₁` in the prefix; `ly`: the last one in the rung
  set lb := Nat.findGreatest (fun l => p₁ l ∈ S) M₁ with hlbdef
  have hlbS : p₁ lb ∈ S := Nat.findGreatest_spec (P := fun l => p₁ l ∈ S) (Nat.zero_le _) hr₀S
  have hlbM : lb ≤ M₁ := Nat.findGreatest_le M₁
  have hafterS : ∀ l, lb < l → l ≤ M₁ → p₁ l ∉ S := fun l h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  have hlblw : lb < lw := by
    by_contra hc'
    exact hInv lb (by omega) hlbM hlbS
  obtain ⟨l₀, hl₀1, hl₀2, hl₀T⟩ := hmeet
  set ly := Nat.findGreatest (fun l => p₁ l ∈ T₁) M₁ with hlydef
  have hlyT : p₁ ly ∈ T₁ := Nat.findGreatest_spec (P := fun l => p₁ l ∈ T₁) hl₀2 hl₀T
  have hlyM : ly ≤ M₁ := Nat.findGreatest_le M₁
  have hlwly : lw ≤ ly := le_trans hl₀1 (Nat.le_findGreatest hl₀2 hl₀T)
  have hafterT : ∀ l, ly < l → l ≤ M₁ → p₁ l ∉ T₁ := fun l h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  -- colours
  have hαiτ : αi ≠ τ := fun h' => h.αFm (h' ▸ hτFm)
  have hαiη : αi ≠ η := h.αε
  have hπτ : π ≠ τ := fun h' => hπFm (h' ▸ hτFm)
  have hsegcol : ∀ i ∈ segE q₁ lb ly, c i = τ ∨ c i = η := by
    intro i hi
    obtain ⟨l, hl1, hl2, rfl⟩ := mem_segE.mp hi
    exact hP₁c.col l (by omega) (by omega)
  -- the paths `G₁ = P₁[lb, lw]`, `G₂ = P₁[lw, ly]` to `ω`
  have hG₁ : Reaches ends s (segE q₁ lb lw) (p₁ lb) ω :=
    hω ▸ hP₁c.isWalk.reaches_seg hlblw.le hlw
  have hG₂ : Reaches ends s (segE q₁ lw ly) (p₁ ly) ω :=
    hω ▸ (hP₁c.isWalk.reaches_seg hlwly hlyM).symm
  have hdisjG : Disjoint (segE q₁ lb lw) (segE q₁ lw ly) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    obtain ⟨l, hl1, hl2, rfl⟩ := mem_segE.mp h1
    obtain ⟨l', hl1', hl2', h'⟩ := mem_segE.mp h2
    have := hqinj l' l (by omega) (by omega) (by omega) (by omega) h'
    omega
  have hGH : segE q₁ lb lw ∪ segE q₁ lw ly ⊆ H ∪ segE q₁ lb ly := by
    intro i hi
    apply mem_union_right
    rcases mem_union.mp hi with h' | h' <;> obtain ⟨l, hl1, hl2, rfl⟩ := mem_segE.mp h' <;>
      exact mem_segE.mpr ⟨l, by omega, by omega, rfl⟩
  have hGε : ∀ i ∈ segE q₁ lb lw ∪ segE q₁ lw ly, i ∈ s → c i ≠ αi := by
    intro i hi _ hci
    have : i ∈ segE q₁ lb ly := by
      rcases mem_union.mp hi with h' | h' <;> obtain ⟨l, hl1, hl2, rfl⟩ := mem_segE.mp h' <;>
        exact mem_segE.mpr ⟨l, by omega, by omega, rfl⟩
    rcases hsegcol i this with h' | h'
    · exact hαiτ (hci.symm.trans h')
    · exact hαiη (hci.symm.trans h')
  have hmap : ∀ d, (Allowed ends s c S αi d ∨ d = η) → (Allowed ends s c S η d ∨ d = αi) := by
    rintro d ((h' | ⟨y, hy, hyd⟩) | h')
    · exact Or.inr h'
    · exact Or.inl (Or.inr ⟨y, hy, hyd⟩)
    · exact Or.inl (Or.inl h')
  -- the first state of the second phase
  have h₂ : FrzStateS ends s e α₀ δ j (p₁ 0) τ (H ∪ segE q₁ lb ly) a₁ a₂ u v ω αi {π} True
      c c S η := by
    refine ⟨hc, h.adm, h.pre, hr₀S, hr₀c, hτη, h.a₁S, h.a₂S,
      h.uS, h.vS, ?_, ?_, ?_, ?_, hαiη.symm, fun h' => hπη (mem_singleton.mp h').symm, ?_,
      FrozenOn.refl _ _, h.ωS, ?_⟩
    · intro i hi hi'
      rcases mem_union.mp hi with hH | hseg
      · exact hmap _ (h.col i hH hi')
      · rcases hsegcol i hseg with h' | h'
        · exact Or.inl (Or.inr ⟨p₁ 0, hr₀S, h' ▸ hr₀c⟩)
        · exact Or.inl (Or.inl h')
    · obtain ⟨a, ha, hua⟩ := h.uMiss
      exact ⟨a, hmap a ha, hua⟩
    · obtain ⟨b, hb, hvb⟩ := h.vMiss
      exact ⟨b, hmap b hb, hvb⟩
    · refine ⟨p₁, q₁, M₁, lb, hP₁c, hM₁, rfl, hend₁c, hafterS, ?_⟩
      · intro i hi hi' hci
        rcases mem_union.mp hi with hH | hseg
        · have hc₀ : c₀ i = η := (h.frozen i hi' (Or.inr (by rw [hci]; exact hηz))).trans hci
          obtain ⟨l, hl, hlM, hq⟩ := hηH i hH hi' hc₀
          exact ⟨l, by omega, hlM, hq⟩
        · obtain ⟨l, hl1, hl2, hq⟩ := mem_segE.mp hseg
          exact ⟨l, by omega, by omega, hq⟩
    · intro d hd
      rw [mem_singleton] at hd
      exact ⟨z, h.zS, hd ▸ h.zπ⟩
    · obtain ⟨d, hd, hωd, -, hne⟩ := h.ωMiss
      have hdη : d ≠ η := hne not_false
      have hdτ : d ≠ τ := by
        intro hdτ
        have hωτ : Misses ends s c (p₁ lw) τ := by rw [hω, ← hdτ]; exact hωd
        rcases Nat.lt_or_ge lw M₁ with hlt | hge
        · exact hP₁c.not_missAB hc (by omega : 1 ≤ lw) (by omega) (Or.inl hωτ)
        · have hωT : p₁ lw ∈ T₁ := by
            have : lw = ly := by omega
            rw [this]; exact hlyT
          exact hel₁ _ hωT (p₁ 0) (hST hr₀S) (fun h' => h.ωS (hω ▸ h' ▸ hr₀S)) τ hωτ hr₀c
      rcases hd with (hA | ⟨y, hy, hyd⟩) | hE
      · exact ⟨d, Or.inr hA, hωd, fun _ => ⟨hdη, hdτ⟩, fun h' => absurd trivial h'⟩
      · exact ⟨d, Or.inl (Or.inr ⟨y, hy, hyd⟩), hωd, fun _ => ⟨hdη, hdτ⟩,
          fun h' => absurd trivial h'⟩
      · exact absurd hE hdη
  -- running the second phase
  refine h₂.run2 hloop hdeg hno he hNB hEU hjn huv huω hvω hR₁ hR₂ hdisj
    (hFH.trans subset_union_left) hG₁ hG₂ hdisjG hGH hGε hαiτ.symm
    (fun h' => hπτ (mem_singleton.mp h').symm)
    (fun c' S' α' => S ⊆ S' ∧ (p₁ ly ∈ S' ∨ (c' = c ∧ α' = η))) ?_ ?_ ⟨Subset.rfl, Or.inr ⟨rfl, rfl⟩⟩
  · -- every state: the starts of `G₁`, `G₂` are in the rung, and every stop is contradictory
    rintro c' S' α' hst' ⟨hSS', hy⟩
    obtain ⟨r₂, hSeq₂⟩ := hst'.pre
    have hS'T' : S' ⊆ stage ends s c' e α₀ δ j := hSeq₂ ▸ layer_Wset_subset_stage j r₂
    have hlyT' : p₁ ly ∈ stage ends s c' e α₀ δ j := by
      rcases hy with hy | ⟨rfl, -⟩
      · exact hS'T' hy
      · exact hlyT
    refine ⟨⟨hS'T' (hSS' hlbS), hlyT'⟩, ?_⟩
    intro p q M lx Lx r' hP hp0 hlxL hLM havoid hFe hnoα hpLT hlast hE hr' hmin hεS'
    have hel' : Elementary ends s c' (stage ends s c' e α₀ δ j) :=
      elementary_stage hloop hdeg hno he hNB hst'.proper hst'.adm hjn
    have hcl' : Closed ends s c' (stage ends s c' e α₀ δ j) := stage_closed j
    -- the `α_i`-edges of the tracked set lie inside the rung
    have hεin : ∀ i ∈ H ∪ segE q₁ lb ly, i ∈ s → c' i = αi →
        (ends i).1 ∈ stage ends s c' e α₀ δ j ∧ (ends i).2 ∈ stage ends s c' e α₀ δ j := by
      intro i hiH hi hci
      have hcc : c i = αi :=
        (hst'.frozen i hi (Or.inr (by rw [hci]; exact mem_insert_self _ _))).trans hci
      have hiH₁ : i ∈ H := by
        rcases mem_union.mp hiH with h' | h'
        · exact h'
        · rcases hsegcol i h' with h'' | h''
          · exact absurd (hcc.symm.trans h'') hαiτ
          · exact absurd (hcc.symm.trans h'') hαiη
      obtain ⟨pC, qC, MC, lxC, hPC, hMC, hpC0, hpCM, -, hFeC⟩ := h.chainE
      obtain ⟨l, hl, hlM, rfl⟩ := hFeC i hiH₁ hi hcc
      have hFz : π ∈ insert αi ({π} : Finset (Fin k)) := mem_insert_of_mem (mem_singleton_self _)
      have hFz' : αi ∈ insert αi ({π} : Finset (Fin k)) := mem_insert_self _ _
      have hPC' := hPC.of_frozen hst'.frozen hFz hFz'
      obtain ⟨x₀, hx₀, hx₀ε⟩ := hεS'
      have hzπ' : Misses ends s c' z π := (hst'.frozen.misses_iff z hFz).mp h.zπ
      have hzT' : z ∈ stage ends s c' e α₀ δ j := hS'T' (hSS' h.zS)
      have hK : KempeClosed ends s c' π αi {y | y ∈ stage ends s c' e α₀ δ j} :=
        hcl'.kempeClosed hzT' (layer_Wset_subset_stage j r' hx₀) hzπ' hx₀ε
      have hall : ∀ l' ≤ MC, pC l' ∈ stage ends s c' e α₀ δ j := fun l' hl' =>
        (hPC'.mem_iff_of_closed hK l' hl').mpr (by rw [hpC0]; exact hzT')
      rcases hPC.joins l (by omega) hlM with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨by rw [e1]; exact hall l hlM, by rw [e2]; exact hall (l - 1) (by omega)⟩
      · exact ⟨by rw [e1]; exact hall (l - 1) (by omega), by rw [e2]; exact hall l hlM⟩
    -- a tracked vertex inside the rung misses `α_i`
    have hinε : ∀ y, y ∉ S' → (∃ d, (Allowed ends s c' S' α' d ∨ d = αi) ∧
        Misses ends s c' y d) → y ∈ stage ends s c' e α₀ δ j → Misses ends s c' y αi := by
      rintro y hyS ⟨d, hd, hyd⟩ hyT
      rcases hd with (rfl | ⟨y', hy', hy'd⟩) | rfl
      · exact absurd hyd (hnoα y hyT)
      · exact (hel' y hyT y' (hS'T' hy') (fun h' => hyS (h' ▸ hy')) d hyd hy'd).elim
      · exact hyd
    have huM := hst'.uMiss
    have hvM := hst'.vMiss
    obtain ⟨dω, hdω, hωd, -⟩ := hst'.ωMiss
    have hωM : ∃ d, (Allowed ends s c' S' α' d ∨ d = αi) ∧ Misses ends s c' ω d := ⟨dω, hdω, hωd⟩
    have hεu : u ∈ stage ends s c' e α₀ δ j → Misses ends s c' u αi := hinε u hst'.uS huM
    have hεv : v ∈ stage ends s c' e α₀ δ j → Misses ends s c' v αi := hinε v hst'.vS hvM
    have hεω : ω ∈ stage ends s c' e α₀ δ j → Misses ends s c' ω αi := hinε ω hst'.ωS hωM
    have hlbT' : p₁ lb ∈ stage ends s c' e α₀ δ j := hS'T' (hSS' hlbS)
    by_cases huT : u ∈ stage ends s c' e α₀ δ j
    · have hvT : v ∉ stage ends s c' e α₀ δ j := fun hv =>
        hel' u huT v hv huv αi (hεu huT) (hεv hv)
      have hωT : ω ∉ stage ends s c' e α₀ δ j := fun hw =>
        hel' u huT ω hw huω αi (hεu huT) (hεω hw)
      obtain ⟨Y₁, Y₂, f₁, f₂, n₁, n₂, hY₁, hY₂, hst0, hY₁e, hY₂e, hdis, hE₁, hE₂⟩ :=
        splice_first_meet hP₁c.isWalk hqinj hlblw.le hlwly hlyM hXpv (hXpvm.trans hω.symm)
      have h0₁ : Y₁ 0 ∈ stage ends s c' e α₀ δ j := by
        rcases hst0 with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] <;> assumption
      have h0₂ : Y₂ 0 ∈ stage ends s c' e α₀ δ j := by
        rcases hst0 with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rw [h'] <;> assumption
      have hEd : ∀ {f : ℕ → ι} {m : ℕ}, EdgesIn f m ({i | ∃ l, lb < l ∧ l ≤ ly ∧ q₁ l = i} ∪
          {i | ∃ l, 0 < l ∧ l ≤ mpv ∧ gpv l = i}) → ∀ l, 1 ≤ l → l ≤ m →
            f l ∈ H ∪ segE q₁ lb ly := by
        intro f m hf l h1 h2
        rcases hf l h1 h2 with ⟨l', hl1, hl2, hq⟩ | ⟨l', hl1, hl2, hq⟩
        · exact mem_union_right _ (mem_segE.mpr ⟨l', by omega, hl2, hq⟩)
        · exact mem_union_left _ (hq ▸ hXpvH l' hl1 hl2)
      exact hst'.final hloop hdeg hno he hNB hEU hjn hP hp0 hlxL hLM havoid hFe
        hnoα hpLT hlast hE hr' hmin hεS' hεin hY₁ hY₂ h0₁
        (by rw [hY₁e, hω]; exact hωT) h0₂ (by rw [hY₂e, hXpv0]; exact hvT) (hEd hE₁) (hEd hE₂) hdis
        (by rw [hY₁e, hY₂e, hω, hXpv0]; exact hvω.symm) (by rw [hY₁e, hω]; exact hωM)
        (by rw [hY₂e, hXpv0]; exact hvM)
    by_cases hvT : v ∈ stage ends s c' e α₀ δ j
    · have hωT : ω ∉ stage ends s c' e α₀ δ j := fun hw =>
        hel' v hvT ω hw hvω αi (hεv hvT) (hεω hw)
      obtain ⟨Y₁, Y₂, f₁, f₂, n₁, n₂, hY₁, hY₂, hst0, hY₁e, hY₂e, hdis, hE₁, hE₂⟩ :=
        splice_first_meet hP₁c.isWalk hqinj hlblw.le hlwly hlyM hXpu (hXpum.trans hω.symm)
      have h0₁ : Y₁ 0 ∈ stage ends s c' e α₀ δ j := by
        rcases hst0 with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] <;> assumption
      have h0₂ : Y₂ 0 ∈ stage ends s c' e α₀ δ j := by
        rcases hst0 with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rw [h'] <;> assumption
      have hEd : ∀ {f : ℕ → ι} {m : ℕ}, EdgesIn f m ({i | ∃ l, lb < l ∧ l ≤ ly ∧ q₁ l = i} ∪
          {i | ∃ l, 0 < l ∧ l ≤ mpu ∧ gpu l = i}) → ∀ l, 1 ≤ l → l ≤ m →
            f l ∈ H ∪ segE q₁ lb ly := by
        intro f m hf l h1 h2
        rcases hf l h1 h2 with ⟨l', hl1, hl2, hq⟩ | ⟨l', hl1, hl2, hq⟩
        · exact mem_union_right _ (mem_segE.mpr ⟨l', by omega, hl2, hq⟩)
        · exact mem_union_left _ (hq ▸ hXpuH l' hl1 hl2)
      exact hst'.final hloop hdeg hno he hNB hEU hjn hP hp0 hlxL hLM havoid hFe
        hnoα hpLT hlast hE hr' hmin hεS' hεin hY₁ hY₂ h0₁
        (by rw [hY₁e, hω]; exact hωT) h0₂ (by rw [hY₂e, hXpu0]; exact huT) (hEd hE₁) (hEd hE₂)
        hdis (by rw [hY₁e, hY₂e, hω, hXpu0]; exact huω.symm) (by rw [hY₁e, hω]; exact hωM)
        (by rw [hY₂e, hXpu0]; exact huM)
    · exact hst'.final hloop hdeg hno he hNB hEU hjn hP hp0 hlxL hLM havoid hFe
        hnoα hpLT hlast hE hr' hmin hεS' hεin hXu hXv
        (by rw [hXu0]; exact hS'T' (hSS' h.a₁S)) (by rw [hXum]; exact huT)
        (by rw [hXv0]; exact hS'T' (hSS' h.a₂S)) (by rw [hXvm]; exact hvT)
        (fun l h1 h2 => mem_union_left _ (hXuH l h1 h2))
        (fun l h1 h2 => mem_union_left _ (hXvH l h1 h2)) hXuv
        (by rw [hXum, hXvm]; exact huv) (by rw [hXum]; exact huM) (by rw [hXvm]; exact hvM)
  · rintro c' S' α' c'' S'' α'' hst' ⟨hSS', hy⟩ hlt hS''T hex
    refine ⟨hSS'.trans hlt.subset, ?_⟩
    rcases hy with hy | ⟨rfl, rfl⟩
    · exact Or.inl (hlt.subset hy)
    · exact Or.inl (hex p₁ q₁ M₁ ly hP₁c rfl hM₁ hend₁c hlyM hlyT hafterT)

end GoldbergSeymour

-- Source module GoldbergSeymour.LevelA46Geom
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The two paths of Jing's (3) in Lemma 4.6

The exit path `E` from `x` first meets the path `P` at `P m₁ = E l₁`, the ear `D` from `y` first
meets it at `P m₂ = D l₂`, with `m₁ < m₂`, and `E[0, l₁]`, `D[0, l₂]` are vertex-disjoint. Then
`P₂ = E[0, l₁] ++ P[m₁ → 0]` and `P₃ = D[0, l₂] ++ P[m₂ → MP]` are edge-disjoint walks from `x`, `y`
to the two ends of `P` (`jing_three`).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι}

omit [DecidableEq V] in
/-- A walk with injective vertices has injective edges. -/
theorem IsWalk.edge_inj {p : ℕ → V} {q : ℕ → ι} {M : ℕ} (hP : IsWalk ends s p q M)
    (hinj : ∀ a ≤ M, ∀ b ≤ M, p a = p b → a = b) {l n : ℕ} (hl1 : 1 ≤ l) (hlM : l ≤ M)
    (hn1 : 1 ≤ n) (hnM : n ≤ M) (h : q l = q n) : l = n := by
  have hJl := hP.joins l hl1 hlM
  have hJn := hP.joins n hn1 hnM
  rw [h] at hJl
  rcases hJl with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hJn with ⟨f1, f2⟩ | ⟨f1, f2⟩
  · exact hinj l hlM n hnM (e1.symm.trans f1)
  · have := hinj l hlM (n - 1) (by omega) (e1.symm.trans f1)
    have := hinj (l - 1) (by omega) n hnM (e2.symm.trans f2)
    omega
  · have := hinj (l - 1) (by omega) n hnM (e1.symm.trans f1)
    have := hinj l hlM (n - 1) (by omega) (e2.symm.trans f2)
    omega
  · exact hinj l hlM n hnM (e2.symm.trans f2)

/-- **Jing's (3)**: two edge-disjoint walks from `x`, `y` to the ends of `P`. -/
theorem jing_three {E D P : ℕ → V} {Eg Dg Pq : ℕ → ι} {ME MD MP : ℕ}
    (hEw : IsWalk ends s E Eg ME) (hDw : IsWalk ends s D Dg MD) (hPw : IsWalk ends s P Pq MP)
    (hPinj : ∀ a ≤ MP, ∀ b ≤ MP, P a = P b → a = b) {l₁ l₂ m₁ m₂ : ℕ} (hl₁ : l₁ ≤ ME)
    (hl₂ : l₂ ≤ MD) (hm12 : m₁ < m₂) (hm₂ : m₂ ≤ MP) (hEP : E l₁ = P m₁) (hDP : D l₂ = P m₂)
    (hEfirst : ∀ l < l₁, ∀ t ≤ MP, E l ≠ P t) (hDfirst : ∀ l < l₂, ∀ t ≤ MP, D l ≠ P t)
    (hDE : ∀ a ≤ l₁, ∀ b ≤ l₂, E a ≠ D b) :
    ∃ (xu xv : ℕ → V) (gu gv : ℕ → ι) (mu mv : ℕ), IsWalk ends s xu gu mu ∧
      IsWalk ends s xv gv mv ∧ xu 0 = E 0 ∧ xu mu = P 0 ∧ xv 0 = D 0 ∧ xv mv = P MP ∧
      EdgesIn gu mu ({i | ∃ l, 0 < l ∧ l ≤ l₁ ∧ Eg l = i} ∪ {i | ∃ t, 0 < t ∧ t ≤ m₁ ∧ Pq t = i}) ∧
      EdgesIn gv mv ({i | ∃ l, 0 < l ∧ l ≤ l₂ ∧ Dg l = i} ∪ {i | ∃ t, m₂ < t ∧ t ≤ MP ∧ Pq t = i}) ∧
      ∀ i ∈ ({i | ∃ l, 0 < l ∧ l ≤ l₁ ∧ Eg l = i} ∪ {i | ∃ t, 0 < t ∧ t ≤ m₁ ∧ Pq t = i} : Set ι),
        i ∉ ({i | ∃ l, 0 < l ∧ l ≤ l₂ ∧ Dg l = i} ∪
          {i | ∃ t, m₂ < t ∧ t ≤ MP ∧ Pq t = i} : Set ι) := by
  have hxy₁ : (fun l => E (0 + l)) (l₁ - 0) = (fun l => (fun l => P (0 + l)) (m₁ - 0 - l)) 0 := by
    simp only [Nat.zero_add, Nat.sub_zero]; exact hEP
  have hxy₂ : (fun l => D (0 + l)) (l₂ - 0) = (fun l => P (m₂ + l)) 0 := by
    simp only [Nat.zero_add, Nat.sub_zero, Nat.add_zero]; exact hDP
  have hW₁ := (hEw.seg (Nat.zero_le l₁) hl₁).append (hPw.seg (Nat.zero_le m₁) (by omega)).rev hxy₁
  have hW₂ := (hDw.seg (Nat.zero_le l₂) hl₂).append (hPw.seg hm₂ le_rfl) hxy₂
  have hE₁ := (EdgesIn.seg (g := Eg) (lo := 0) (hi := l₁)).append
    (EdgesIn.seg (g := Pq) (lo := 0) (hi := m₁)).rev
  have hE₂ := (EdgesIn.seg (g := Dg) (lo := 0) (hi := l₂)).append
    (EdgesIn.seg (g := Pq) (lo := m₂) (hi := MP))
  refine ⟨_, _, _, _, _, _, hW₁, hW₂, ?_, ?_, ?_, ?_, hE₁, hE₂, ?_⟩
  · simp
  · simp only [Nat.sub_zero, Nat.zero_add]
    split_ifs with hc
    · rw [show l₁ + m₁ = l₁ by omega, hEP, show m₁ = 0 by omega]
    · rw [show m₁ - (l₁ + m₁ - l₁) = 0 by omega]
  · simp
  · simp only [Nat.sub_zero, Nat.zero_add]
    split_ifs with hc
    · rw [show l₂ + (MP - m₂) = l₂ by omega, hDP]; congr 1; omega
    · congr 1; omega
  · rintro i (⟨l, hl0, hl1, rfl⟩ | ⟨t, ht0, ht1, rfl⟩) (⟨l', hl0', hl1', h'⟩ | ⟨t', ht0', ht1', h'⟩)
    · have hend := hEw.end_right (l := l) (by omega) (by omega)
      rw [← h'] at hend
      rcases hDw.end_cases (l := l') (by omega) (by omega) hend with h'' | h''
      · exact hDE l hl1 (l' - 1) (by omega) h''
      · exact hDE l hl1 l' hl1' h''
    · have hend := hEw.end_left (l := l) (by omega) (by omega)
      rw [← h'] at hend
      rcases hPw.end_cases (l := t') (by omega) ht1' hend with h'' | h''
      · exact hEfirst (l - 1) (by omega) (t' - 1) (by omega) h''
      · exact hEfirst (l - 1) (by omega) t' ht1' h''
    · have hend := hDw.end_left (l := l') (by omega) (by omega)
      rw [h'] at hend
      rcases hPw.end_cases (l := t) (by omega) (by omega) hend with h'' | h''
      · exact hDfirst (l' - 1) (by omega) (t - 1) (by omega) h''
      · exact hDfirst (l' - 1) (by omega) t (by omega) h''
    · have := hPw.edge_inj hPinj (by omega : 1 ≤ t) (by omega) (by omega : 1 ≤ t') ht1' h'.symm
      omega

end GoldbergSeymour

-- Source module GoldbergSeymour.StageFrzInit
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The first state of the frozen recursion on a stage (Lemma 4.6, `φ₁`, stage version)

`FrzStateS.init`: as `A3State.init`, with frozen colours `insert ε Fm`, tracked edges `H`
allowed or coloured `ε`, and tracked vertices `u`, `v` (missing an allowed colour or `ε`) and
`ω` (missing an allowed colour).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}

variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ} {z : V} {π : Fin k} {H : Finset ι}
  {a₁ a₂ u v ω : V} {ε : Fin k} {Fm : Finset (Fin k)}

set_option maxHeartbeats 1000000 in
/-- **The first frozen state on a stage** (Jing, `φ₁` in Lemma 4.6). -/
theorem FrzStateS.init [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n N : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjN : j ≤ N)
    (hNn : N ≤ n) {c : ι → Fin k} (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ N) {α' β : Fin k} {E : ℕ → V} {Eg : ℕ → ι}
    {ME : ℕ} (hE : IsExit ends s c α' β (stage ends s c e α₀ δ N) E Eg ME)
    (hα' : Misses ends s c (E 0) α')
    (hnoβ : ∀ w ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c w β)
    (hxj1 : 1 ≤ j → E 0 ∉ stage ends s c e α₀ δ (j - 1)) {r : ℕ}
    (hxr : E 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hxmin : ∀ m < r, E 0 ∉ layer ends s c (Wset ends s c e α₀ δ j) m)
    (hzS : z ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hzπ : Misses ends s c z π)
    (hπα' : π ≠ α')
    (ha₁ : a₁ ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (ha₂ : a₂ ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (huT : u ∉ stage ends s c e α₀ δ N) (hvT : v ∉ stage ends s c e α₀ δ N)
    (hcolF : ∀ i ∈ H, i ∈ s →
      Allowed ends s c (layer ends s c (Wset ends s c e α₀ δ j) r) β (c i) ∨ c i = ε)
    (hinF : ∀ i ∈ H, i ∈ s → (ends i).1 ∈ stage ends s c e α₀ δ N →
      (ends i).2 ∈ stage ends s c e α₀ δ N → c i ≠ α')
    (houtF : ∀ i ∈ H, i ∈ s →
      ¬ ((ends i).1 ∈ stage ends s c e α₀ δ N ∧ (ends i).2 ∈ stage ends s c e α₀ δ N) →
      c i ≠ π)
    (huMiss : ∃ a, (Allowed ends s c (layer ends s c (Wset ends s c e α₀ δ j) r) β a ∨ a = ε) ∧
      Misses ends s c u a)
    (hvMiss : ∃ b, (Allowed ends s c (layer ends s c (Wset ends s c e α₀ δ j) r) β b ∨ b = ε) ∧
      Misses ends s c v b)
    (hωS : ω ∉ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hεS : ∀ x ∈ layer ends s c (Wset ends s c e α₀ δ j) r, ¬ Misses ends s c x ε)
    (hωMiss : ∃ d, Allowed ends s c (layer ends s c (Wset ends s c e α₀ δ j) r) β d ∧
      Misses ends s c ω d)
    (hπε : π ≠ ε) (hπFm : π ∉ Fm) (hα'ε : α' ≠ ε) (hα'Fm : α' ∉ Fm) (hβε : β ≠ ε)
    (hβFm : β ∉ Fm)
    (hFmS : ∀ d ∈ Fm, ∃ r' ∈ layer ends s c (Wset ends s c e α₀ δ j) r, Misses ends s c r' d) :
    ∃ (c' : ι → Fin k) (S : Finset V) (α : Fin k),
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm False c c' S α ∧
        S = layer ends s c (Wset ends s c e α₀ δ j) r := by
  set W := Wset ends s c e α₀ δ j with hWdef
  set T := stage ends s c e α₀ δ N with hTdef
  set S₀ := layer ends s c W r with hS₀def
  have hS₀j : S₀ ⊆ stage ends s c e α₀ δ j := layer_Wset_subset_stage j r
  have hS₀T : S₀ ⊆ T := hS₀j.trans (stage_mono hjN)
  have hcl : Closed ends s c T := stage_closed N
  have hel : Elementary ends s c T :=
    elementary_stage hloop hdeg hno he hNB hc hadm hNn
  have hxT : E 0 ∈ T := hE.start
  have hzT : z ∈ T := hS₀T hzS
  have hα'β : α' ≠ β := fun h' => hnoβ _ hxT (h' ▸ hα')
  have hπβ : π ≠ β := fun h' => hnoβ _ hzT (h' ▸ hzπ)
  -- `c⁰`: swap `α'`/`π` outside `T`, so that `E` becomes a `π`/`β` exit
  have hK₀ : KempeClosed ends s c α' π {w | w ∉ T} := hcl.kempeClosed_compl hxT hzT hα' hzπ
  set c₀ := kempeSwap ends c α' π {w | w ∉ T} with hc₀def
  have hc₀ : ProperOn ends s c₀ := hc.kempeSwap hK₀
  have hA₀ : AgreeAt ends s c c₀ T := agreeAt_kempeSwap_of_disjoint hK₀ (fun v hv h => h hv)
  have hE₀ : IsExit ends s c₀ π β T E Eg ME := hE.swap_out hcl hxT hα' hzT hzπ hα'β hπβ
  have hcl₀ : Closed ends s c₀ T := hA₀.closed_iff.mp hcl
  have hel₀ : Elementary ends s c₀ T := hA₀.elementary_iff.mp hel
  have hzπ₀ : Misses ends s c₀ z π := (hA₀.misses_iff hzT π).mp hzπ
  have hnoβ₀ : ∀ w ∈ T, ¬ Misses ends s c₀ w β :=
    fun w hw h' => hnoβ w hw ((hA₀.misses_iff hw β).mpr h')
  have hα'₀ : Misses ends s c₀ (E 0) α' := (hA₀.misses_iff hxT α').mp hα'
  -- the swap on the exit path
  obtain ⟨c₂, hc₂p, hAt₂, hIn₂, hxβ₂, hnoα'₂, huniq₂, -, hJ1, hE1T, hcol₂, hπout₂, hmiss₂,
    hxsame₂, hchg₂⟩ := exit_swap_two hc₀ hloop hcl₀ hel₀ hzT hzπ₀ hπβ hα'β hπα'.symm hnoβ₀ hE₀ hα'₀
  -- missing colours in `T` other than `α'`, `β` are unchanged by `c ↦ c₂`
  have hsame₂ : ∀ w ∈ T, ∀ d, d ≠ α' → d ≠ β →
      (Misses ends s c₂ w d ↔ Misses ends s c w d) := by
    intro w hw d h1 h2
    rw [hA₀.misses_iff hw d]
    by_cases hwx : w = E 0
    · subst hwx; exact hxsame₂ d h1 h2
    · exact (hAt₂.misses_iff (mem_erase.mpr ⟨hwx, hw⟩) d).symm
  have hzπ₂ : Misses ends s c₂ z π := (hsame₂ z hzT π hπα' hπβ).mpr hzπ
  have hπuniq₂ : ∀ w ∈ T, Misses ends s c₂ w π → w = z := by
    intro w hw hwπ
    by_contra hwz
    exact hel w hw z hzT hwz π ((hsame₂ w hw π hπα' hπβ).mp hwπ) hzπ
  -- the new chain from `z` and the third swap
  obtain ⟨c₃, p₂, q₂, M₂, L₂, hc₃p, hA₃, hP₂, hM₂, hp₂0, hend₂, hL₂1, hL₂M, -, -, haft₂,
    hcol₃, hmiss₃, he₃, hchg₃⟩ :=
    new_chain_swap hc₂p hloop hπα' hzT hzπ₂ hπuniq₂ hnoα'₂ huniq₂ hJ1 hxT hE1T
  have notFz : ∀ x : Fin k, (x = π ∨ x = α' ∨ x = β) → x ∉ insert ε Fm := by
    rintro x (rfl | rfl | rfl) hx <;> rcases mem_insert.mp hx with h' | h'
    · exact hπε h'
    · exact hπFm h'
    · exact hα'ε h'
    · exact hα'Fm h'
    · exact hβε h'
    · exact hβFm h'
  have hfr₀ : FrozenOn ends s c c₀ (insert ε Fm) := by
    intro i hi hcolI
    by_contra hne
    obtain ⟨hc1, hc2, -⟩ := kempeSwap_ne_cases (Ne.symm hne)
    rcases hcolI with h' | h'
    · exact notFz _ (hc1.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inl h)) h'
    · exact notFz _ (hc2.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inl h)) h'
  have hfr₂ : FrozenOn ends s c₀ c₂ (insert ε Fm) := by
    intro i hi hcolI
    by_contra hne
    obtain ⟨hc1, hc2, -⟩ := hchg₂ i hi (Ne.symm hne)
    rcases hcolI with h' | h'
    · exact notFz _ hc1 h'
    · exact notFz _ hc2 h'
  have hfr₃ : FrozenOn ends s c₂ c₃ (insert ε Fm) := by
    intro i hi hcolI
    by_contra hne
    obtain ⟨hc1, hc2⟩ := hchg₃ i hi (Ne.symm hne)
    rcases hcolI with h' | h'
    · exact notFz _ (hc1.imp_right Or.inl) h'
    · exact notFz _ (hc2.imp_right Or.inl) h'
  have hfr : FrozenOn ends s c c₃ (insert ε Fm) := (hfr₀.trans hfr₂).trans hfr₃
  have hsame : ∀ w ∈ T, ∀ d, d ≠ α' → d ≠ β →
      (Misses ends s c₃ w d ↔ Misses ends s c w d) := fun w hw d h1 h2 =>
    (hA₃.misses_iff hw d).symm.trans (hsame₂ w hw d h1 h2)
  have hAt : AgreeAt ends s c c₃ (T.erase (E 0)) :=
    (hA₀.trans hAt₂ _ (erase_subset _ _) Subset.rfl).trans hA₃ _ Subset.rfl (erase_subset _ _)
  have hIn : AgreeIn ends s c c₃ T := (hA₀.agreeIn.trans hIn₂).trans hA₃.agreeIn
  have hxβ₃ : Misses ends s c₃ (E 0) β := (hA₃.misses_iff hxT β).mp hxβ₂
  -- the prefix is unchanged
  have hxj : E 0 ∈ stage ends s c e α₀ δ j := hS₀j hxr
  have hYsub : 1 ≤ j → stage ends s c e α₀ δ (j - 1) ⊆ T.erase (E 0) := fun hj1 w hw =>
    mem_erase.mpr ⟨fun h' => hxj1 hj1 (h' ▸ hw),
      stage_mono ((Nat.sub_le j 1).trans hjN) hw⟩
  have hInj : AgreeIn ends s c c₃ (stage ends s c e α₀ δ j) := fun i hi h1 h2 =>
    hIn i hi (stage_mono hjN h1) (stage_mono hjN h2)
  have hS : layer ends s c₃ (Wset ends s c₃ e α₀ δ j) r = S₀ := by
    have hr : 1 ≤ r → AgreeAt ends s c c₃ (layer ends s c W (r - 1)) := fun hr0 =>
      hAt.mono fun w hw => mem_erase.mpr ⟨fun h' => hxmin (r - 1) (by omega) (h' ▸ hw),
        hS₀T (layer_mono W (Nat.sub_le r 1) hw)⟩
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      rcases Nat.eq_zero_or_pos r with hr0 | hr0
      · subst hr0; rfl
      · exact layer_congr (hr hr0) r (by omega)
    · obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
      rcases Nat.eq_zero_or_pos r with hr0 | hr0
      · subst hr0
        exact wset_eq_of_agree hc hloop hc₃p hαE h7 hEU (hYsub hj1) hAt hInj
      · exact layer_wset_eq_of_agree hc hloop hc₃p hαE h7 hEU (hYsub hj1) hAt hInj (hr hr0) r
          (by omega)
  -- allowed colours
  have hallowed : ∀ d, (Allowed ends s c S₀ β d ∨ d = π ∨ d = α' ∨ d = β) →
      Allowed ends s c₃ S₀ α' d := by
    rintro d (hA | rfl | rfl | rfl)
    · rcases hA with rfl | ⟨w, hw, hwd⟩
      · exact Or.inr ⟨E 0, hxr, hxβ₃⟩
      · by_cases hd : d = α'
        · exact Or.inl hd
        · have hdβ : d ≠ β := fun h' => hnoβ w (hS₀T hw) (h' ▸ hwd)
          exact Or.inr ⟨w, hw, (hsame w (hS₀T hw) d hd hdβ).mpr hwd⟩
    · exact Or.inr ⟨z, hzS, (hsame z hzT _ hπα' hπβ).mpr hzπ⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨E 0, hxr, hxβ₃⟩
  have hmissT₀ : ∀ x d, Misses ends s c x d → Allowed ends s c S₀ β d →
      ∃ d', Allowed ends s c₃ S₀ α' d' ∧ Misses ends s c₃ x d' := by
    intro x d hxd hd
    obtain ⟨d₀, hd₀, hx₀⟩ := Misses.kempeSwap_exists hK₀ hxd
    obtain ⟨d₁, hd₁, hx₁⟩ := hmiss₂ x d₀ hx₀
    obtain ⟨d₂, hd₂, hx₂⟩ := hmiss₃ x d₁ hx₁
    refine ⟨d₂, hallowed d₂ ?_, hx₂⟩
    rcases hd₂ with h2 | h2 | h2
    · rcases hd₁ with h1 | h1 | h1 | h1
      · rcases hd₀ with h0 | h0 | h0
        · exact Or.inl (by rw [h2, h1, h0]; exact hd)
        · exact Or.inr (Or.inr (Or.inl (h2.trans (h1.trans h0))))
        · exact Or.inr (Or.inl (h2.trans (h1.trans h0)))
      · exact Or.inr (Or.inl (h2.trans h1))
      · exact Or.inr (Or.inr (Or.inl (h2.trans h1)))
      · exact Or.inr (Or.inr (Or.inr (h2.trans h1)))
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h2))
  have hmissT : ∀ x d, Misses ends s c x d → (Allowed ends s c S₀ β d ∨ d = ε) →
      ∃ d', (Allowed ends s c₃ S₀ α' d' ∨ d' = ε) ∧ Misses ends s c₃ x d' := by
    rintro x d hxd (hd | rfl)
    · obtain ⟨d', hd', h'⟩ := hmissT₀ x d hxd hd
      exact ⟨d', Or.inl hd', h'⟩
    · exact ⟨d, Or.inr rfl, (hfr.misses_iff x (mem_insert_self _ _)).mp hxd⟩
  -- base and `α₀`
  have hadm₃ : Adm ends s e c₃ α₀ j := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · exact Or.inl hj0
    obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
    have hends : endsSet ends e ⊆ T.erase (E 0) :=
      (endsSet_subset_stage (j - 1)).trans (hYsub hj1)
    have hαE₃ : MissEnd ends s c₃ e α₀ := by
      rcases hαE with h' | h'
      · exact Or.inl ((hAt.misses_iff (hends (by simp [endsSet])) α₀).mp h')
      · exact Or.inr ((hAt.misses_iff (hends (by simp [endsSet])) α₀).mp h')
    have hbase : clo ends s c₃ (endsSet ends e) = clo ends s c (endsSet ends e) :=
      clo_congr (stage_closed 0) (endsSet_subset_stage 0)
        (hAt.mono ((stage_mono (Nat.zero_le _)).trans (hYsub hj1)))
    exact Or.inr ⟨hαE₃, hbase ▸ h7⟩
  refine ⟨c₃, layer ends s c₃ (Wset ends s c₃ e α₀ δ j) r, α', ⟨hc₃p, hadm₃,
    ⟨r, rfl⟩, hS ▸ hzS, (hsame z hzT _ hπα' hπβ).mpr hzπ, hπα', hS ▸ ha₁, hS ▸ ha₂,
    hS ▸ fun h' => huT (hS₀T h'), hS ▸ fun h' => hvT (hS₀T h'), ?_, ?_, ?_, ?_, hα'ε, hα'Fm,
    ?_, hfr, hS ▸ hωS, ?_⟩, hS⟩
  · rw [hS]
    intro i hiF hi
    rcases hcol₃ i with h3 | h3 | h3
    · rcases hcol₂ i with h2 | h2 | h2 | h2
      · rcases kempeSwap_col_cases (ends := ends) (c := c) (a := α') (b := π)
          (C := {w | w ∉ T}) i with h0 | h0 | h0
        · have h0' : c₀ i = c i := h0
          rcases hcolF i hiF hi with hA | hE'
          · exact Or.inl (hallowed _ (Or.inl (by rw [h3, h2, h0']; exact hA)))
          · exact Or.inr (by rw [h3, h2, h0']; exact hE')
        · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inl (h3.trans (h2.trans h0))))))
        · exact Or.inl (hallowed _ (Or.inr (Or.inl (h3.trans (h2.trans h0)))))
      · exact Or.inl (hallowed _ (Or.inr (Or.inl (h3.trans h2))))
      · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inl (h3.trans h2)))))
      · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inr (h3.trans h2)))))
    · exact Or.inl (hallowed _ (Or.inr (Or.inl h3)))
    · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inl h3))))
  · rw [hS]
    obtain ⟨a, ha, hua⟩ := huMiss
    exact hmissT u a hua ha
  · rw [hS]
    obtain ⟨b, hb, hvb⟩ := hvMiss
    exact hmissT v b hvb hb
  · refine ⟨p₂, q₂, M₂, L₂ - 1, hP₂, hM₂, hp₂0, hend₂, fun l hl hlM h' =>
      haft₂ l (by omega) hlM (hS₀T (hS ▸ h')), ?_⟩
    intro i hiF hi hci
    have hπT : c₂ i = π → (ends i).1 ∈ T := by
      intro hπ
      by_contra h1
      have h0 : c₀ i = α' := hπout₂ i hi hπ h1
      have hcπ : c i = π := kempeSwap_eq_left_of_mem (show (ends i).1 ∈ {w | w ∉ T} from h1) h0
      exact houtF i hiF hi (fun h12 => h1 h12.1) hcπ
    have hnin : ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) := by
      rintro ⟨h1, h2⟩
      exact hinF i hiF hi h1 h2 ((hIn i hi h1 h2).trans hci)
    obtain ⟨l, hl, hlM, hql⟩ := he₃ i hi hci hπT hnin
    exact ⟨l, by omega, hlM, hql⟩

  · intro d hd
    obtain ⟨r', hr', hr'd⟩ := hFmS d hd
    exact ⟨r', hS ▸ hr', (hfr.misses_iff r' (mem_insert_of_mem hd)).mp hr'd⟩
  · rw [hS]
    obtain ⟨d, hd, hωd⟩ := hωMiss
    obtain ⟨d', hd', h'⟩ := hmissT₀ ω d hωd hd
    refine ⟨d', Or.inl hd', h', False.elim, fun _ hd'ε => ?_⟩
    rcases hd' with h1 | ⟨y, hy, hyd⟩
    · exact hα'ε (h1.symm.trans hd'ε)
    · exact hεS y hy ((hfr.misses_iff y (mem_insert_self _ _)).mpr (hd'ε ▸ hyd))

end GoldbergSeymour

-- Source module GoldbergSeymour.StageA46
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's Lemma 4.6 on a stage

`T = stage N` (closed, elementary by `NoBad`), `x = E 0` the start of an `α`/`β` exit path of
`T` in stage `j ≤ N` (`x ∉ stage (j - 1)`, `x` in layer `r` of `Wset j`), `D` an `α`/`β` chain
from `y` in the same layer leaving `T`, `P`, `P₁` as in `lemma46` (`lemma46S`).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ}

set_option maxHeartbeats 4000000 in
/-- **Jing's Lemma 4.6 on a stage** (the meeting point of `E` on `P` before that of `D`). -/
theorem lemma46S_core [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n N : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjN : j ≤ N)
    (hNn : N ≤ n) {c : ι → Fin k} (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ N)
    {α β : Fin k} {E : ℕ → V} {Eg : ℕ → ι} {ME : ℕ} (hE : IsExit ends s c α β (stage ends s c e α₀ δ N) E Eg ME)
    (hα : Misses ends s c (E 0) α) (hnoβ : ∀ x ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c x β)
    (hxj1 : 1 ≤ j → E 0 ∉ stage ends s c e α₀ δ (j - 1)) {r : ℕ} (hxr : E 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hxmin : ∀ m < r, E 0 ∉ layer ends s c (Wset ends s c e α₀ δ j) m)
    {π τ η : Fin k} {z : V} (hzS : z ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hzπ : Misses ends s c z π)
    (hπα : π ≠ α) (hπβ : π ≠ β) (hπτ : π ≠ τ) (hπη : π ≠ η) (hατ : α ≠ τ) (hαη : α ≠ η)
    (hβτ : β ≠ τ) (hβη : β ≠ η) (hτη : τ ≠ η)
    (hηS : ∀ x ∈ layer ends s c (Wset ends s c e α₀ δ j) r, ¬ Misses ends s c x η)
    {D : ℕ → V} {Dg : ℕ → ι} {MD l₂ : ℕ} (hD : IsChainPath ends s c α β D Dg MD)
    (hD0 : D 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hDx : D 0 ≠ E 0) (hl₂ : l₂ ≤ MD)
    (hDout : ∀ l, 1 ≤ l → l ≤ l₂ → D l ∉ stage ends s c e α₀ δ N)
    {P : ℕ → V} {Pq : ℕ → ι} {MP mω : ℕ} (hPw : IsWalk ends s P Pq MP)
    (hPinj : ∀ a ≤ MP, ∀ b ≤ MP, P a = P b → a = b) (hPout : ∀ t ≤ MP, P t ∉ stage ends s c e α₀ δ N)
    (hPcol : ∀ t, 1 ≤ t → t ≤ MP → c (Pq t) = τ ∨ c (Pq t) = η ∨ c (Pq t) = β)
    (h0ω : 0 < mω) (hωM : mω < MP) (hωβ : Misses ends s c (P mω) β)
    (hu : Misses ends s c (P 0) η ∨ Misses ends s c (P 0) τ ∨ Misses ends s c (P 0) β)
    (hv : Misses ends s c (P MP) η ∨ Misses ends s c (P MP) τ ∨ Misses ends s c (P MP) β)
    {l₁ m₁ m₂ : ℕ} (hl₁ : l₁ ≤ ME) (hm12 : m₁ < m₂) (hm₂ : m₂ ≤ MP) (hEP : E l₁ = P m₁)
    (hDP : D l₂ = P m₂) (hEfirst : ∀ l < l₁, ∀ t ≤ MP, E l ≠ P t)
    (hDfirst : ∀ l < l₂, ∀ t ≤ MP, D l ≠ P t)
    {p₁ : ℕ → V} {q₁ : ℕ → ι} {M₁ lw : ℕ} (hP₁ : IsChainPath ends s c τ η p₁ q₁ M₁)
    (hM₁ : 1 ≤ M₁) (hend₁ : MissAB ends s c τ η (p₁ M₁))
    (hr₀ : p₁ 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hr₀τ : Misses ends s c (p₁ 0) τ)
    (hlw : lw ≤ M₁) (hω : p₁ lw = P mω) (hP₁out : ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ stage ends s c e α₀ δ N)
    (hηP : ∀ t, 1 ≤ t → t ≤ MP → c (Pq t) = η → ∃ l, lw < l ∧ l ≤ M₁ ∧ q₁ l = Pq t) :
    False := by
  set T := stage ends s c e α₀ δ N with hTdef
  set W := Wset ends s c e α₀ δ j with hWdef
  set S₀ := layer ends s c W r with hS₀def
  have hS₀T : S₀ ⊆ T := (layer_Wset_subset_stage j r).trans (stage_mono hjN)
  have hxT : E 0 ∈ T := hE.start
  -- `D` avoids the exit path
  have hKE : KempeClosed ends s c α β (pathSet E ME) :=
    hE.path.kempeClosed hc hE.one_le (Or.inl hα) hE.last
  have hDE : ∀ a ≤ l₁, ∀ b ≤ l₂, E a ≠ D b := by
    intro a ha b hb h
    have h0 := hD.mem_start_of_kempeClosed hKE b (hb.trans hl₂) ⟨a, by omega, h⟩
    obtain ⟨l', hl', hl'y⟩ := mem_pathSet.mp h0
    rcases Nat.eq_zero_or_pos l' with rfl | hpos
    · exact hDx hl'y.symm
    · exact hE.out l' hpos hl' (hl'y ▸ hS₀T hD0)
  -- Jing's (3)
  obtain ⟨xu, xv, gu, gv, mu, mv, hXu, hXv, hXu0, hXum, hXv0, hXvm, hXuE, hXvE, hXdis⟩ :=
    jing_three hE.path.isWalk hD.isWalk hPw hPinj hl₁ hl₂ hm12 hm₂ hEP hDP hEfirst hDfirst hDE
  set H := segE Pq 0 MP ∪ segE Eg 0 l₁ ∪ segE Dg 0 l₂ with hHdef
  set F₁ := segE Eg 0 l₁ ∪ segE Pq 0 m₁ with hF₁def
  set F₂ := segE Dg 0 l₂ ∪ segE Pq m₂ MP with hF₂def
  have hA₁ : ∀ i ∈ F₁, i ∈ ({i | ∃ l, 0 < l ∧ l ≤ l₁ ∧ Eg l = i} ∪
      {i | ∃ t, 0 < t ∧ t ≤ m₁ ∧ Pq t = i} : Set ι) := by
    intro i hi
    rcases mem_union.mp hi with h' | h' <;> obtain ⟨l, hl1, hl2, rfl⟩ := mem_segE.mp h'
    · exact Or.inl ⟨l, by omega, hl2, rfl⟩
    · exact Or.inr ⟨l, by omega, hl2, rfl⟩
  have hA₂ : ∀ i ∈ F₂, i ∈ ({i | ∃ l, 0 < l ∧ l ≤ l₂ ∧ Dg l = i} ∪
      {i | ∃ t, m₂ < t ∧ t ≤ MP ∧ Pq t = i} : Set ι) := by
    intro i hi
    rcases mem_union.mp hi with h' | h' <;> obtain ⟨l, hl1, hl2, rfl⟩ := mem_segE.mp h'
    · exact Or.inl ⟨l, by omega, hl2, rfl⟩
    · exact Or.inr ⟨l, by omega, hl2, rfl⟩
  have hdisj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact hXdis i (hA₁ i h1) (hA₂ i h2)
  have hR₁ : Reaches ends s F₁ (E 0) (P 0) := by
    have h1 := hE.path.isWalk.reaches_seg (Nat.zero_le l₁) hl₁
    have h2 := (hPw.reaches_seg (Nat.zero_le m₁) (by omega)).symm
    rw [← hEP] at h2
    exact h1.trans h2
  have hR₂ : Reaches ends s F₂ (D 0) (P MP) := by
    have h1 := hD.isWalk.reaches_seg (Nat.zero_le l₂) hl₂
    have h2 := hPw.reaches_seg hm₂ le_rfl
    rw [← hDP] at h2
    exact h1.trans h2
  have hFH : F₁ ∪ F₂ ⊆ H := by
    intro i hi
    simp only [hHdef, hF₁def, hF₂def, mem_union, mem_segE] at hi ⊢
    rcases hi with (⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩) | (⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩)
    · exact Or.inl (Or.inr ⟨l, hl1, hl2, rfl⟩)
    · exact Or.inl (Or.inl ⟨l, hl1, by omega, rfl⟩)
    · exact Or.inr ⟨l, hl1, hl2, rfl⟩
    · exact Or.inl (Or.inl ⟨l, by omega, hl2, rfl⟩)
  have hPH : ∀ t, 1 ≤ t → t ≤ MP → Pq t ∈ H := fun t h1 h2 =>
    mem_union_left _ (mem_union_left _ (mem_segE.mpr ⟨t, by omega, h2, rfl⟩))
  have hEH : ∀ l, 1 ≤ l → l ≤ l₁ → Eg l ∈ H := fun l h1 h2 =>
    mem_union_left _ (mem_union_right _ (mem_segE.mpr ⟨l, by omega, h2, rfl⟩))
  have hDH : ∀ l, 1 ≤ l → l ≤ l₂ → Dg l ∈ H := fun l h1 h2 =>
    mem_union_right _ (mem_segE.mpr ⟨l, by omega, h2, rfl⟩)
  -- colours and positions of the tracked edges
  have hHcol : ∀ i ∈ H, i ∈ s → (c i = τ ∨ c i = η ∨ c i = β ∨ c i = α) ∧
      ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) := by
    intro i hi hi'
    simp only [hHdef, mem_union, mem_segE] at hi
    rcases hi with (⟨t, ht1, ht2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩) | ⟨l, hl1, hl2, rfl⟩
    · refine ⟨?_, fun hin => ?_⟩
      · rcases hPcol t (by omega) ht2 with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
      · rcases hPw.end_right (l := t) (by omega) ht2 with h' | h'
        · exact hPout t ht2 (by rw [← h']; exact hin.1)
        · exact hPout t ht2 (by rw [← h']; exact hin.2)
    · refine ⟨?_, fun hin => ?_⟩
      · rcases hE.path.col l (by omega) (by omega) with h' | h'
        · exact Or.inr (Or.inr (Or.inr h'))
        · exact Or.inr (Or.inr (Or.inl h'))
      · rcases hE.path.isWalk.end_right (l := l) (by omega) (by omega) with h' | h'
        · exact hE.out l (by omega) (by omega) (by rw [← h']; exact hin.1)
        · exact hE.out l (by omega) (by omega) (by rw [← h']; exact hin.2)
    · refine ⟨?_, fun hin => ?_⟩
      · rcases hD.col l (by omega) (by omega) with h' | h'
        · exact Or.inr (Or.inr (Or.inr h'))
        · exact Or.inr (Or.inr (Or.inl h'))
      · rcases hD.isWalk.end_right (l := l) (by omega) (by omega) with h' | h'
        · exact hDout l (by omega) hl2 (by rw [← h']; exact hin.1)
        · exact hDout l (by omega) hl2 (by rw [← h']; exact hin.2)
  have hallow : ∀ d, (d = τ ∨ d = η ∨ d = β ∨ d = α) →
      Allowed ends s c S₀ β d ∨ d = η := by
    rintro d (rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inr ⟨p₁ 0, hr₀, hr₀τ⟩)
    · exact Or.inr rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨E 0, hxr, hα⟩)
  have hendM : ∀ y, (Misses ends s c y η ∨ Misses ends s c y τ ∨ Misses ends s c y β) →
      ∃ a, (Allowed ends s c S₀ β a ∨ a = η) ∧ Misses ends s c y a := by
    rintro y (h' | h' | h')
    · exact ⟨η, Or.inr rfl, h'⟩
    · exact ⟨τ, Or.inl (Or.inr ⟨p₁ 0, hr₀, hr₀τ⟩), h'⟩
    · exact ⟨β, Or.inl (Or.inl rfl), h'⟩
  set Fm : Finset (Fin k) := {τ} with hFmdef
  have hτFm : τ ∈ Fm := mem_singleton_self _
  have hnotFm : ∀ d, d ≠ τ → d ∉ Fm := fun d h1 hd => h1 (mem_singleton.mp hd)
  -- the first frozen state
  obtain ⟨c₁, S₁, α₁, h₁, hS₁⟩ := FrzStateS.init (H := H) (u := P 0) (v := P MP) (ω := P mω)
    (a₁ := E 0) (a₂ := D 0) (ε := η) (Fm := Fm) (z := z) (π := π) hloop hdeg hno he hNB hEU hjN
    hNn hc hadm hE hα hnoβ hxj1 hxr hxmin hzS hzπ hπα hxr hD0
    (hPout 0 (Nat.zero_le _)) (hPout MP le_rfl)
    (fun i hi hi' => hallow _ (hHcol i hi hi').1)
    (fun i hi hi' h1 h2 => absurd ⟨h1, h2⟩ (hHcol i hi hi').2)
    (fun i hi hi' _ hcπ => by
      rcases (hHcol i hi hi').1 with h' | h' | h' | h' <;> rw [hcπ] at h'
      · exact hπτ h'
      · exact hπη h'
      · exact hπβ h'
      · exact hπα h')
    (hendM _ hu) (hendM _ hv) (fun h' => hPout mω hωM.le (hS₀T h')) hηS
    ⟨β, Or.inl rfl, hωβ⟩ hπη (hnotFm π hπτ) hαη (hnotFm α hατ) hβη (hnotFm β hβτ)
    (by
      intro d hd
      rw [mem_singleton.mp hd]; exact ⟨p₁ 0, hr₀, hr₀τ⟩)
  -- the first phase
  have hηH : ∀ i ∈ H, i ∈ s → c i = η → ∃ l, lw < l ∧ l ≤ M₁ ∧ q₁ l = i := by
    intro i hi hi' hci
    simp only [hHdef, mem_union, mem_segE] at hi
    rcases hi with (⟨t, ht1, ht2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩) | ⟨l, hl1, hl2, rfl⟩
    · exact hηP t (by omega) ht2 hci
    · rcases hE.path.col l (by omega) (by omega) with h' | h'
      · exact absurd (h'.symm.trans hci) hαη
      · exact absurd (h'.symm.trans hci) hβη
    · rcases hD.col l (by omega) (by omega) with h' | h'
      · exact absurd (h'.symm.trans hci) hαη
      · exact absurd (h'.symm.trans hci) hβη
  have huv : P 0 ≠ P MP := fun h' => by
    have := hPinj 0 (Nat.zero_le _) MP le_rfl h'
    omega
  have huω : P 0 ≠ P mω := fun h' => by
    have := hPinj 0 (Nat.zero_le _) mω hωM.le h'
    omega
  have hvω : P MP ≠ P mω := fun h' => by
    have := hPinj MP le_rfl mω hωM.le h'
    omega
  have hInv₀ : ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ S₁ := fun l h1 h2 h' =>
    hP₁out l h1 h2 (hS₀T (by rw [hS₁] at h'; exact h'))
  obtain ⟨c₂, S₂, α₂, h₂, hInv₂, hS₁₂, hnC⟩ := h₁.run1 hloop hdeg hno he hNB hEU
    (hjN.trans hNn) huv hR₁ hR₂ hdisj hFH hπη (hnotFm π hπτ) hP₁ hηH hInv₀
  have hr₀S₂ : p₁ 0 ∈ S₂ := hS₁₂ (by rw [hS₁]; exact hr₀)
  by_cases hηT : ∃ x ∈ stage ends s c₂ e α₀ δ j, Misses ends s c₂ x η
  · exact h₂.phase1_eta hloop hdeg hno he hNB (hjN.trans hNn) huv huω hvω hR₁ hR₂ hFH hτFm hP₁
      hlw hω hr₀τ hr₀S₂ hηT
  push Not at hηT
  have hmeet : ∃ l, lw ≤ l ∧ l ≤ M₁ ∧ p₁ l ∈ stage ends s c₂ e α₀ δ j := by
    by_contra hno
    push Not at hno
    exact hnC ⟨hηT, hno⟩
  -- the walks
  have hXuH : EdgesIn gu mu H := by
    intro a h1 h2
    rcases hXuE a h1 h2 with ⟨l, hl0, hl1, hq⟩ | ⟨t', ht0, ht1, hq⟩
    · rw [← hq]; exact hEH l hl0 hl1
    · rw [← hq]; exact hPH t' ht0 (by omega)
  have hXvH : EdgesIn gv mv H := by
    intro a h1 h2
    rcases hXvE a h1 h2 with ⟨l, hl0, hl1, hq⟩ | ⟨t', ht0, ht1, hq⟩
    · rw [← hq]; exact hDH l hl0 hl1
    · rw [← hq]; exact hPH t' (by omega) ht1
  have hXpu := hPw.seg (Nat.zero_le mω) hωM.le
  have hXpv := (hPw.seg hωM.le le_rfl).rev
  exact h₂.phase2_false hloop hdeg hno he hNB hEU (hjN.trans hNn) hτη hπη (hnotFm π hπτ) hτFm
    hP₁ hM₁ hend₁ hr₀τ hr₀S₂ hlw hω hInv₂ hηT hmeet hηH huv huω hvω
    hR₁ hR₂ hdisj hFH hXu hXv hXu0 hXum hXv0 hXvm hXuH hXvH
    (fun a b h1 h2 h3 h4 h' => hXdis _ (hXuE a h1 h2) (h' ▸ hXvE b h3 h4))
    hXpu hXpv (by simp) (by simp) (by show P (mω + (MP - mω - 0)) = P MP; congr 1; omega)
    (by show P (mω + (MP - mω - (MP - mω))) = P mω; congr 1; omega)
    (fun a h1 h2 => hPH (0 + a) (by omega) (by omega))
    (fun a h1 h2 => hPH (mω + (MP - mω + 1 - a)) (by omega) (by omega))

/-- **Jing's Lemma 4.6 on a stage.** -/
theorem lemma46S [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n N : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjN : j ≤ N)
    (hNn : N ≤ n) {c : ι → Fin k} (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ N)
    {α β : Fin k} {E : ℕ → V} {Eg : ℕ → ι} {ME : ℕ} (hE : IsExit ends s c α β (stage ends s c e α₀ δ N) E Eg ME)
    (hα : Misses ends s c (E 0) α) (hnoβ : ∀ x ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c x β)
    (hxj1 : 1 ≤ j → E 0 ∉ stage ends s c e α₀ δ (j - 1)) {r : ℕ} (hxr : E 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hxmin : ∀ m < r, E 0 ∉ layer ends s c (Wset ends s c e α₀ δ j) m)
    {π τ η : Fin k} {z : V} (hzS : z ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hzπ : Misses ends s c z π)
    (hπα : π ≠ α) (hπβ : π ≠ β) (hπτ : π ≠ τ) (hπη : π ≠ η) (hατ : α ≠ τ) (hαη : α ≠ η)
    (hβτ : β ≠ τ) (hβη : β ≠ η) (hτη : τ ≠ η)
    (hηS : ∀ x ∈ layer ends s c (Wset ends s c e α₀ δ j) r, ¬ Misses ends s c x η)
    {D : ℕ → V} {Dg : ℕ → ι} {MD l₂ : ℕ} (hD : IsChainPath ends s c α β D Dg MD)
    (hD0 : D 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hDx : D 0 ≠ E 0) (hl₂ : l₂ ≤ MD)
    (hDout : ∀ l, 1 ≤ l → l ≤ l₂ → D l ∉ stage ends s c e α₀ δ N)
    {P : ℕ → V} {Pq : ℕ → ι} {MP mω : ℕ} (hPw : IsWalk ends s P Pq MP)
    (hPinj : ∀ a ≤ MP, ∀ b ≤ MP, P a = P b → a = b) (hPout : ∀ t ≤ MP, P t ∉ stage ends s c e α₀ δ N)
    (hPcol : ∀ t, 1 ≤ t → t ≤ MP → c (Pq t) = τ ∨ c (Pq t) = η ∨ c (Pq t) = β)
    (h0ω : 0 < mω) (hωM : mω < MP) (hωβ : Misses ends s c (P mω) β)
    (hu : Misses ends s c (P 0) η ∨ Misses ends s c (P 0) τ ∨ Misses ends s c (P 0) β)
    (hv : Misses ends s c (P MP) η ∨ Misses ends s c (P MP) τ ∨ Misses ends s c (P MP) β)
    {l₁ m₁ m₂ : ℕ} (hl₁ : l₁ ≤ ME) (hm12 : m₁ ≠ m₂) (hm₁ : m₁ ≤ MP) (hm₂ : m₂ ≤ MP) (hEP : E l₁ = P m₁)
    (hDP : D l₂ = P m₂) (hEfirst : ∀ l < l₁, ∀ t ≤ MP, E l ≠ P t)
    (hDfirst : ∀ l < l₂, ∀ t ≤ MP, D l ≠ P t)
    {p₁ : ℕ → V} {q₁ : ℕ → ι} {M₁ lw : ℕ} (hP₁ : IsChainPath ends s c τ η p₁ q₁ M₁)
    (hM₁ : 1 ≤ M₁) (hend₁ : MissAB ends s c τ η (p₁ M₁))
    (hr₀ : p₁ 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hr₀τ : Misses ends s c (p₁ 0) τ)
    (hlw : lw ≤ M₁) (hω : p₁ lw = P mω) (hP₁out : ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ stage ends s c e α₀ δ N)
    (hηP : ∀ t, 1 ≤ t → t ≤ MP → c (Pq t) = η → ∃ l, lw < l ∧ l ≤ M₁ ∧ q₁ l = Pq t) :
    False := by
  rcases Nat.lt_or_gt_of_ne hm12 with hlt | hgt
  · exact lemma46S_core hloop hdeg hno he hNB hEU hjN hNn hc hadm hE hα hnoβ hxj1 hxr hxmin hzS
      hzπ hπα hπβ hπτ hπη hατ hαη hβτ hβη hτη hηS hD hD0 hDx hl₂ hDout hPw hPinj hPout hPcol h0ω
      hωM hωβ hu hv hl₁ hlt hm₂ hEP hDP hEfirst hDfirst hP₁ hM₁ hend₁ hr₀ hr₀τ hlw hω hP₁out hηP
  · -- reverse `P`
    refine lemma46S_core (P := fun t => P (MP - t)) (Pq := fun t => Pq (MP + 1 - t)) (MP := MP)
      (mω := MP - mω) (m₁ := MP - m₁) (m₂ := MP - m₂) hloop hdeg hno he hNB hEU hjN hNn hc hadm
      hE hα hnoβ hxj1 hxr hxmin hzS hzπ hπα hπβ hπτ hπη hατ hαη hβτ hβη hτη hηS hD hD0 hDx hl₂
      hDout hPw.rev
      (fun a ha b hb h' => by have := hPinj _ (Nat.sub_le _ _) _ (Nat.sub_le _ _) h'; omega)
      (fun t' ht => hPout _ (Nat.sub_le _ _))
      (fun t' h1 h2 => hPcol _ (by omega) (by omega)) (by omega) (by omega)
      (by rw [show MP - (MP - mω) = mω by omega]; exact hωβ)
      (by simpa using hv) (by simpa using hu) hl₁ (by omega) (Nat.sub_le _ _)
      (by rw [show MP - (MP - m₁) = m₁ by omega]; exact hEP)
      (by rw [show MP - (MP - m₂) = m₂ by omega]; exact hDP)
      (fun l hl t' ht => hEfirst l hl _ (Nat.sub_le _ _))
      (fun l hl t' ht => hDfirst l hl _ (Nat.sub_le _ _)) hP₁ hM₁ hend₁ hr₀ hr₀τ hlw
      (by rw [show MP - (MP - mω) = mω by omega]; exact hω) hP₁out
      (fun t' h1 h2 hη => hηP _ (by omega) (by omega) hη)

end GoldbergSeymour

-- Source module GoldbergSeymour.Claim7Pre
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Preliminaries for Jing's claim (7)

* `a3_meets_core`: parts (i)–(iv) of `a3_meets`, without its last hypothesis: if `c'` differs
  from `c` only on edges inside the vertex set of a path `P` disjoint from stage `N`, and the
  exit vertices `x` (under `c`) and `y` (under `c'`) differ, then the exit path from `x` meets
  `P` and `y` is the root of a `c`-ear meeting `P`.
* `chain_through`: a chain path from an interior vertex `x 0` to an end `x m` of its chain extends
  beyond `x 0` to a maximal chain path through it.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}

set_option maxHeartbeats 1000000 in
/-- **Jing's (2), parts (i)–(iv).** -/
theorem a3_meets_core (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') {N : ℕ} (hEUN : ExitUniq ends s e k N)
    (hadm : Adm ends s e c α₀ N) (hadm' : Adm ends s e c' α₀ N)
    (hTT : stage ends s c' e α₀ δ N = stage ends s c e α₀ δ N)
    (hAg : AgreeAt ends s c c' (stage ends s c e α₀ δ N)) {γ δ' : Fin k}
    (hγ : ∃ z ∈ stage ends s c e α₀ δ N, Misses ends s c z γ)
    (hnoδ : ∀ w ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c w δ')
    {P : ℕ → V} {MP : ℕ} (hPout : ∀ l ≤ MP, P l ∉ stage ends s c e α₀ δ N)
    (hdiff : ∀ i ∈ s, c' i ≠ c i → (ends i).1 ∈ pathSet P MP ∧ (ends i).2 ∈ pathSet P MP)
    {E E' : ℕ → V} {Eg Eg' : ℕ → ι} {ME ME' : ℕ}
    (hE : IsExit ends s c γ δ' (stage ends s c e α₀ δ N) E Eg ME)
    (hE' : IsExit ends s c' γ δ' (stage ends s c e α₀ δ N) E' Eg' ME') (hxy : E 0 ≠ E' 0) :
    (∃ l₁ m₁, l₁ ≤ ME ∧ m₁ ≤ MP ∧ E l₁ = P m₁) ∧
    (∃ (D : ℕ → V) (Dg : ℕ → ι) (l₂ m₂ : ℕ), IsChainPath ends s c γ δ' D Dg l₂ ∧ D 0 = E' 0 ∧
      (∀ l, 1 ≤ l → l ≤ l₂ → D l ∉ stage ends s c e α₀ δ N) ∧ m₂ ≤ MP ∧ D l₂ = P m₂) := by
  set T := stage ends s c e α₀ δ N with hTdef
  have hcl : Closed ends s c T := stage_closed N
  have hcl' : Closed ends s c' T := hAg.closed_iff.mp hcl
  obtain ⟨z, hzT, hzγ⟩ := hγ
  have hzγ' : Misses ends s c' z γ := (hAg.misses_iff hzT γ).mp hzγ
  have hγδ : γ ≠ δ' := fun h => hnoδ z hzT (h ▸ hzγ)
  have hTP : ∀ v ∈ T, v ∉ pathSet P MP := by
    rintro v hv ⟨l, hl, rfl⟩
    exact hPout l hl hv
  have hedge : ∀ i ∈ s, ((ends i).1 ∉ pathSet P MP ∨ (ends i).2 ∉ pathSet P MP) → c i = c' i := by
    intro i hi h
    by_contra hne
    obtain ⟨h1, h2⟩ := hdiff i hi (Ne.symm hne)
    rcases h with h | h
    · exact h h1
    · exact h h2
  have hvert : ∀ v, v ∉ pathSet P MP → AgreeAt ends s c c' {v} := by
    intro v hv i hi w hw hinc
    rw [mem_singleton] at hw
    subst hw
    apply hedge i hi
    rcases hinc with h | h
    · exact Or.inl (h ▸ hv)
    · exact Or.inr (h ▸ hv)
  have hpathc' : ∀ {a b : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}, IsChainPath ends s c a b x g m →
      (∀ l ≤ m, x l ∉ pathSet P MP) → IsChainPath ends s c' a b x g m := by
    intro a b x g m hX hoff
    refine hX.of_eq fun l h1 h2 => hedge _ (hX.mem l h1 h2) ?_
    rcases hX.joins l h1 h2 with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact Or.inl (e1 ▸ hoff l h2)
    · exact Or.inl (e1 ▸ hoff (l - 1) (by omega))
  have hEU' : ∀ {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ},
      IsExit ends s c' γ δ' T x₁ g₁ m₁ → IsExit ends s c' γ δ' T x₂ g₂ m₂ → x₁ 0 = x₂ 0 := by
    intro x₁ x₂ g₁ g₂ m₁ m₂ h₁ h₂
    rw [← hTT] at h₁ h₂
    exact exit_start_eq hc' hEUN hadm' ⟨z, hTT ▸ hzT, hzγ'⟩ h₁ h₂
  -- (i) `P` meets the exit path from `x`
  have hmeetE : ∃ l, l ≤ ME ∧ E l ∈ pathSet P MP := by
    by_contra hno
    push Not at hno
    have hE₁ : IsExit ends s c' γ δ' T E Eg ME :=
      ⟨hE.one_le, hpathc' hE.path hno, hE.start, hE.out,
        by
          have h := hE.last
          rcases h with h | h
          · exact Or.inl (((hvert _ (hno ME le_rfl)).misses_iff (mem_singleton_self _) _).mp h)
          · exact Or.inr (((hvert _ (hno ME le_rfl)).misses_iff (mem_singleton_self _) _).mp h)⟩
    exact hxy (hEU' hE₁ hE')
  obtain ⟨l₁, hl₁, hl₁P⟩ := hmeetE
  obtain ⟨m₁, hm₁, hm₁eq⟩ := mem_pathSet.mp hl₁P
  -- (ii) the ear at `y`
  have hyT : E' 0 ∈ T := hE'.start
  have hJ1 := hE'.path.joins 1 le_rfl hE'.one_le
  simp only [Nat.sub_self] at hJ1
  have hi₀ : Eg' 1 ∈ s := hE'.path.mem 1 le_rfl hE'.one_le
  have hcol' : c' (Eg' 1) = δ' := hE'.first_colour hcl' ⟨z, hzT, hzγ'⟩
  have hcol : c (Eg' 1) = δ' := by
    rw [hedge _ hi₀ (by
      rcases hJ1 with ⟨-, e2⟩ | ⟨e1, -⟩
      · exact Or.inr (e2 ▸ hTP _ hyT)
      · exact Or.inl (e1 ▸ hTP _ hyT))]
    exact hcol'
  have hb : IsBoundary ends T (Eg' 1) := by
    have h1 := hE'.out 1 le_rfl hE'.one_le
    unfold IsBoundary
    rcases hJ1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨h1, hyT⟩
    · left; rw [e1, e2]; exact ⟨hyT, h1⟩
  have hγX : ∀ i ∈ s, IsBoundary ends T i → c i ≠ γ := fun i hi hbi h =>
    hcl i hi hbi z hzT (h ▸ hzγ)
  obtain ⟨D, Dg, MD, hD, hMD, hD0, hDg1, hret | hex⟩ :=
    exit_or_return hc hloop hγδ hγX hyT hi₀ hb hJ1.incident_right hcol
  swap
  · exact absurd (hD0.symm.trans (exit_start_eq hc hEUN hadm ⟨z, hzT, hzγ⟩ hex hE)) (Ne.symm hxy)
  obtain ⟨hDMT, hDint⟩ := hret
  -- (iii) the ear cannot be unchanged
  have hunch : (∀ l, 1 ≤ l → l ≤ MD → c (Dg l) = c' (Dg l)) → False := by
    intro hall
    have hDc' := hD.of_eq hall
    have hag := hDc'.agree_of_first hc' hE'.path hD0 (fun _ _ => hDg1)
    rcases Nat.lt_or_ge ME' MD with hlt | hle
    · have := (hag ME' hlt.le le_rfl).1
      exact hDc'.not_missAB hc' hE'.one_le (by omega) (this ▸ hE'.last)
    · have := (hag MD le_rfl hle).1
      exact hE'.out MD hMD hle (this ▸ hDMT)
  -- (iv) `P` meets the ear
  have hmeetD : ∃ l, l ≤ MD ∧ D l ∈ pathSet P MP := by
    by_contra hno
    push Not at hno
    exact hunch fun l h1 h2 => hedge _ (hD.mem l h1 h2) (by
      rcases hD.joins l h1 h2 with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact Or.inl (e1 ▸ hno l h2)
      · exact Or.inl (e1 ▸ hno (l - 1) (by omega)))
  obtain ⟨l₂, ⟨hl₂, hl₂P⟩, hl₂min⟩ : ∃ l, (l ≤ MD ∧ D l ∈ pathSet P MP) ∧
      ∀ l' < l, ¬ (l' ≤ MD ∧ D l' ∈ pathSet P MP) :=
    ⟨Nat.find hmeetD, Nat.find_spec hmeetD, fun l' h => Nat.find_min hmeetD h⟩
  obtain ⟨m₂, hm₂, hm₂eq⟩ := mem_pathSet.mp hl₂P
  have hl₂M : l₂ < MD := by
    rcases Nat.lt_or_ge l₂ MD with h | h
    · exact h
    · obtain rfl : l₂ = MD := by omega
      exact absurd hl₂P (hTP _ hDMT)
  exact ⟨⟨l₁, m₁, hl₁, hm₁, hm₁eq.symm⟩,
    ⟨D, Dg, l₂, m₂, hD.mono hl₂M.le, hD0, fun l h1 h2 => hDint l (by omega) (by omega), hm₂,
      hm₂eq.symm⟩⟩

/-- **A maximal chain path through an interior vertex**: a chain path from `x 0` (not an end of
its chain) to an end `x m` extends beyond `x 0`. -/
theorem chain_through (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {a b : Fin k} (hab : a ≠ b) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c a b x g m) (hm1 : 1 ≤ m) (hend : MissAB ends s c a b (x m))
    (h0 : ¬ MissAB ends s c a b (x 0)) :
    ∃ (X : ℕ → V) (G : ℕ → ι) (MX : ℕ), IsChainPath ends s c a b X G MX ∧ m < MX ∧
      (∀ l ≤ m, X l = x (m - l)) ∧ MissAB ends s c a b (X 0) ∧ MissAB ends s c a b (X MX) := by
  have hR := hP.reverse
  have hi₀ : g m ∈ s := hP.mem m hm1 le_rfl
  have hJ := hP.joins m hm1 le_rfl
  obtain ⟨X, G, MX, hMX1, hX, hX0, hG1, hmax⟩ :=
    exists_maxChainPath_from (c := c) (α := a) (β := b) hloop hi₀ hJ.incident_left
      (hP.col m hm1 le_rfl)
  have hRm0 : (fun n => x (m - n)) 0 = x m := by simp
  have hag := hX.agree_of_first hc hR (by rw [hX0]; simp) (fun _ _ => by rw [hG1]; simp)
  have hXend : MissAB ends s c a b (X MX) := by
    apply hX.end_missAB_of hc hloop hab hMX1 _ hmax
    intro i hi hcolI hJi hne
    rw [hX0] at hJi
    rcases hend with h | h
    · have hcg : c (G 1) = b := by
        rw [hG1]
        rcases hP.col m hm1 le_rfl with h' | h'
        · exact absurd h' (h _ hi₀ hJ.incident_left)
        · exact h'
      rcases hcolI with h' | h'
      · exact h _ hi hJi.incident_left h'
      · exact hne (h'.trans hcg.symm)
    · have hcg : c (G 1) = a := by
        rw [hG1]
        rcases hP.col m hm1 le_rfl with h' | h'
        · exact h'
        · exact absurd h' (h _ hi₀ hJ.incident_left)
      rcases hcolI with h' | h'
      · exact hne (h'.trans hcg.symm)
      · exact h _ hi hJi.incident_left h'
  have hlen : m < MX := by
    rcases Nat.lt_or_ge m MX with h | h
    · exact h
    · exfalso
      have hXm : X MX = x (m - MX) := (hag MX le_rfl h).1
      rcases Nat.eq_or_lt_of_le h with heq | hlt
      · subst heq
        rw [Nat.sub_self] at hXm
        exact h0 (hXm ▸ hXend)
      · exact hP.not_missAB hc (l := m - MX) (by omega) (by omega) (hXm ▸ hXend)
  refine ⟨X, G, MX, hX, hlen, fun l hl => (hag l (by omega) hl).1, hX0 ▸ hend, hXend⟩

end GoldbergSeymour
