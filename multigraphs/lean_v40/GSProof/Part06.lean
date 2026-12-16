-- Adapted for Lean 4.34.1 from Juan Pablo Traverso Gianini's Apache-2.0 proofs.
-- See LICENSE. Imports narrowed, modules grouped, exposure markers removed.
-- jtraverso/shannon-edge-colouring d590cfeb50d88710b454905f896aab928fcb5156
-- jtraverso/goldberg-seymour 76b97d2544ab1d30f00833e99270c19f964055df
import GSProof.Part05

-- Source module GoldbergSeymour.HierClaim56
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's Claim 5.6, Case I: two missing colours inside the levels

* `same_chain_level`: if `a` is missing at `u ∈ W`, `b` at `w ∈ W`, `W` is elementary and the
  `a`/`b`-exit paths of `W` have at most one end, then `u` and `w` are the two ends of one
  `a`/`b`-chain.
* `claim56_low` (Claim 5.6, Case I): in a hierarchy, the vertices `u`, `w` of `U_q` missing `a`,
  `b` are on the same `a`/`b`-chain, provided `u` enters the levels no later than `w`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q : ℕ}

/-- **Two missing colours in an elementary set with at most one exit end** are missing at the
two ends of one chain. -/
theorem same_chain_level (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {W : Finset V} (hel : Elementary ends s c W) {a b : Fin k} (hab : a ≠ b) {u w' : V}
    (huW : u ∈ W) (hwW : w' ∈ W) (hua : Misses ends s c u a) (hwb : Misses ends s c w' b)
    (hI : ∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ), IsExit ends s c a b W x₁ g₁ m₁ →
      IsExit ends s c a b W x₂ g₂ m₂ → x₁ m₁ = x₂ m₂) :
    (kempeGraph ends s c a b).Reachable u w' := by
  by_contra hnr
  have huw : u ≠ w' := fun h => hnr (h ▸ SimpleGraph.Reachable.refl _)
  -- the other end of the chain of `u`
  have hub : ¬ Misses ends s c u b := fun h => hel u huW w' hwW huw b h hwb
  have hbedge : ∃ i ∈ s, Incident ends i u ∧ c i = b := by
    unfold Misses at hub
    push Not at hub
    exact hub
  obtain ⟨i, hi, hIu, hcu⟩ := hbedge
  obtain ⟨zu, hzu, hzum, hru⟩ :=
    exists_other_end hc hloop hab (Or.inl hua) hi hIu (Or.inr hcu)
  have hzuW : zu ∉ W := by
    intro h
    rcases hzum with h' | h'
    · exact hzu (by
        by_contra hne
        exact hel zu h u huW hne a h' hua)
    · have : zu = w' := by
        by_contra hne
        exact hel zu h w' hwW hne b h' hwb
      exact hnr (this ▸ hru)
  obtain ⟨x₁, g₁, m₁, hE₁, he₁⟩ := exists_exit_of_reachable hru.symm huW hzuW hzum
  -- the other end of the chain of `w'`
  have hwa : ¬ Misses ends s c w' a := fun h => hel w' hwW u huW huw.symm a h hua
  have haedge : ∃ i ∈ s, Incident ends i w' ∧ c i = a := by
    unfold Misses at hwa
    push Not at hwa
    exact hwa
  obtain ⟨i', hi', hIw, hcw⟩ := haedge
  obtain ⟨zw, hzw, hzwm, hrw⟩ :=
    exists_other_end hc hloop hab (Or.inr hwb) hi' hIw (Or.inl hcw)
  have hzwW : zw ∉ W := by
    intro h
    rcases hzwm with h' | h'
    · have : zw = u := by
        by_contra hne
        exact hel zw h u huW hne a h' hua
      exact hnr (this ▸ hrw).symm
    · exact hzw (by
        by_contra hne
        exact hel zw h w' hwW hne b h' hwb)
  obtain ⟨x₂, g₂, m₂, hE₂, he₂⟩ := exists_exit_of_reachable hrw.symm hwW hzwW hzwm
  have heq : zu = zw := he₁.symm.trans ((hI _ _ _ _ _ _ hE₁ hE₂).trans he₂)
  exact hnr (hru.trans (heq ▸ hrw.symm))

set_option maxHeartbeats 1000000 in
/-- **Jing's Claim 5.6, Case I**: the vertices of `U_q` missing `a` and `b` are the ends of one
`a`/`b`-chain, if the one missing `a` enters the levels no later than the one missing `b`. -/
theorem claim56_low (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (hB : Base ends s c e α₀ γ δ n L w m)
    (hLow : IsLow ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q)
    (hF : FirstE c (δ n) (w m) y f (pb q))
    (helU : Elementary ends s c (TV (L m) y (pb q))) {a b : Fin k} (hab : a ≠ b) {u w' : V}
    (hu : u ∈ TV (L m) y (pb q)) (hw : w' ∈ TV (L m) y (pb q)) (hua : Misses ends s c u a)
    (hwb : Misses ends s c w' b)
    (hord : ∀ j ≤ q, w' ∈ TV (L m) y (pb j) → u ∈ TV (L m) y (pb j)) :
    (kempeGraph ends s c a b).Reachable u w' := by
  have hsub : ∀ j ≤ q, TV (L m) y (pb j) ⊆ TV (L m) y (pb q) := fun j hj =>
    TV_mono (hLow.pb_mono hj le_rfl)
  have helj : ∀ j ≤ q, Elementary ends s c (TV (L m) y (pb j)) := fun j hj x hx z hz =>
    helU x (hsub j hj hx) z (hsub j hj hz)
  by_cases hb0 : b = α₀
  · -- at the first level of `a`, both `a` and `α₀` are closed
    subst hb0
    have hex : ∃ j, ∃ v ∈ TV (L m) y (pb j), Misses ends s c v a := ⟨q, u, hu, hua⟩
    have hjq : Nat.find hex ≤ q := Nat.find_min' hex ⟨u, hu, hua⟩
    obtain ⟨v, hv, hva⟩ := Nat.find_spec hex
    have hvu : v = u := by
      by_contra hne
      exact helU v (hsub _ hjq hv) u hu hne a hva hua
    have hcla := hLow.closed_of_min hB.closed hjq ⟨v, hv, hva⟩
      (fun r' hr' v' hv' hm' => Nat.find_min hex hr' ⟨v', hv', hm'⟩)
    have hclα₀ := hLow.closed_α₀ hB.closed hB.exαL hjq
    obtain ⟨z₀, hz₀, hz₀α⟩ := hB.exαL
    have hwz : w' = z₀ := by
      by_contra hne
      exact helU w' hw z₀ (base_subset_TV _ hz₀) hne b hwb hz₀α
    refine same_chain_level hB.proper G.hloop (helj _ hjq) hab (hvu ▸ hv)
      (hwz ▸ base_subset_TV _ hz₀) hua hwb ?_
    intro x₁ x₂ g₁ g₂ m₁ m₂ hE₁ _
    exfalso
    have hJ := hE₁.path.joins 1 le_rfl hE₁.one_le
    simp only [Nat.sub_self] at hJ
    have hbd := hJ.symm.isBoundary hE₁.start (hE₁.out 1 le_rfl hE₁.one_le)
    have hmem := hE₁.path.mem 1 le_rfl hE₁.one_le
    rcases hE₁.path.col 1 le_rfl hE₁.one_le with h | h
    · exact hcla _ hmem hbd h
    · exact hclα₀ _ hmem hbd h
  · -- the first level of `b`: exit uniqueness for the closed colour `b ≠ α₀`
    have hex : ∃ j, ∃ v ∈ TV (L m) y (pb j), Misses ends s c v b := ⟨q, w', hw, hwb⟩
    have hjq : Nat.find hex ≤ q := Nat.find_min' hex ⟨w', hw, hwb⟩
    obtain ⟨v, hv, hvb⟩ := Nat.find_spec hex
    have hvw : v = w' := by
      by_contra hne
      exact helU v (hsub _ hjq hv) w' hw hne b hvb hwb
    have hclb := hLow.closed_of_min hB.closed hjq ⟨v, hv, hvb⟩
      (fun r' hr' v' hv' hm' => Nat.find_min hex hr' ⟨v', hv', hm'⟩)
    have hwj : w' ∈ TV (L m) y (pb (Nat.find hex)) := hvw ▸ hv
    have hFj : FirstE c (δ n) (w m) y f (pb (Nat.find hex)) := fun h1 =>
      hF (h1.trans (hLow.pb_mono hjq le_rfl))
    have huniq := hI _ hjq c α₀ γ δ L w m y f pb Γ hmM hB (hLow.mono hjq) hFj b a hb0
      ⟨w', hwj, hwb⟩ hclb
    exact same_chain_level hB.proper G.hloop (helj _ hjq) hab (hord _ hjq hwj) hwj hua hwb
      (fun x₁ x₂ g₁ g₂ m₁ m₂ hE₁ hE₂ => huniq _ _ _ _ _ _ hE₁.symm hE₂.symm)

end GoldbergSeymour

-- Source module GoldbergSeymour.HierClaim56b
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's Claim 5.6, Cases II and III: a colour missing at a vertex of the top level

`claim56_top`: in a state of the proof of Statement A, let `b` be missing at the top vertex
`y t` (`t < P`) and `a ≠ α₀` at an earlier vertex `u`, with `a` unused on the top tree edges after the
first one up to `y t`; if `u` is a top vertex too, assume that `a` and `b` are not dangerous. Then `u` and
`y t` are the ends of one `a`/`b`-chain.

Otherwise the Kempe change on the chain of `y t` keeps the hierarchy up to `y t`
(`AState.swap_out` if `u ∈ U_q`: the chain avoids the last level `U_r` for which `a` is closed,
by exit uniqueness; `AState.swap_through` if `u ∉ U_q`), after which `u` and `y t` both miss
`a`: the tree up to `y t` is not elementary, contradicting the induction hypothesis.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

set_option maxHeartbeats 4000000 in
/-- **Jing's Claim 5.6, Cases II and III.** -/
theorem claim56_top (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hIH : ∀ (c' : ι → Fin k) (t : ℕ), pb q < t → t < P →
      Base ends s c' e α₀ γ δ n L w m →
      IsHier ends s c' α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q t →
      FirstE c' (δ n) (w m) y f t → Elementary ends s c' (TV (L m) y t))
    {a b : Fin k} (hab : a ≠ b) {u : V} {t : ℕ} (ht : pb q < t) (htP : t < P)
    (hu : u ∈ TV (L m) y (t - 1)) (hua : Misses ends s c u a)
    (hwb : Misses ends s c (y t) b) (ha0 : a ≠ α₀)
    (hun : ∀ i, pb q < i → 2 ≤ i → i ≤ t → c (f i) ≠ a)
    (hnd : u ∉ TV (L m) y (pb q) →
      ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) a ∧
      ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) b) :
    (kempeGraph ends s c a b).Reachable u (y t) := by
  by_contra hnr
  set Dn := (range (n + 1)).image δ with hDn
  have hc := S.base.proper
  have hLow := S.hier.low
  have hTt : TV (L m) y t ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have hTt1 : TV (L m) y (t - 1) ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have hUqt : TV (L m) y (pb q) ⊆ TV (L m) y (t - 1) := TV_mono (by omega)
  have hytT : y t ∈ TV (L m) y t := mem_TV_self (by omega) le_rfl
  have hytnew : y t ∉ TV (L m) y (t - 1) := S.hier.new_all (by omega) htP.le
  have huyt : u ≠ y t := fun h => hytnew (h ▸ hu)
  -- uniqueness of the vertices missing `a`, `b`
  have honlya : ∀ v ∈ TV (L m) y (P - 1), Misses ends s c v a → v = u := by
    intro v hv hm
    by_contra hne
    exact S.el v hv u (hTt1 hu) hne a hm hua
  have honlyb : ∀ v ∈ TV (L m) y (P - 1), Misses ends s c v b → v = y t := by
    intro v hv hm
    by_contra hne
    exact S.el v hv (y t) (hTt hytT) hne b hm hwb
  have hbnotU : ∀ v ∈ TV (L m) y (t - 1), ¬ Misses ends s c v b := fun v hv hm =>
    hytnew ((honlyb v (hTt1 hv) hm) ▸ hv)
  -- the chain of `y t`
  have hyta : ¬ Misses ends s c (y t) a := fun h => huyt (honlya _ (hTt hytT) h).symm
  have haedge : ∃ i ∈ s, Incident ends i (y t) ∧ c i = a := by
    unfold Misses at hyta
    push Not at hyta
    exact hyta
  obtain ⟨i₀, hi₀, hIy, hci₀⟩ := haedge
  obtain ⟨X, Xg, MX, hM1, hX, hX0, hXM⟩ :=
    exists_path_from hc G.hloop hab (Or.inr hwb) hi₀ hIy (Or.inl hci₀)
  have hX0' : MissAB ends s c a b (X 0) := by rw [hX0]; exact Or.inr hwb
  have hK : KempeClosed ends s c a b (pathSet X MX) := hX.kempeClosed hc hM1 hX0' hXM
  have hreach : ∀ l ≤ MX, (kempeGraph ends s c a b).Reachable (y t) (X l) := fun l hl => by
    have := hX.reachable l hl
    rwa [hX0] at this
  have huX : u ∉ pathSet X MX := by
    rintro ⟨l, hl, hl'⟩
    exact hnr (hl' ▸ hreach l hl).symm
  have hytX : y t ∈ pathSet X MX := mem_pathSet.mpr ⟨0, Nat.zero_le _, hX0⟩
  -- the prefix state
  have S' : AState ends s e n c α₀ γ δ L w m y f pb Γ q t :=
    ⟨S.base, ⟨hLow, S.hier.top.take ht.le htP.le, S.hier.fresh⟩, fun h1 => S.first (by omega),
      ht, fun x hx z hz => S.el x (hTt1 hx) z (hTt1 hz)⟩
  have hm : ∀ v ∈ TV (L m) y (t - 1), v ∈ pathSet X MX →
      ¬ Misses ends s c v a ∧ ¬ Misses ends s c v b := fun v hv hC =>
    ⟨fun h => huX ((honlya v (hTt1 hv) h) ▸ hC), hbnotU v hv⟩
  -- tree edges after the first are not coloured `a` or `b` up to `y t`
  have hcolb : ∀ i, 2 ≤ i → i ≤ t → c (f i) ≠ b := by
    intro i h2 hi hcb
    obtain ⟨v, hv, hmv⟩ := S.hier.taa_all h2 (by omega)
    exact hbnotU v (TV_mono (by omega) hv) (hcb ▸ hmv)
  -- the final contradiction, given the new state
  have hfin : AState ends s e n (kempeSwap ends c a b (pathSet X MX)) α₀ γ δ L w m y f pb Γ q t ∧
      (∀ v ∈ TV (L m) y (t - 1), ∀ d,
        Misses ends s (kempeSwap ends c a b (pathSet X MX)) v d ↔ Misses ends s c v d) →
      False := by
    rintro ⟨Sπ, hm'⟩
    have hel := hIH _ t ht htP Sπ.base Sπ.hier Sπ.first
    have h1 : Misses ends s (kempeSwap ends c a b (pathSet X MX)) (y t) a := by
      have h2 := misses_kempeSwap_of_mem_iff hK hytX a
      rw [Equiv.swap_apply_left] at h2
      exact h2.mpr hwb
    exact hel u (TV_mono (by omega) hu) (y t) hytT huyt a ((hm' u hu a).mpr hua) h1
  by_cases huU : u ∈ TV (L m) y (pb q)
  · -- Case II: the last level for which `a` is missing and closed
    have helj : ∀ j ≤ q, Elementary ends s c (TV (L m) y (pb j)) := fun j hj x hx z hz =>
      S.el x (hTt1 (hUqt (TV_mono (hLow.pb_mono hj le_rfl) hx))) z
        (hTt1 (hUqt (TV_mono (hLow.pb_mono hj le_rfl) hz)))
    have hex : ∃ j, ∃ v ∈ TV (L m) y (pb j), Misses ends s c v a := ⟨q, u, huU, hua⟩
    have hjq : Nat.find hex ≤ q := Nat.find_min' hex ⟨u, huU, hua⟩
    have hclmin := hLow.closed_of_min S.base.closed hjq (Nat.find_spec hex)
      (fun r' hr' v' hv' hm'' => Nat.find_min hex hr' ⟨v', hv', hm''⟩)
    set Pr : ℕ → Prop := fun r => (∃ v ∈ TV (L m) y (pb r), Misses ends s c v a) ∧
      ∀ g ∈ s, IsBoundary ends (TV (L m) y (pb r)) g → c g ≠ a with hPr
    have hPr0 : Pr (Nat.find hex) := ⟨Nat.find_spec hex, hclmin⟩
    set r := Nat.findGreatest Pr q with hr
    have hrq : r ≤ q := Nat.findGreatest_le q
    obtain ⟨⟨v, hv, hva⟩, hclr⟩ : Pr r := Nat.findGreatest_spec hjq hPr0
    have hvu : v = u :=
      honlya v (hTt1 (hUqt (TV_mono (hLow.pb_mono hrq le_rfl) hv))) hva
    have huUr : u ∈ TV (L m) y (pb r) := hvu ▸ hv
    have hmax : ∀ j, r < j → j ≤ q → ¬ Pr j := fun j hj hjq' =>
      Nat.findGreatest_is_greatest hj hjq'
    have hUrq : TV (L m) y (pb r) ⊆ TV (L m) y (pb q) := TV_mono (hLow.pb_mono hrq le_rfl)
    have hytUr : y t ∉ TV (L m) y (pb r) := fun h => hytnew (hUqt (hUrq h))
    -- the chain avoids `U_r`
    have hFr : FirstE c (δ n) (w m) y f (pb r) := fun h1 =>
      S.first (by have := hLow.pb_mono hrq le_rfl; have := S.lt; omega)
    have huniq := hI r hrq c α₀ γ δ L w m y f pb Γ hmM S.base (hLow.mono hrq) hFr a b ha0
      ⟨u, huUr, hua⟩ hclr
    have havoid := chain_avoids_of_uniq hc G.hloop (helj r hrq) hab huUr hua huniq hytUr
      (Or.inr hwb) (fun h => hnr h.symm)
    have hdisj : ∀ l ≤ MX, X l ∉ TV (L m) y (pb r) := fun l hl h => havoid _ h (hreach l hl)
    have hdisj' : ∀ v ∈ TV (L m) y (pb r), v ∉ pathSet X MX := by
      rintro v hv ⟨l, hl, rfl⟩
      exact hdisj l hl hv
    -- above `U_r`, `a` is reserved and `b` is not missing
    have hres : ∀ j, r ≤ j → j < q → ∀ z, (z = a ∨ z = b) →
        (∃ v ∈ TV (L m) y (pb (j + 1)), Misses ends s c v z) →
        GamOf ends s c Dn (Γ j) (TV (L m) y (pb (j + 1))) z := by
      rintro j hrj hjq' z (rfl | rfl) ⟨v', hv', hm''⟩
      · by_contra hnG
        exact hmax (j + 1) (by omega) (by omega)
          ⟨⟨v', hv', hm''⟩, hLow.closed_of_not_gamOf hjq' ⟨v', hv', hm''⟩ hnG⟩
      · exact absurd hm'' (hbnotU v' (hUqt (TV_mono (hLow.pb_mono (i := j + 1) (j := q)
          (by omega) le_rfl) hv')))
    -- a tree edge with an end in the base keeps its colour
    have hfirstedge : 1 ≤ t → kempeSwap ends c a b (pathSet X MX) (f 1) = c (f 1) := by
      intro h1
      obtain ⟨hmem, u₁, hu₁, hJ⟩ := S.hier.joins_all le_rfl (by omega : 1 ≤ P)
      rw [Nat.sub_self, TV_zero] at hu₁
      by_contra hne
      obtain ⟨hcol, -, hC1⟩ := kempeSwap_ne_cases hne
      exact hdisj' u₁ (base_subset_TV _ hu₁)
        ((hK.mem_of_incident hmem hcol hJ.incident_right).mpr hC1)
    have hunlow : ∀ i, pb r < i → i ≤ pb q →
        kempeSwap ends c a b (pathSet X MX) (f i) = c (f i) := by
      intro i hir hiq
      rcases Nat.lt_or_ge i 2 with hi1 | hi2
      · obtain rfl : i = 1 := by omega
        exact hfirstedge (by omega)
      · obtain ⟨j, hj, h2, h3⟩ := IsLow.exists_lvl (by omega : 1 ≤ i) q hLow hiq
        have hrj : r ≤ j := by
          by_contra hlt
          push Not at hlt
          have := hLow.pb_mono (i := j + 1) (j := r) (by omega) hrq
          omega
        refine kempeSwap_eq_of_ne (fun hca => ?_) (hcolb i hi2 (by omega))
        have hUrj : TV (L m) y (pb r) ⊆ TV (L m) y (pb (j + 1)) :=
          TV_mono (hLow.pb_mono (i := r) (j := j + 1) (by omega) (by omega))
        obtain ⟨d, hd, hΓd⟩ := hres j hrj hj a (Or.inl rfl) ⟨u, hUrj huUr, hua⟩
        have hlvl := hLow.lvl j hj
        obtain ⟨v', hv', hm''⟩ := hlvl.use i h2 h3 d (hd.mono (TV_mono (hLow.lt j hj).le))
          (by rw [hca]; exact hΓd)
        exact hd.2 v' (TV_mono (by omega) hv') hm''
    have hun' : ∀ i, pb q < i → i ≤ t →
        kempeSwap ends c a b (pathSet X MX) (f i) = c (f i) := by
      intro i hiq hit
      rcases Nat.lt_or_ge i 2 with hi1 | hi2
      · obtain rfl : i = 1 := by omega
        exact hfirstedge (by omega)
      · exact kempeSwap_eq_of_ne (hun i hiq hi2 hit) (hcolb i hi2 hit)
    exact hfin (S'.swap_out G hab hX hM1 hX0' hXM hm (i₀ := t) ht.le
      (fun h => absurd h (lt_irrefl t)) (fun h => absurd h (lt_irrefl t)) hun'
      (fun h => absurd h (lt_irrefl t)) hrq (Or.inl rfl) ha0 ⟨u, huUr, hua⟩ hdisj hres hunlow)
  · -- Case III: `a`, `b` are not dangerous and not missing in `U_q`
    obtain ⟨hnda, hndb⟩ := hnd huU
    have haU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v a := fun v hv hm'' =>
      huU ((honlya v (hTt1 (hUqt hv)) hm'') ▸ hv)
    have hbU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v b := fun v hv =>
      hbnotU v (hUqt hv)
    have haD : ∀ i ≤ n, δ i ≠ a := fun i hi h =>
      hnda ⟨h ▸ mem_image_of_mem δ (mem_range.mpr (by omega)), haU⟩
    have hbD : ∀ i ≤ n, δ i ≠ b := fun i hi h =>
      hndb ⟨h ▸ mem_image_of_mem δ (mem_range.mpr (by omega)), hbU⟩
    have hun' : ∀ i, pb q < i → i ≤ t →
        kempeSwap ends c a b (pathSet X MX) (f i) = c (f i) := by
      intro i hiq hit
      rcases Nat.lt_or_ge i 2 with hi1 | hi2
      · obtain rfl : i = 1 := by omega
        obtain ⟨-, hf1⟩ := S.first (by omega)
        exact kempeSwap_eq_of_ne (by rw [hf1]; exact haD n le_rfl) (by rw [hf1]; exact hbD n le_rfl)
      · exact kempeSwap_eq_of_ne (hun i hiq hi2 hit) (hcolb i hi2 hit)
    exact hfin (S'.swap_through G hX hM1 hX0' hXM hm (i₀ := t) ht.le
      (fun h => absurd h (lt_irrefl t)) (fun h => absurd h (lt_irrefl t)) hun'
      (fun h => absurd h (lt_irrefl t)) haU hbU haD hbD)

end GoldbergSeymour

-- Source module GoldbergSeymour.HierClaim57
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The chain of the last vertex (towards Jing's Claim 5.7)

`chain_last_avoids`: in a state of the proof of Statement A, let `a` be missing at the last
vertex `y P` and at `u` before it, `b` at `w'` before it, with `u`, `w'` on one `a`/`b`-chain
(Claim 5.6). Then the chain `X` of `y P` contains no vertex before `y P` missing `a` or `b`
(a chain has at most two ends). This is the hypothesis `hm` of `AState.swap_out` and
`AState.swap_through`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

/-- **The chain of the last vertex avoids the earlier vertices missing its colours.** -/
theorem chain_last_avoids (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {a b : Fin k}
    {u w' : V} (hu : u ∈ TV (L m) y (P - 1)) (hw : w' ∈ TV (L m) y (P - 1))
    (hua : Misses ends s c u a) (hwb : Misses ends s c w' b)
    (hR : (kempeGraph ends s c a b).Reachable u w')
    {X : ℕ → V} {Xg : ℕ → ι} {MX : ℕ} (hX : IsChainPath ends s c a b X Xg MX)
    (hX0 : X 0 = y P) (hyP : MissAB ends s c a b (y P)) :
    ∀ v ∈ TV (L m) y (P - 1), v ∈ pathSet X MX →
      ¬ Misses ends s c v a ∧ ¬ Misses ends s c v b := by
  have hc := S.base.proper
  have hyPnew : y P ∉ TV (L m) y (P - 1) :=
    S.hier.new_all (by have := S.lt; omega) le_rfl
  have huP : u ≠ y P := fun h => hyPnew (h ▸ hu)
  have hwP : w' ≠ y P := fun h => hyPnew (h ▸ hw)
  have hreach : ∀ l ≤ MX, (kempeGraph ends s c a b).Reachable (y P) (X l) := fun l hl => by
    have := hX.reachable l hl
    rwa [hX0] at this
  -- neither `u` nor `w'` is on the chain of `y P`
  have key : ∀ z, z ∈ pathSet X MX → z ≠ u ∧ z ≠ w' := by
    rintro z ⟨l, hl, rfl⟩
    by_cases huw : u = w'
    · -- `u` misses both colours: it has no `a`/`b`-edge
      have hne : X l ≠ u := by
        intro h
        rcases Nat.eq_zero_or_pos l with rfl | hpos
        · exact huP (h.symm.trans hX0)
        · have hinc := (hX.joins l hpos hl).incident_left
          rw [h] at hinc
          rcases hX.col l hpos hl with h' | h'
          · exact hua _ (hX.mem l hpos hl) hinc h'
          · exact (huw ▸ hwb) _ (hX.mem l hpos hl) hinc h'
      exact ⟨hne, huw ▸ hne⟩
    · have three : (kempeGraph ends s c a b).Reachable u (y P) → False := fun h =>
        not_three_missing_in_chain hc huw huP hwP (Or.inl hua) (Or.inr hwb) hyP hR h
      exact ⟨fun h => three (h ▸ hreach l hl).symm,
        fun h => three (hR.trans (h ▸ hreach l hl).symm)⟩
  intro v hv hC
  obtain ⟨h1, h2⟩ := key v hC
  refine ⟨fun h => h1 ?_, fun h => h2 ?_⟩
  · by_contra hne
    exact S.el v hv u hu hne a h hua
  · by_contra hne
    exact S.el v hv w' hw hne b h hwb

end GoldbergSeymour

-- Source module GoldbergSeymour.HierA
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The induction of Jing's Statement A

Jing chooses a counterexample with (i) the path number minimum and (ii) the length minimum
subject to (i). Here:

* `PathTop ends y f j P`: the top of the tree from `y j` on is a path
  (`f l` joins `y l` and `y (l - 1)` for `j < l ≤ P`); `PathTop ends y f P P` always holds, so
  every tree has a path number.
* `AStep … q j d`: hierarchies with `q` levels, top of length `d`, whose top is a path from `j`
  (`pb q ≤ j`), over a base colouring with an elementary base level, are elementary.
* `stmtA_of_steps`: the lexicographic induction (path number, length) gives Statement A.
* `AIH.prefix`: the induction hypothesis gives elementarity of every proper prefix of the top,
  for every base colouring (the hypothesis `hIH` of `claim56_top`, and Jing's (5.0)).
* `AIH.state`: hence a non-elementary tree yields a state (`AState`) with a colour missing at
  the last vertex and at an earlier one.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι}

/-- The top of the tree from `y j` on is a path. -/
def PathTop (ends : ι → V × V) (y : ℕ → V) (f : ℕ → ι) (j P : ℕ) : Prop :=
  ∀ l, j < l → l ≤ P → Joins ends (f l) (y l) (y (l - 1))

theorem PathTop.self (ends : ι → V × V) (y : ℕ → V) (f : ℕ → ι) (P : ℕ) :
    PathTop ends y f P P := fun l h1 h2 => absurd h2 (by omega)

theorem PathTop.mono {y : ℕ → V} {f : ℕ → ι} {j P P' : ℕ} (h : PathTop ends y f j P)
    (hP : P' ≤ P) : PathTop ends y f j P' := fun l h1 h2 => h l h1 (h2.trans hP)

/-- **One step of Statement A**: hierarchies with `q` levels, top of length `d` that is a path
from `j`, over levels `L m` (`m ≤ M`), are elementary. -/
def AStep (ends : ι → V × V) (s : Finset ι) (e : ι) (k n M q j d : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (α₀ γ : Fin k) (δ : ℕ → Fin k) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ)
    (y : ℕ → V) (f : ℕ → ι) (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k)) (P : ℕ), m ≤ M →
    Base ends s c e α₀ γ δ n L w m → Elementary ends s c (L m) →
    IsHier ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q P →
    FirstE c (δ n) (w m) y f P → P = pb q + d → pb q ≤ j → j ≤ P →
    PathTop ends y f j P → Elementary ends s c (TV (L m) y P)

/-- The induction hypothesis of the lexicographic induction at `(j, d)`. -/
def AIH (ends : ι → V × V) (s : Finset ι) (e : ι) (k n M q j d : ℕ) : Prop :=
  (∀ j' < j, ∀ d', AStep ends s e k n M q j' d') ∧ ∀ d' < d, AStep ends s e k n M q j d'

/-- **The lexicographic induction gives Statement A** (for base colourings with an elementary
base level). -/
theorem stmtA_of_steps {n M q : ℕ}
    (hstep : ∀ j d, AIH ends s e k n M q j d → AStep ends s e k n M q j d) :
    ∀ (c : ι → Fin k) (α₀ γ : Fin k) (δ : ℕ → Fin k) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ)
      (y : ℕ → V) (f : ℕ → ι) (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k)) (P : ℕ), m ≤ M →
      Base ends s c e α₀ γ δ n L w m → Elementary ends s c (L m) →
      IsHier ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q P →
      FirstE c (δ n) (w m) y f P → Elementary ends s c (TV (L m) y P) := by
  have hall : ∀ j d, AStep ends s e k n M q j d := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ihj =>
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ihd => exact hstep j d ⟨fun j' hj' d' => ihj j' hj' d', fun d' hd' => ihd d' hd'⟩
  intro c α₀ γ δ L w m y f pb Γ P hmM hB helB H hF
  have hle := H.top.le
  exact hall P (P - pb q) c α₀ γ δ L w m y f pb Γ P hmM hB helB H hF (by omega) hle le_rfl
    (PathTop.self ends y f P)

variable {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

omit [Fintype ι] in
/-- An initial segment of a hierarchy is a hierarchy. -/
theorem IsHier.take {Dn : Finset (Fin k)} {B : Finset V}
    (H : IsHier ends s c α₀ γ Dn B y f pb Γ q P) {t : ℕ} (ht : pb q ≤ t) (htP : t ≤ P) :
    IsHier ends s c α₀ γ Dn B y f pb Γ q t :=
  ⟨H.low, H.top.take ht htP, H.fresh⟩

/-- **The induction hypothesis on prefixes**: every proper prefix of the top is elementary, for
every base colouring. -/
theorem AIH.prefix {M j d : ℕ} (hIH : AIH ends s e k n M q j d) (hmM : m ≤ M)
    (hP : P = pb q + d) (hj : pb q ≤ j) (hjP : j ≤ P) (hpath : PathTop ends y f j P)
    (c' : ι → Fin k) (t : ℕ) (ht : pb q ≤ t) (htP : t < P)
    (hB : Base ends s c' e α₀ γ δ n L w m) (helB : Elementary ends s c' (L m))
    (H : IsHier ends s c' α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q t)
    (hF : FirstE c' (δ n) (w m) y f t) : Elementary ends s c' (TV (L m) y t) := by
  by_cases hjt : j ≤ t
  · exact hIH.2 (t - pb q) (by omega) c' α₀ γ δ L w m y f pb Γ t hmM hB helB H hF (by omega)
      hj hjt (hpath.mono htP.le)
  · exact hIH.1 t (by omega) (t - pb q) c' α₀ γ δ L w m y f pb Γ t hmM hB helB H hF (by omega)
      ht le_rfl (PathTop.self ends y f t)

/-- **From a non-elementary tree to a state** (Jing's (5.0) and the colour `α` of the proof). -/
theorem AIH.state {M j d : ℕ} (hIH : AIH ends s e k n M q j d) (hmM : m ≤ M)
    (hB : Base ends s c e α₀ γ δ n L w m) (helB : Elementary ends s c (L m))
    (H : IsHier ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q P)
    (hF : FirstE c (δ n) (w m) y f P) (hP : P = pb q + d) (hj : pb q ≤ j) (hjP : j ≤ P)
    (hpath : PathTop ends y f j P) (hlt : pb q < P)
    (hnot : ¬ Elementary ends s c (TV (L m) y P)) :
    AState ends s e n c α₀ γ δ L w m y f pb Γ q P ∧
      ∃ α, ∃ v ∈ TV (L m) y (P - 1), Misses ends s c v α ∧ Misses ends s c (y P) α := by
  have hel : Elementary ends s c (TV (L m) y (P - 1)) :=
    hIH.prefix hmM hP hj hjP hpath c (P - 1) (by omega) (by omega) hB helB
      (H.take (by omega) (by omega)) (fun h1 => hF (by omega))
  refine ⟨⟨hB, H, hF, hlt, hel⟩, ?_⟩
  -- two distinct vertices of `TV P` with a common missing colour; one of them is `y P`
  unfold Elementary at hnot
  push Not at hnot
  obtain ⟨x, hx, z, hz, hxz, α, hxα, hzα⟩ := hnot
  have hTV : TV (L m) y P = insert (y P) (TV (L m) y (P - 1)) := by
    obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
    rw [TV_succ, Nat.add_sub_cancel]
  rw [hTV] at hx hz
  rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hz with rfl | hz'
  · exact absurd rfl hxz
  · exact ⟨α, z, hz', hzα, hxα⟩
  · exact ⟨α, x, hx', hxα, hzα⟩
  · exact absurd hzα (hel x hx' z hz' hxz α hxα)

end GoldbergSeymour

-- Source module GoldbergSeymour.HierClaim58
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's Claim 5.8: the common colour may be assumed different from `α₀`

`AState.claim58`: if `α₀` is missing at the last vertex `y P`, the Kempe change on the
`γ`/`α₀`-chain of `y P` (`γ` the reserved colour, missing at the first end `x_e` of `e`) gives a
state with the same tree and the same missing colours before `y P`, in which `γ` is missing at
`y P` and at `x_e`.

The chain of `y P` avoids `U_q`: `x_e` and the vertex of the base missing `α₀` are the two ends of
one chain (Claim 5.6), so `y P` is not on it, and the `γ`/`α₀`-exits of `U_q` have one end
(Claim 5.3 (b)).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

set_option maxHeartbeats 2000000 in
/-- **Jing's Claim 5.8.** -/
theorem AState.claim58 (G : GSCtx ends s e k n) {M : ℕ} (hI : ∀ j ≤ q, StmtI ends s e k n M j)
    (hmM : m ≤ M) (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hyα : Misses ends s c (y P) α₀) :
    ∃ c' : ι → Fin k, AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) ∧
      Misses ends s c' (ends e).1 γ ∧ Misses ends s c' (y P) γ := by
  have hc := S.base.proper
  have hLow := S.hier.low
  have hlt := S.lt
  have hxeL : (ends e).1 ∈ L m :=
    S.base.stage_sub (endsSet_subset_stage n (by simp [endsSet]))
  have hxeγ := S.base.gmiss
  have hγα₀ := S.base.gne
  obtain ⟨z₀, hz₀, hz₀α⟩ := S.base.exαL
  have hUP : TV (L m) y (pb q) ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have hxeU : (ends e).1 ∈ TV (L m) y (pb q) := base_subset_TV _ hxeL
  have hz₀U : z₀ ∈ TV (L m) y (pb q) := base_subset_TV _ hz₀
  -- trivial case: `γ` is already missing at `y P`
  by_cases hyγ : Misses ends s c (y P) γ
  · exact ⟨c, S, fun _ _ _ => Iff.rfl, hxeγ, hyγ⟩
  have hγedge : ∃ i ∈ s, Incident ends i (y P) ∧ c i = γ := by
    unfold Misses at hyγ
    push Not at hyγ
    exact hyγ
  obtain ⟨i₀, hi₀, hIy, hci₀⟩ := hγedge
  obtain ⟨X, Xg, MX, hM1, hX, hX0, hXM⟩ :=
    exists_path_from hc G.hloop hγα₀ (Or.inr hyα) hi₀ hIy (Or.inl hci₀)
  have hX0' : MissAB ends s c γ α₀ (X 0) := by rw [hX0]; exact Or.inr hyα
  have hK : KempeClosed ends s c γ α₀ (pathSet X MX) := hX.kempeClosed hc hM1 hX0' hXM
  have hyX : y P ∈ pathSet X MX := mem_pathSet.mpr ⟨0, Nat.zero_le _, hX0⟩
  -- Claim 5.6: `x_e` and `z₀` are the ends of one chain
  have helU : Elementary ends s c (TV (L m) y (pb q)) := fun a ha b hb =>
    S.el a (hUP ha) b (hUP hb)
  have hFq : FirstE c (δ n) (w m) y f (pb q) := fun h1 => S.first (by omega)
  have hR := claim56_low G hI hmM S.base hLow hFq helU hγα₀ hxeU hz₀U hxeγ hz₀α
    (fun j _ _ => base_subset_TV _ hxeL)
  have hm := chain_last_avoids S (hUP hxeU) (hUP hz₀U) hxeγ hz₀α hR hX hX0 (Or.inr hyα)
  -- the chain of `y P` avoids `U_q`
  have hclγ := hLow.closed_γ S.base.closed S.base.exγL (le_refl q)
  have huniq := hI q le_rfl c α₀ γ δ L w m y f pb Γ hmM S.base hLow hFq γ α₀ hγα₀
    ⟨_, hxeU, hxeγ⟩ hclγ
  have hyU : y P ∉ TV (L m) y (pb q) := fun h =>
    S.hier.new_all (by omega) le_rfl (TV_mono (by omega) h)
  have hnr : ¬ (kempeGraph ends s c γ α₀).Reachable (y P) (ends e).1 := fun hr =>
    (hm _ (hUP hxeU) (KempeClosed.mem_of_reachable hK hyX hr)).1 hxeγ
  have havoid := chain_avoids_of_uniq hc G.hloop helU hγα₀ hxeU hxeγ huniq hyU (Or.inr hyα) hnr
  have hdisj : ∀ l ≤ MX, X l ∉ TV (L m) y (pb q) := fun l hl h =>
    havoid _ h (by have := hX.reachable l hl; rwa [hX0] at this)
  -- the Kempe change
  obtain ⟨Sπ, hm'⟩ := S.swap_out G hγα₀ hX hM1 hX0' hXM hm (i₀ := pb q) le_rfl
    (fun _ => ⟨_, hxeU, hxeγ⟩) (fun _ => ⟨z₀, hz₀U, hz₀α⟩) (fun i h1 h2 => absurd h2 (by omega))
    (fun _ x hx d hd hxΓ => by
      obtain ⟨h1, h2, -⟩ := S.hier.top.gsub d hd x hxΓ
      rcases hx with rfl | rfl
      · exact absurd rfl h2
      · exact absurd rfl h1)
    le_rfl (Or.inl rfl) hγα₀ ⟨_, hxeU, hxeγ⟩ hdisj (fun j h1 h2 => absurd h2 (by omega))
    (fun i h1 h2 => absurd h2 (by omega))
  refine ⟨_, Sπ, hm', (hm' _ (hUP hxeU) γ).mpr hxeγ, ?_⟩
  have h2 := misses_kempeSwap_of_mem_iff hK hyX γ
  rw [Equiv.swap_apply_left] at h2
  exact h2.mpr hyα

end GoldbergSeymour

-- Source module GoldbergSeymour.HierSwapLast
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's recolouring `π = φ / P_{y_p}(a, b)` (the step used throughout Statement A)

In a state with `a` missing at the last vertex `y P`, `u` (before `y P`) missing `a`, and `w'`
(before `y P`) missing `b`, where `u` and `w'` are the ends of one `a`/`b`-chain (Claim 5.6), the
Kempe change on the `a`/`b`-chain of `y P` gives a state with the same tree and the same missing
colours before `y P`, in which `b` is missing at `y P`:

* `AState.swap_last_out` (Claim 5.7 (i)): `a ≠ α₀` is missing at `u ∈ U_r` and closed for `U_r`;
  the chain avoids `U_r` by exit uniqueness for `U_r`;
* `AState.swap_last_through` (Claim 5.7 (ii)): `a`, `b` are neither missing in `U_q` nor
  connecting colours.

The tree edges that must keep their colours are given by `hun` / `hunlow`: such an edge is not
coloured `a` or `b`, or (for `swap_last_out`) it has an end in `U_r`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

omit [DecidableEq V] [Fintype V] [Fintype ι] in
/-- The `a`/`b`-graph is the `b`/`a`-graph. -/
theorem kempeGraph_comm (c : ι → Fin k) (a b : Fin k) :
    kempeGraph ends s c a b = kempeGraph ends s c b a := by
  ext u v
  constructor <;> rintro ⟨h1, i, hi, hc, h2⟩ <;> exact ⟨h1, i, hi, hc.symm, h2⟩

/-- The chain of the last vertex as a chain path, when it misses `a` but not `b`. -/
theorem AState.last_chain (G : GSCtx ends s e k n)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {a b : Fin k} (hab : a ≠ b)
    (hya : Misses ends s c (y P) a) (hyb : ¬ Misses ends s c (y P) b) :
    ∃ (X : ℕ → V) (Xg : ℕ → ι) (MX : ℕ), 1 ≤ MX ∧ IsChainPath ends s c a b X Xg MX ∧
      X 0 = y P ∧ MissAB ends s c a b (X 0) ∧ MissAB ends s c a b (X MX) := by
  have hbedge : ∃ i ∈ s, Incident ends i (y P) ∧ c i = b := by
    unfold Misses at hyb
    push Not at hyb
    exact hyb
  obtain ⟨i₀, hi₀, hIy, hci₀⟩ := hbedge
  obtain ⟨X, Xg, MX, hM1, hX, hX0, hXM⟩ :=
    exists_path_from S.base.proper G.hloop hab (Or.inl hya) hi₀ hIy (Or.inr hci₀)
  exact ⟨X, Xg, MX, hM1, hX, hX0, by rw [hX0]; exact Or.inl hya, hXM⟩

/-- An edge with an end off a union of chains, or with a colour other than the two, keeps its
colour under the Kempe change. -/
theorem kempeSwap_keep {a b : Fin k} {C : Set V} (hK : KempeClosed ends s c a b C) {i : ι}
    (hi : i ∈ s) (h : (c i ≠ a ∧ c i ≠ b) ∨ ∃ v, v ∉ C ∧ Incident ends i v) :
    kempeSwap ends c a b C i = c i := by
  rcases h with ⟨h1, h2⟩ | ⟨v, hv, hI⟩
  · exact kempeSwap_eq_of_ne h1 h2
  · by_contra hne
    obtain ⟨hcol, -, hC1⟩ := kempeSwap_ne_cases hne
    exact hv ((hK.mem_of_incident hi hcol hI).mpr hC1)

omit [Fintype ι] in
/-- A Kempe change only exchanges the two colours. -/
theorem kempeSwap_stay {a b : Fin k} {C : Set V} :
    ∀ i, kempeSwap ends c a b C i = c i ∨ ((c i = a ∨ c i = b) ∧
      (kempeSwap ends c a b C i = a ∨ kempeSwap ends c a b C i = b)) := by
  intro i
  by_cases h : kempeSwap ends c a b C i = c i
  · exact Or.inl h
  · obtain ⟨h1, h2, -⟩ := kempeSwap_ne_cases h
    exact Or.inr ⟨h1, h2⟩

set_option maxHeartbeats 4000000 in
/-- **`π = φ / P_{y_p}(a, b)` avoiding the level `U_r`** (Claim 5.7 (i)). -/
theorem AState.swap_last_out (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {a b : Fin k} (hab : a ≠ b)
    (hya : Misses ends s c (y P) a) {u w' : V} (hu : u ∈ TV (L m) y (P - 1))
    (hw : w' ∈ TV (L m) y (P - 1)) (hua : Misses ends s c u a) (hwb : Misses ends s c w' b)
    (hR : (kempeGraph ends s c a b).Reachable u w') {r : ℕ} (hr : r ≤ q) (ha0 : a ≠ α₀)
    (huUr : u ∈ TV (L m) y (pb r))
    (hcla : ∀ g ∈ s, IsBoundary ends (TV (L m) y (pb r)) g → c g ≠ a)
    (hres : ∀ j, r ≤ j → j < q → ∀ z, (z = a ∨ z = b) →
      (∃ v ∈ TV (L m) y (pb (j + 1)), Misses ends s c v z) →
      GamOf ends s c ((range (n + 1)).image δ) (Γ j) (TV (L m) y (pb (j + 1))) z)
    (hunlow : ∀ i, pb r < i → i ≤ pb q →
      (c (f i) ≠ a ∧ c (f i) ≠ b) ∨ ∃ v ∈ TV (L m) y (pb r), Incident ends (f i) v)
    {i₀ : ℕ} (hi₀ : pb q ≤ i₀) (hi₀P : i₀ ≤ P)
    (hu₀ : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u a)
    (hw₀ : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u b)
    (hun : ∀ i, pb q < i → i ≤ i₀ →
      (c (f i) ≠ a ∧ c (f i) ≠ b) ∨ ∃ v ∈ TV (L m) y (pb r), Incident ends (f i) v)
    (hΓ : i₀ < P → ∀ x, (x = a ∨ x = b) → ∀ d,
      Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → x ∈ Γ q d →
      ∃ v ∈ TV (L m) y i₀, Misses ends s c v d) :
    ∃ c' : ι → Fin k, AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) ∧
      Misses ends s c' (y P) b ∧ (∀ i, c i ≠ a → c i ≠ b → c' i = c i) ∧
      (∀ i ∈ s, ∀ v ∈ TV (L m) y (pb r), Incident ends i v → c' i = c i) ∧
      (∀ i, c' i = c i ∨ ((c i = a ∨ c i = b) ∧ (c' i = a ∨ c' i = b))) := by
  by_cases hyb : Misses ends s c (y P) b
  · exact ⟨c, S, fun _ _ _ => Iff.rfl, hyb, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun _ => Or.inl rfl⟩
  have hc := S.base.proper
  have hLow := S.hier.low
  obtain ⟨X, Xg, MX, hM1, hX, hX0, hX0', hXM⟩ := S.last_chain G hab hya hyb
  have hK : KempeClosed ends s c a b (pathSet X MX) := hX.kempeClosed hc hM1 hX0' hXM
  have hyX : y P ∈ pathSet X MX := mem_pathSet.mpr ⟨0, Nat.zero_le _, hX0⟩
  have hm := chain_last_avoids S hu hw hua hwb hR hX hX0 (Or.inl hya)
  -- the chain avoids `U_r`
  have hUrP : TV (L m) y (pb r) ⊆ TV (L m) y (P - 1) :=
    TV_mono (by have := hLow.pb_mono hr le_rfl; have := S.lt; omega)
  have helr : Elementary ends s c (TV (L m) y (pb r)) := fun x hx z hz =>
    S.el x (hUrP hx) z (hUrP hz)
  have hFr : FirstE c (δ n) (w m) y f (pb r) := fun h1 =>
    S.first (by have := hLow.pb_mono hr le_rfl; have := S.lt; omega)
  have huniq := hI r hr c α₀ γ δ L w m y f pb Γ hmM S.base (hLow.mono hr) hFr a b ha0
    ⟨u, huUr, hua⟩ hcla
  have hyUr : y P ∉ TV (L m) y (pb r) := fun h =>
    S.hier.new_all (by have := S.lt; omega) le_rfl (hUrP h)
  have hnr : ¬ (kempeGraph ends s c a b).Reachable (y P) u := fun hr' =>
    (hm u hu (KempeClosed.mem_of_reachable hK hyX hr')).1 hua
  have havoid := chain_avoids_of_uniq hc G.hloop helr hab huUr hua huniq hyUr (Or.inl hya) hnr
  have hdisj : ∀ l ≤ MX, X l ∉ TV (L m) y (pb r) := fun l hl h =>
    havoid _ h (by have := hX.reachable l hl; rwa [hX0] at this)
  have hdisj' : ∀ v ∈ TV (L m) y (pb r), v ∉ pathSet X MX := by
    rintro v hv ⟨l, hl, rfl⟩
    exact hdisj l hl hv
  have hkeep : ∀ i, 1 ≤ i → i ≤ P → ((c (f i) ≠ a ∧ c (f i) ≠ b) ∨
      ∃ v ∈ TV (L m) y (pb r), Incident ends (f i) v) →
      kempeSwap ends c a b (pathSet X MX) (f i) = c (f i) := by
    intro i h1 hi h
    refine kempeSwap_keep hK (S.hier.joins_all h1 hi).1 ?_
    rcases h with h | ⟨v, hv, hI'⟩
    · exact Or.inl h
    · exact Or.inr ⟨v, hdisj' v hv, hI'⟩
  obtain ⟨Sπ, hm'⟩ := S.swap_out G hab hX hM1 hX0' hXM hm hi₀ hu₀ hw₀
    (fun i h1 h2 => hkeep i (by omega) (by have := S.lt; omega) (hun i h1 h2)) hΓ hr
    (Or.inl rfl) ha0 ⟨u, huUr, hua⟩ hdisj hres
    (fun i h1 h2 => hkeep i (by omega) (by have := S.lt; omega) (hunlow i h1 h2))
  refine ⟨_, Sπ, hm', ?_, fun i h1 h2 => kempeSwap_eq_of_ne h1 h2,
    fun i hi v hv hIv => kempeSwap_keep hK hi (Or.inr ⟨v, hdisj' v hv, hIv⟩),
    kempeSwap_stay⟩
  have h2 := misses_kempeSwap_of_mem_iff hK hyX b
  rw [Equiv.swap_apply_right] at h2
  exact h2.mpr hya

set_option maxHeartbeats 4000000 in
/-- **`π = φ / P_{y_p}(a, b)` avoiding the level `U_r`, closed for `b`** (Claim 5.7 (i) with the
roles of the colours exchanged: `b ≠ α₀` is missing at `w' ∈ U_r` and closed for `U_r`). -/
theorem AState.swap_last_outb (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {a b : Fin k} (hab : a ≠ b)
    (hya : Misses ends s c (y P) a) {u w' : V} (hu : u ∈ TV (L m) y (P - 1))
    (hw : w' ∈ TV (L m) y (P - 1)) (hua : Misses ends s c u a) (hwb : Misses ends s c w' b)
    (hR : (kempeGraph ends s c a b).Reachable u w') {r : ℕ} (hr : r ≤ q) (hb0 : b ≠ α₀)
    (hwUr : w' ∈ TV (L m) y (pb r))
    (hclb : ∀ g ∈ s, IsBoundary ends (TV (L m) y (pb r)) g → c g ≠ b)
    (hres : ∀ j, r ≤ j → j < q → ∀ z, (z = a ∨ z = b) →
      (∃ v ∈ TV (L m) y (pb (j + 1)), Misses ends s c v z) →
      GamOf ends s c ((range (n + 1)).image δ) (Γ j) (TV (L m) y (pb (j + 1))) z)
    (hunlow : ∀ i, pb r < i → i ≤ pb q →
      (c (f i) ≠ a ∧ c (f i) ≠ b) ∨ ∃ v ∈ TV (L m) y (pb r), Incident ends (f i) v)
    {i₀ : ℕ} (hi₀ : pb q ≤ i₀) (hi₀P : i₀ ≤ P)
    (hu₀ : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u a)
    (hw₀ : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u b)
    (hun : ∀ i, pb q < i → i ≤ i₀ →
      (c (f i) ≠ a ∧ c (f i) ≠ b) ∨ ∃ v ∈ TV (L m) y (pb r), Incident ends (f i) v)
    (hΓ : i₀ < P → ∀ x, (x = a ∨ x = b) → ∀ d,
      Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → x ∈ Γ q d →
      ∃ v ∈ TV (L m) y i₀, Misses ends s c v d) :
    ∃ c' : ι → Fin k, AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) ∧
      Misses ends s c' (y P) b ∧ (∀ i, c i ≠ a → c i ≠ b → c' i = c i) ∧
      (∀ i ∈ s, ∀ v ∈ TV (L m) y (pb r), Incident ends i v → c' i = c i) ∧
      (∀ i, c' i = c i ∨ ((c i = a ∨ c i = b) ∧ (c' i = a ∨ c' i = b))) := by
  by_cases hyb : Misses ends s c (y P) b
  · exact ⟨c, S, fun _ _ _ => Iff.rfl, hyb, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun _ => Or.inl rfl⟩
  have hc := S.base.proper
  have hLow := S.hier.low
  obtain ⟨X, Xg, MX, hM1, hX, hX0, hX0', hXM⟩ := S.last_chain G hab hya hyb
  have hK : KempeClosed ends s c a b (pathSet X MX) := hX.kempeClosed hc hM1 hX0' hXM
  have hyX : y P ∈ pathSet X MX := mem_pathSet.mpr ⟨0, Nat.zero_le _, hX0⟩
  have hm := chain_last_avoids S hu hw hua hwb hR hX hX0 (Or.inl hya)
  have hUrP : TV (L m) y (pb r) ⊆ TV (L m) y (P - 1) :=
    TV_mono (by have := hLow.pb_mono hr le_rfl; have := S.lt; omega)
  have helr : Elementary ends s c (TV (L m) y (pb r)) := fun x hx z hz =>
    S.el x (hUrP hx) z (hUrP hz)
  have hFr : FirstE c (δ n) (w m) y f (pb r) := fun h1 =>
    S.first (by have := hLow.pb_mono hr le_rfl; have := S.lt; omega)
  have huniq := hI r hr c α₀ γ δ L w m y f pb Γ hmM S.base (hLow.mono hr) hFr b a hb0
    ⟨w', hwUr, hwb⟩ hclb
  have hyUr : y P ∉ TV (L m) y (pb r) := fun h =>
    S.hier.new_all (by have := S.lt; omega) le_rfl (hUrP h)
  have hnr : ¬ (kempeGraph ends s c b a).Reachable (y P) w' := fun hr' => by
    rw [← kempeGraph_comm] at hr'
    exact (hm w' hw (KempeClosed.mem_of_reachable hK hyX hr')).2 hwb
  have havoid := chain_avoids_of_uniq hc G.hloop helr hab.symm hwUr hwb huniq hyUr
    (Or.inr hya) hnr
  have hdisj : ∀ l ≤ MX, X l ∉ TV (L m) y (pb r) := fun l hl h => by
    apply havoid _ h
    rw [← kempeGraph_comm]
    have := hX.reachable l hl
    rwa [hX0] at this
  have hdisj' : ∀ v ∈ TV (L m) y (pb r), v ∉ pathSet X MX := by
    rintro v hv ⟨l, hl, rfl⟩
    exact hdisj l hl hv
  have hkeep : ∀ i, 1 ≤ i → i ≤ P → ((c (f i) ≠ a ∧ c (f i) ≠ b) ∨
      ∃ v ∈ TV (L m) y (pb r), Incident ends (f i) v) →
      kempeSwap ends c a b (pathSet X MX) (f i) = c (f i) := by
    intro i h1 hi h
    refine kempeSwap_keep hK (S.hier.joins_all h1 hi).1 ?_
    rcases h with h | ⟨v, hv, hI'⟩
    · exact Or.inl h
    · exact Or.inr ⟨v, hdisj' v hv, hI'⟩
  obtain ⟨Sπ, hm'⟩ := S.swap_out G hab hX hM1 hX0' hXM hm hi₀ hu₀ hw₀
    (fun i h1 h2 => hkeep i (by omega) (by have := S.lt; omega) (hun i h1 h2)) hΓ hr
    (Or.inr rfl) hb0 ⟨w', hwUr, hwb⟩ hdisj hres
    (fun i h1 h2 => hkeep i (by omega) (by have := S.lt; omega) (hunlow i h1 h2))
  refine ⟨_, Sπ, hm', ?_, fun i h1 h2 => kempeSwap_eq_of_ne h1 h2,
    fun i hi v hv hIv => kempeSwap_keep hK hi (Or.inr ⟨v, hdisj' v hv, hIv⟩),
    kempeSwap_stay⟩
  have h2 := misses_kempeSwap_of_mem_iff hK hyX b
  rw [Equiv.swap_apply_right] at h2
  exact h2.mpr hya

set_option maxHeartbeats 4000000 in
/-- **`π = φ / P_{y_p}(a, b)` for two colours foreign to `U_q`** (Claim 5.7 (ii)). -/
theorem AState.swap_last_through (G : GSCtx ends s e k n)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {a b : Fin k} (hab : a ≠ b)
    (hya : Misses ends s c (y P) a) {u w' : V} (hu : u ∈ TV (L m) y (P - 1))
    (hw : w' ∈ TV (L m) y (P - 1)) (hua : Misses ends s c u a) (hwb : Misses ends s c w' b)
    (hR : (kempeGraph ends s c a b).Reachable u w')
    (ha : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v a)
    (hb : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v b)
    (haD : ∀ i ≤ n, δ i ≠ a) (hbD : ∀ i ≤ n, δ i ≠ b)
    {i₀ : ℕ} (hi₀ : pb q ≤ i₀)
    (hu₀ : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u a)
    (hw₀ : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u b)
    (hun : ∀ i, pb q < i → i ≤ i₀ → c (f i) ≠ a ∧ c (f i) ≠ b)
    (hΓ : i₀ < P → ∀ x, (x = a ∨ x = b) → ∀ d,
      Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → x ∈ Γ q d →
      ∃ v ∈ TV (L m) y i₀, Misses ends s c v d) :
    ∃ c' : ι → Fin k, AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) ∧
      Misses ends s c' (y P) b ∧ (∀ i, c i ≠ a → c i ≠ b → c' i = c i) ∧
      (∀ i, c' i = c i ∨ ((c i = a ∨ c i = b) ∧ (c' i = a ∨ c' i = b))) := by
  by_cases hyb : Misses ends s c (y P) b
  · exact ⟨c, S, fun _ _ _ => Iff.rfl, hyb, fun _ _ _ => rfl, fun _ => Or.inl rfl⟩
  have hc := S.base.proper
  obtain ⟨X, Xg, MX, hM1, hX, hX0, hX0', hXM⟩ := S.last_chain G hab hya hyb
  have hK : KempeClosed ends s c a b (pathSet X MX) := hX.kempeClosed hc hM1 hX0' hXM
  have hyX : y P ∈ pathSet X MX := mem_pathSet.mpr ⟨0, Nat.zero_le _, hX0⟩
  have hm := chain_last_avoids S hu hw hua hwb hR hX hX0 (Or.inl hya)
  obtain ⟨Sπ, hm'⟩ := S.swap_through G hX hM1 hX0' hXM hm hi₀ hu₀ hw₀
    (fun i h1 h2 => kempeSwap_eq_of_ne (hun i h1 h2).1 (hun i h1 h2).2) hΓ ha hb haD hbD
  refine ⟨_, Sπ, hm', ?_, fun i h1 h2 => kempeSwap_eq_of_ne h1 h2, kempeSwap_stay⟩
  have h2 := misses_kempeSwap_of_mem_iff hK hyX b
  rw [Equiv.swap_apply_right] at h2
  exact h2.mpr hya

end GoldbergSeymour

-- Source module GoldbergSeymour.HierUpdate
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Recolouring one edge outside the base level (the end of Jing's Case 1)

`Base.update_edge`: let `g` join `a`, `b`, both outside `L m` and both missing `α ≠ α₀`. Then
recolouring `g` with `α` gives again a base colouring. Following Jing (claim (1) in Case 1):

* if neither `α` nor the old colour `θ = c g` is `α₀` or `δ n`, the `α₀`/`δ n`-edges do not change;
* if `α = δ n`, no `α₀`/`δ n`-ear of the stage passes through `a` (an inner vertex of an ear
  misses neither colour), so the ears keep their colours (`exitStart_of_earsIn`);
* if `θ ∈ {α₀, δ n}` and `α ∉ {α₀, δ n}`, an exit path under the new colouring is an
  `α₀`/`δ n`-path under the old one; if it does not end in an exit of the old colouring, the old
  maximal path through it returns to the stage through `g`, and the two halves of this ear are
  two exit paths with different ends `a`, `b` under the new colouring: impossible by exit
  uniqueness for the stage.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}

omit [Fintype V] [Fintype ι] in
/-- Recolouring an edge with a colour missing at both its ends keeps the colouring proper. -/
theorem ProperOn.update_of_misses (hc : ProperOn ends s c) {g : ι} {a b : V}
    (hJ : Joins ends g a b) {α : Fin k} (ha : Misses ends s c a α) (hb : Misses ends s c b α) :
    ProperOn ends s (Function.update c g α) := by
  have key : ∀ j ∈ s, j ≠ g → ∀ v, Incident ends g v → Incident ends j v → c j ≠ α := by
    intro j hj _ v hgv hjv
    rcases hJ.eq_or_eq_of_incident hgv with h | h
    · rw [h] at hjv; exact ha j hj hjv
    · rw [h] at hjv; exact hb j hj hjv
  intro i hi j hj hij ⟨v, hiv, hjv⟩
  by_cases hig : i = g
  · subst hig
    have hji : j ≠ i := fun h => hij h.symm
    rw [Function.update_self, Function.update_of_ne hji]
    exact fun h => key j hj hji v hiv hjv h.symm
  · by_cases hjg : j = g
    · subst hjg
      rw [Function.update_self, Function.update_of_ne hig]
      exact key i hi hig v hjv hiv
    · rw [Function.update_of_ne hig, Function.update_of_ne hjg]
      exact hc i hi j hj hij ⟨v, hiv, hjv⟩

omit [Fintype V] [Fintype ι] in
/-- After the recolouring, the ends of `g` miss its old colour. -/
theorem misses_update_self (hc : ProperOn ends s c) {g : ι} (hg : g ∈ s) {α : Fin k}
    (hgα : c g ≠ α) {x : V} (hx : Incident ends g x) :
    Misses ends s (Function.update c g α) x (c g) := by
  intro i hi hI
  by_cases hig : i = g
  · subst hig; rw [Function.update_self]; exact fun h => hgα h.symm
  · rw [Function.update_of_ne hig]; exact hc i hi g hg hig ⟨x, hI, hx⟩

set_option maxHeartbeats 8000000 in
/-- **Recolouring one edge outside the base level keeps the base colouring.** -/
theorem Base.update_edge (G : GSCtx ends s e k n) (hB : Base ends s c e α₀ γ δ n L w m)
    {g : ι} (hg : g ∈ s) {a b : V} (hJ : Joins ends g a b) (haL : a ∉ L m) (hbL : b ∉ L m)
    {α : Fin k} (ha : Misses ends s c a α) (hb : Misses ends s c b α) (hαα₀ : α ≠ α₀) :
    Base ends s (Function.update c g α) e α₀ γ δ n L w m := by
  have hc := hB.proper
  have hπ : ProperOn ends s (Function.update c g α) := ProperOn.update_of_misses hc hJ ha hb
  have hnotL : ∀ v ∈ L m, ¬ Incident ends g v := fun v hv hI => by
    rcases hJ.eq_or_eq_of_incident hI with h | h
    · exact haL (h ▸ hv)
    · exact hbL (h ▸ hv)
  have hAg : AgreeAt ends s c (Function.update c g α) (L m) := fun i _ v hv hI => by
    by_cases hig : i = g
    · subst hig; exact absurd hI (hnotL v hv)
    · exact (Function.update_of_ne hig α c).symm
  have hTL := hB.stage_sub
  have hAgT := hAg.mono hTL
  have hcgα : c g ≠ α := fun h => ha g hg hJ.incident_left h
  have hclT : Closed ends s c (stage ends s c e α₀ δ n) := stage_closed n
  have hclT' : Closed ends s (Function.update c g α) (stage ends s c e α₀ δ n) :=
    hAgT.closed_iff.mp hclT
  refine hB.of_wAgree G hπ (hAg.wAgree Set.univ) (fun _ _ _ _ => Set.mem_univ _)
    (fun _ _ => Set.mem_univ _) ?_
  intro y h M hE
  by_cases hαδ : α = δ n
  · -- the ears of the stage avoid `a`
    refine exitStart_of_earsIn hc G.hloop hπ hclT hclT' hB.exα hB.ne hAgT
      (Z := univ.erase a) ?_ ?_ y h M hE
    · intro i _ h1 h2 _
      by_cases hig : i = g
      · exfalso
        subst hig
        rcases hJ with ⟨e1, -⟩ | ⟨-, e2⟩
        · exact (mem_erase.mp h1).1 e1
        · exact (mem_erase.mp h2).1 e2
      · exact (Function.update_of_ne hig α c).symm
    · intro x g' M' hP _ h0 hM _ l hl
      refine mem_erase.mpr ⟨fun hxa => ?_, mem_univ _⟩
      rcases Nat.eq_zero_or_pos l with rfl | hpos
      · exact haL (hTL (by rw [← hxa]; exact h0))
      · rcases Nat.eq_or_lt_of_le hl with rfl | hlt
        · exact haL (hTL (by rw [← hxa]; exact hM))
        · exact hP.not_missAB hc hpos hlt (Or.inr (by rw [hxa, ← hαδ]; exact ha))
  by_cases hθ : c g = α₀ ∨ c g = δ n
  swap
  · -- the `α₀`/`δ n`-edges do not change
    push Not at hθ
    have hS : SameOn ends s (Function.update c g α) c α₀ (δ n) := by
      intro i _ hcol
      by_cases hig : i = g
      · exfalso
        subst hig
        rw [Function.update_self] at hcol
        rcases hcol with h' | h' | h' | h'
        · exact hαα₀ h'
        · exact hαδ h'
        · exact hθ.1 h'
        · exact hθ.2 h'
      · exact Function.update_of_ne hig α c
    exact ⟨y, h, M, hE.of_sameOn hS, rfl⟩
  -- `θ ∈ {α₀, δ n}`, `α ∉ {α₀, δ n}`
  have hstep : ∀ i, (Function.update c g α i = α₀ ∨ Function.update c g α i = δ n) →
      c i = Function.update c g α i := by
    intro i hcol
    by_cases hig : i = g
    · exfalso
      subst hig
      rw [Function.update_self] at hcol
      rcases hcol with h' | h'
      · exact hαα₀ h'
      · exact hαδ h'
    · exact (Function.update_of_ne hig α c).symm
  have hPc : IsChainPath ends s c α₀ (δ n) y h M :=
    hE.path.of_eq (fun l h1 h2 => (hstep _ (hE.path.col l h1 h2)).symm)
  by_cases hMc : MissAB ends s c α₀ (δ n) (y M)
  · exact ⟨y, h, M, ⟨hE.one_le, hPc, hE.start, hE.out, hMc⟩, rfl⟩
  -- `y M` is an end of `g`
  have hyM : Incident ends g (y M) := by
    by_contra hnI
    exact hMc (hE.last.imp (fun h' => (misses_update_iff hnI α₀).mp h')
      (fun h' => (misses_update_iff hnI _).mp h'))
  obtain ⟨p', hJp⟩ : ∃ p', Joins ends g (y M) p' := by
    rcases hJ.eq_or_eq_of_incident hyM with h' | h'
    · exact ⟨b, h' ▸ hJ⟩
    · exact ⟨a, h' ▸ hJ.symm⟩
  have hp'L : p' ∉ L m := by
    rcases hJ.eq_or_eq_of_incident hJp.incident_right with h' | h'
    · rw [h']; exact haL
    · rw [h']; exact hbL
  -- the old maximal path from `y 0` along the first edge
  obtain ⟨z₀, hz₀, hz₀α⟩ := hB.exα
  have hαX : ∀ i ∈ s, IsBoundary ends (stage ends s c e α₀ δ n) i → c i ≠ α₀ :=
    fun i hi hbd h' => hclT i hi hbd z₀ hz₀ (h' ▸ hz₀α)
  have hJ1 := hE.path.joins 1 le_rfl hE.one_le
  simp only [Nat.sub_self] at hJ1
  have hbd1 : IsBoundary ends (stage ends s c e α₀ δ n) (h 1) :=
    hJ1.symm.isBoundary hE.start (hE.out 1 le_rfl hE.one_le)
  have hz₀π : Misses ends s (Function.update c g α) z₀ α₀ := (hAgT.misses_iff hz₀ α₀).mp hz₀α
  have hcol1 : c (h 1) = δ n :=
    (hstep _ (Or.inr (hE.first_colour hclT' ⟨z₀, hz₀, hz₀π⟩))).trans
      (hE.first_colour hclT' ⟨z₀, hz₀, hz₀π⟩)
  obtain ⟨x, g', m', hX, hm'1, hx0, hg1, hcase⟩ :=
    exit_or_return hc G.hloop hB.ne hαX hE.start (hE.path.mem 1 le_rfl hE.one_le) hbd1
      hJ1.incident_right hcol1
  have agree := hPc.agree_of_first hc hX hx0.symm (fun _ _ => hg1.symm)
  rcases hcase with ⟨hxT, hxint⟩ | hEx
  swap
  · exact ⟨x, g', m', hEx, hx0⟩
  exfalso
  have hMm : M < m' := by
    by_contra hle
    push Not at hle
    have h' := (agree m' hle le_rfl).1
    exact hE.out m' hm'1 hle (by rw [h']; exact hxT)
  have hyxM := (agree M le_rfl hMm.le).1
  have hhM := (agree M le_rfl hMm.le).2 hE.one_le
  -- the next edge of the old path is `g`
  have hhMg : h M ≠ g := by
    intro heq
    have h' := hE.path.col M hE.one_le le_rfl
    rw [heq, Function.update_self] at h'
    rcases h' with h' | h'
    · exact hαα₀ h'
    · exact hαδ h'
  have hneθ : c (g' M) ≠ c g := by
    rw [← hhM]
    exact hc _ (hE.path.mem M hE.one_le le_rfl) g hg hhMg
      ⟨y M, (hE.path.joins M hE.one_le le_rfl).incident_left, hyM⟩
  have hne12 : c (g' M) ≠ c (g' (M + 1)) := hX.col_ne_succ hc hE.one_le (by omega)
  have hcolM1 : c (g' (M + 1)) = c g := by
    rcases hX.col (M + 1) (by omega) (by omega) with h1 | h1 <;>
      rcases hX.col M hE.one_le hMm.le with h2 | h2 <;> rcases hθ with h3 | h3 <;>
      first
        | exact h1.trans h3.symm
        | exact absurd (h2.trans h1.symm) hne12
        | exact absurd (h2.trans h3.symm) hneθ
  have hJM1 := hX.joins (M + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hJM1
  have hnext : g' (M + 1) = g := by
    by_contra hne
    exact hc _ (hX.mem (M + 1) (by omega) (by omega)) g hg hne
      ⟨y M, by rw [hyxM]; exact hJM1.incident_right, hyM⟩ hcolM1
  have hxM1 : x (M + 1) = p' := by
    rw [hnext, ← hyxM] at hJM1
    exact hJM1.symm.eq_right hJp
  -- the reversed tail of the ear is an exit path under the new colouring
  have hR := hX.reverse.mono (show m' - (M + 1) ≤ m' by omega)
  have hRne : ∀ l, 1 ≤ l → l ≤ m' - (M + 1) → g' (m' + 1 - l) ≠ g := by
    intro l h1 h2 heq
    have hJl := hX.joins (m' + 1 - l) (by omega) (by omega)
    rw [heq] at hJl
    have hI := hJl.incident_left
    rcases (hJp.eq_or_eq_of_incident hI) with h' | h'
    · rw [hyxM] at h'
      have := hX.inj _ (by omega) M (by omega) h'
      omega
    · rw [← hxM1] at h'
      have := hX.inj _ (by omega) (M + 1) (by omega) h'
      omega
  have hRπ := hR.of_eq (c' := Function.update c g α)
    (fun l h1 h2 => (Function.update_of_ne (hRne l h1 h2) α c).symm)
  have hR0 : x (m' - 0) ∈ stage ends s c e α₀ δ n := by rw [Nat.sub_zero]; exact hxT
  have hRend : x (m' - (m' - (M + 1))) = p' := by
    rw [show m' - (m' - (M + 1)) = M + 1 by omega]; exact hxM1
  have hp'T : p' ∉ stage ends s c e α₀ δ n := fun h' => hp'L (hTL h')
  have hp'miss : MissAB ends s (Function.update c g α) α₀ (δ n) p' := by
    have := misses_update_self hc hg hcgα hJp.incident_right
    rcases hθ with h' | h'
    · exact Or.inl (h' ▸ this)
    · exact Or.inr (h' ▸ this)
  obtain ⟨l₀, hl₀, -, -, hE₂⟩ := exists_exit_suffix hRπ hR0 (by rw [hRend]; exact hp'T)
    (by rw [hRend]; exact hp'miss)
  -- exit uniqueness for the stage under the new colouring
  have hstπ : stage ends s (Function.update c g α) e α₀ δ n = stage ends s c e α₀ δ n :=
    stage_eq_of_agree_adm hc G.hloop hB.adm (fun i hi => G.exitUniq hi.le) hAgT n le_rfl
  have hadmπ : Adm ends s e (Function.update c g α) α₀ n := hB.adm.of_agreeAt hAgT
  have heq := G.exitUniq le_rfl (Function.update c g α) α₀ δ hπ hadmπ α₀ (δ n)
    ⟨z₀, by rw [hstπ]; exact hz₀, hz₀π⟩ _ _ _ _ _ _ (by rw [hstπ]; exact hE)
    (by rw [hstπ]; exact hE₂)
  have hend : x (m' - (l₀ + (m' - (M + 1) - l₀))) = p' := by
    rw [show m' - (l₀ + (m' - (M + 1) - l₀)) = M + 1 by omega]; exact hxM1
  have heq' : y M = p' := heq.trans hend
  -- `g` would be a loop
  apply G.hloop g
  rcases hJp with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2, heq']
  · rw [e1, e2, heq']

end GoldbergSeymour

-- Source module GoldbergSeymour.HierCase1
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The end of Jing's Case 1

* `GClosed.congr`, `IsLow.congr`, `IsHier.congr`: a hierarchy only depends on the missing colours
  at its vertices before the last one, the colours of the edges at `U_q`, and the colours of its
  tree edges.
* `AState.case1_final`: if the last edge `f P` joins `y P` and `y (P - 1)`, both missing
  `α ≠ α₀`, recolour `f P` with `α`. The colouring is still a base colouring
  (`Base.update_edge`), the tree up to `y (P - 1)` keeps its hierarchy, and the old colour of
  `f P` is now missing at `y (P - 1)` and at an earlier vertex: the prefix is not elementary,
  contradicting the induction hypothesis.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c c' : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

omit [Fintype ι] in
theorem GClosed.congr {Dn : Finset (Fin k)} {G : Fin k → Finset (Fin k)} {X : Finset V}
    (h : GClosed ends s c Dn G X)
    (hm : ∀ v ∈ X, ∀ d, Misses ends s c' v d ↔ Misses ends s c v d)
    (he : ∀ i ∈ s, ∀ v ∈ X, Incident ends i v → c' i = c i) : GClosed ends s c' Dn G X := by
  intro g hg hb ⟨v, hv, hmv⟩
  have hcg : c' g = c g := by
    unfold IsBoundary at hb
    rcases hb with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact he g hg _ h1 (Or.inl rfl)
    · exact he g hg _ h2 (Or.inr rfl)
  rw [gamOf_congr hm, hcg]
  exact h g hg hb ⟨v, hv, by rw [← hcg]; exact (hm v hv _).mp hmv⟩

omit [Fintype ι] in
theorem IsLow.congr {Dn : Finset (Fin k)} {B : Finset V}
    (h : IsLow ends s c α₀ γ Dn B y f pb Γ q)
    (hm : ∀ v ∈ TV B y (pb q), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d)
    (he : ∀ i ∈ s, ∀ v ∈ TV B y (pb q), Incident ends i v → c' i = c i)
    (ht : ∀ i, 1 ≤ i → i ≤ pb q → c' (f i) = c (f i)) :
    IsLow ends s c' α₀ γ Dn B y f pb Γ q := by
  have hpb : ∀ j ≤ q, TV B y (pb j) ⊆ TV B y (pb q) := fun j hj => TV_mono (h.pb_mono hj le_rfl)
  refine ⟨h.zero, h.lt, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have hle : pb (j + 1) ≤ pb q := h.pb_mono (i := j + 1) (j := q) (by omega) le_rfl
    exact (h.lvl j hj).congr (t := pb q) ((h.lt j hj).le.trans hle) (by omega) hm
      (fun i hai hib => ht i (by omega) (by omega))
  · exact (h.closed j hj).congr (fun v hv => hm v (hpb (j + 1) (by omega) hv))
      (fun i hi v hv => he i hi v (hpb (j + 1) (by omega) hv))
  · exact (h.fresh j hj).congr (TV_mono (h.lt j (by omega)).le)
      (fun v hv => hm v (hpb (j + 1) (by omega) hv))

omit [Fintype ι] in
/-- **A hierarchy under a change of colouring away from it.** -/
theorem IsHier.congr {Dn : Finset (Fin k)} {B : Finset V}
    (H : IsHier ends s c α₀ γ Dn B y f pb Γ q P) (hlt : pb q < P)
    (hm : ∀ v ∈ TV B y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d)
    (he : ∀ i ∈ s, ∀ v ∈ TV B y (pb q), Incident ends i v → c' i = c i)
    (ht : ∀ i, 1 ≤ i → i ≤ P → c' (f i) = c (f i)) :
    IsHier ends s c' α₀ γ Dn B y f pb Γ q P := by
  have hUq : TV B y (pb q) ⊆ TV B y (P - 1) := TV_mono (by omega)
  refine ⟨H.low.congr (fun v hv => hm v (hUq hv)) he (fun i h1 h2 => ht i h1 (by omega)),
    H.top.congr (t := P - 1) (by omega) (by omega) hm (fun i h1 h2 => ht i (by omega) h2),
    fun j hj => ?_⟩
  have hpj : pb j ≤ pb q := H.low.pb_mono (i := j) (j := q) (by omega) le_rfl
  have h1 : pb (j + 1) = pb q := by rw [hj]
  exact (H.fresh j hj).congr (TV_mono (by rw [h1]; exact hpj))
    (fun v hv d => hm v (hUq (h1 ▸ hv)) d)

set_option maxHeartbeats 4000000 in
/-- **The end of Jing's Case 1.** -/
theorem AState.case1_final (G : GSCtx ends s e k n) {M j d : ℕ}
    (hIH : AIH ends s e k n M q j d) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) (helB : Elementary ends s c (L m))
    (hP : P = pb q + d) (hj : pb q ≤ j) (hjP : j ≤ P) (hpath : PathTop ends y f j P)
    (h2 : pb q + 2 ≤ P) (hJ : Joins ends (f P) (y P) (y (P - 1))) {α : Fin k}
    (hαα₀ : α ≠ α₀) (hα1 : Misses ends s c (y (P - 1)) α) (hα2 : Misses ends s c (y P) α) :
    False := by
  have hc := S.base.proper
  have hfP : f P ∈ s := (S.hier.joins_all (by omega) le_rfl).1
  have hyP : y P ∉ TV (L m) y (P - 1) := S.hier.new_all (by omega) le_rfl
  have hyP1 : y (P - 1) ∉ TV (L m) y (P - 1 - 1) := S.hier.new_all (by omega) (by omega)
  have hyPL : y P ∉ L m := fun h => hyP (base_subset_TV _ h)
  have hyP1L : y (P - 1) ∉ L m := fun h => hyP1 (base_subset_TV _ h)
  have hθα : c (f P) ≠ α := fun h => hα2 (f P) hfP hJ.incident_left h
  have hBπ := S.base.update_edge G hfP hJ hyPL hyP1L hα2 hα1 hαα₀
  set π := Function.update c (f P) α with hπdef
  -- `f P` is not at the vertices before `y (P - 1)`
  have hnotI : ∀ v ∈ TV (L m) y (P - 1 - 1), ¬ Incident ends (f P) v := by
    intro v hv hI
    rcases hJ.eq_or_eq_of_incident hI with h | h
    · exact hyP (TV_mono (by omega) (h ▸ hv))
    · exact hyP1 (h ▸ hv)
  have hm : ∀ v ∈ TV (L m) y (P - 1 - 1), ∀ d, Misses ends s π v d ↔ Misses ends s c v d :=
    fun v hv d => misses_update_iff (hnotI v hv) d
  have hUq : TV (L m) y (pb q) ⊆ TV (L m) y (P - 1 - 1) := TV_mono (by omega)
  have he : ∀ i ∈ s, ∀ v ∈ TV (L m) y (pb q), Incident ends i v → π i = c i := by
    intro i _ v hv hI
    by_cases hig : i = f P
    · subst hig; exact absurd hI (hnotI v (hUq hv))
    · exact Function.update_of_ne hig α c
  have ht : ∀ i, 1 ≤ i → i ≤ P - 1 → π (f i) = c (f i) := by
    intro i h1 hi
    by_cases hig : f i = f P
    · exfalso
      obtain ⟨-, u, hu, hJi⟩ := S.hier.joins_all h1 (by omega)
      rw [hig] at hJi
      rcases hJi.eq_or_eq_of_incident hJ.incident_left with h' | h'
      · exact hyP (by rw [h']; exact mem_TV_self h1 hi)
      · exact hyP (by rw [h']; exact TV_mono (by omega) hu)
    · exact Function.update_of_ne hig α c
  -- the prefix under `π`
  have hH' : IsHier ends s π α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q (P - 1) :=
    (S.hier.take (by omega) (by omega)).congr (by omega) hm he ht
  have hF' : FirstE π (δ n) (w m) y f (P - 1) := fun h1 => by
    obtain ⟨hy1, hf1⟩ := S.first (by omega)
    exact ⟨hy1, (ht 1 le_rfl h1).trans hf1⟩
  have hLsub : L m ⊆ TV (L m) y (P - 1 - 1) := base_subset_TV _
  have helB' : Elementary ends s π (L m) := fun x hx z hz hxz d h1 h2 =>
    helB x hx z hz hxz d ((hm x (hLsub hx) d).mp h1) ((hm z (hLsub hz) d).mp h2)
  have hel := hIH.prefix hmM hP hj hjP hpath π (P - 1) (by omega) (by omega) hBπ helB' hH' hF'
  -- the old colour of `f P` is missing at `y (P - 1)` and earlier
  have hθ1 : Misses ends s π (y (P - 1)) (c (f P)) :=
    misses_update_self hc hfP hθα hJ.incident_right
  obtain ⟨v, hv, hvθ⟩ := S.hier.taa_all (by omega : 2 ≤ P) le_rfl
  have hvne : v ≠ y (P - 1) := fun h => (h ▸ hvθ) (f P) hfP hJ.incident_right rfl
  have hv' : v ∈ TV (L m) y (P - 1 - 1) := by
    have hTV : TV (L m) y (P - 1) = insert (y (P - 1)) (TV (L m) y (P - 1 - 1)) := by
      obtain ⟨P', hP'⟩ : ∃ P', P - 1 = P' + 1 := ⟨P - 2, by omega⟩
      rw [hP', TV_succ, Nat.add_sub_cancel]
    rw [hTV] at hv
    exact (mem_insert.mp hv).resolve_left hvne
  exact hel v (TV_mono (by omega) hv') (y (P - 1)) (mem_TV_self (by omega) le_rfl) hvne
    (c (f P)) ((hm v hv' _).mpr hvθ) hθ1

end GoldbergSeymour

-- Source module GoldbergSeymour.HierClaim510
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's Claim 5.10: the common colour may be assumed missing at a top vertex

* `IsLow.last_closed`: for a colour `a` missing at `u ∈ U_q`, the last level `U_r` for which `a`
  is closed contains `u`; above it `a` is reserved, hence unused on the tree edges.
* `AState.claim510`: in Case 1 (the last edge `f P` joins `y P` and `y (P - 1)`), if `α ≠ α₀`
  is missing at `y P` and at a vertex of `U_q`, then after a recolouring (same tree, same missing
  colours before `y P`) some colour `β ≠ α₀` is missing at `y P` and at a top vertex `y i`,
  `pb q < i < P`.

Jing's proof: (a) if `α` is not used on the top edges, swap `α` with a colour `β` missing at
`y (P - 1)`; (b1) if the first top edge coloured `α` is `f j` with `j ≥ pb q + 2`, swap `α` with
a colour missing at `y (j - 1)`; (b2) if it is the first top edge, swap `α` with the reserved
colour `γ` and return to (a) or (b1).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

omit [Fintype ι] in
/-- **The last level for which a colour is closed.** -/
theorem IsLow.last_closed {Dn : Finset (Fin k)} {B : Finset V}
    (hLow : IsLow ends s c α₀ γ Dn B y f pb Γ q) (hB : Closed ends s c B)
    (helU : Elementary ends s c (TV B y (pb q))) {a : Fin k} {u : V}
    (huU : u ∈ TV B y (pb q)) (hua : Misses ends s c u a) :
    ∃ r ≤ q, u ∈ TV B y (pb r) ∧ (∀ g ∈ s, IsBoundary ends (TV B y (pb r)) g → c g ≠ a) ∧
      (∀ j, r ≤ j → j < q → (∃ v ∈ TV B y (pb (j + 1)), Misses ends s c v a) →
        GamOf ends s c Dn (Γ j) (TV B y (pb (j + 1))) a) ∧
      ∀ i, pb r < i → i ≤ pb q → c (f i) ≠ a := by
  have hsub : ∀ j ≤ q, TV B y (pb j) ⊆ TV B y (pb q) := fun j hj =>
    TV_mono (hLow.pb_mono hj le_rfl)
  have hex : ∃ j, ∃ v ∈ TV B y (pb j), Misses ends s c v a := ⟨q, u, huU, hua⟩
  have hjq : Nat.find hex ≤ q := Nat.find_min' hex ⟨u, huU, hua⟩
  have hcl0 := hLow.closed_of_min hB hjq (Nat.find_spec hex)
    (fun r' hr' v' hv' hm' => Nat.find_min hex hr' ⟨v', hv', hm'⟩)
  set Pr : ℕ → Prop := fun r => (∃ v ∈ TV B y (pb r), Misses ends s c v a) ∧
    ∀ g ∈ s, IsBoundary ends (TV B y (pb r)) g → c g ≠ a with hPr
  have hPr0 : Pr (Nat.find hex) := ⟨Nat.find_spec hex, hcl0⟩
  set r := Nat.findGreatest Pr q with hr
  have hrq : r ≤ q := Nat.findGreatest_le q
  obtain ⟨⟨v, hv, hva⟩, hclr⟩ : Pr r := Nat.findGreatest_spec hjq hPr0
  have hvu : v = u := by
    by_contra hne
    exact helU v (hsub r hrq hv) u huU hne a hva hua
  have huUr : u ∈ TV B y (pb r) := hvu ▸ hv
  have hres : ∀ j, r ≤ j → j < q → (∃ v ∈ TV B y (pb (j + 1)), Misses ends s c v a) →
      GamOf ends s c Dn (Γ j) (TV B y (pb (j + 1))) a := by
    intro j hrj hjq' hmiss
    by_contra hnG
    exact Nat.findGreatest_is_greatest (show r < j + 1 by omega) (by omega)
      ⟨hmiss, hLow.closed_of_not_gamOf hjq' hmiss hnG⟩
  refine ⟨r, hrq, huUr, hclr, hres, fun i hir hiq hca => ?_⟩
  obtain ⟨j, hj, h2, h3⟩ := IsLow.exists_lvl (by omega : 1 ≤ i) q hLow hiq
  have hrj : r ≤ j := by
    by_contra hlt
    push Not at hlt
    have := hLow.pb_mono (i := j + 1) (j := r) (by omega) hrq
    omega
  have hUrj : TV B y (pb r) ⊆ TV B y (pb (j + 1)) :=
    TV_mono (hLow.pb_mono (i := r) (j := j + 1) (by omega) (by omega))
  obtain ⟨d, hd, hΓd⟩ := hres j hrj hj ⟨u, hUrj huUr, hua⟩
  have hlvl := hLow.lvl j hj
  obtain ⟨v', hv', hm'⟩ := hlvl.use i h2 h3 d (hd.mono (TV_mono (hLow.lt j hj).le))
    (by rw [hca]; exact hΓd)
  exact hd.2 v' (TV_mono (by omega) hv') hm'

/-- The first tree edge has an end in the base. -/
theorem AState.first_end (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) :
    ∃ v ∈ L m, Incident ends (f 1) v := by
  obtain ⟨-, u, hu, hJ⟩ := S.hier.joins_all le_rfl (by have := S.lt; omega)
  rw [Nat.sub_self, TV_zero] at hu
  exact ⟨u, hu, hJ.incident_right⟩

/-- A colour missing at a top vertex `y t` is missing nowhere before it. -/
theorem AState.only_at (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {t : ℕ}
    (ht : 1 ≤ t) (htP : t < P) {β : Fin k} (hβ : Misses ends s c (y t) β) :
    ∀ v ∈ TV (L m) y (t - 1), ¬ Misses ends s c v β := by
  intro v hv hm
  have hnew := S.hier.new_all ht htP.le
  exact S.el v (TV_mono (by omega) hv) (y t) (mem_TV_self ht (by omega))
    (fun h => hnew (h ▸ hv)) β hm hβ

/-- An edge `f i`, `2 ≤ i`, is not coloured by a colour missing only from `y t` on, if `i ≤ t`. -/
theorem AState.not_col_of_only (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {t : ℕ}
    (ht : 1 ≤ t) (htP : t < P) {β : Fin k} (hβ : Misses ends s c (y t) β) {i : ℕ}
    (h2 : 2 ≤ i) (hit : i ≤ t) : c (f i) ≠ β := by
  intro hcb
  obtain ⟨v, hv, hmv⟩ := S.hier.taa_all h2 (by omega)
  exact S.only_at ht htP hβ v (TV_mono (by omega) hv) (hcb ▸ hmv)

set_option maxHeartbeats 8000000 in
/-- **Claim 5.10, core**: cases (a) and (b1), when the first top edge is not coloured `α`. -/
theorem AState.claim510_core (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hIH : ∀ (c' : ι → Fin k) (t : ℕ), pb q < t → t < P →
      Base ends s c' e α₀ γ δ n L w m →
      IsHier ends s c' α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q t →
      FirstE c' (δ n) (w m) y f t → Elementary ends s c' (TV (L m) y t))
    (h2 : pb q + 2 ≤ P) (hJP : Joins ends (f P) (y P) (y (P - 1)))
    {α : Fin k} (hαα₀ : α ≠ α₀) {u : V} (huU : u ∈ TV (L m) y (pb q))
    (hua : Misses ends s c u α) (hyα : Misses ends s c (y P) α)
    (hf1 : c (f (pb q + 1)) ≠ α) :
    ∃ (c' : ι → Fin k) (β : Fin k) (i : ℕ), AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      β ≠ α₀ ∧ pb q < i ∧ i < P ∧ Misses ends s c' (y i) β ∧ Misses ends s c' (y P) β := by
  have hLow := S.hier.low
  have hUP : TV (L m) y (pb q) ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have helU : Elementary ends s c (TV (L m) y (pb q)) := fun x hx z hz =>
    S.el x (hUP hx) z (hUP hz)
  obtain ⟨r, hrq, huUr, hclr, hresa, hunla⟩ := hLow.last_closed S.base.closed helU huU hua
  obtain ⟨z₀, hz₀, hz₀α⟩ := S.base.exαL
  have hz₀P : z₀ ∈ TV (L m) y (P - 1) := hUP (base_subset_TV _ hz₀)
  obtain ⟨vb, hvb, hvbI⟩ := S.first_end
  have hvbUr : vb ∈ TV (L m) y (pb r) := base_subset_TV _ hvb
  have hfP : f P ∈ s := (S.hier.joins_all (by omega) le_rfl).1
  -- the common pattern: swap `α` with a colour `β` missing only at the top vertex `y t`
  have key : ∀ t, pb q < t → t < P → (∀ i, pb q < i → i ≤ t → c (f i) ≠ α) →
      ∀ β, Misses ends s c (y t) β → ∀ i₀, t ≤ i₀ → i₀ ≤ P →
      (∀ i, pb q < i → i ≤ i₀ → (c (f i) ≠ α ∧ c (f i) ≠ β) ∨ i = 1) →
      (i₀ < P → ∀ d, Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d →
        α ∈ Γ q d → ∃ v ∈ TV (L m) y i₀, Misses ends s c v d) →
      ∃ (c' : ι → Fin k) (β' : Fin k) (i : ℕ),
        AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧ β' ≠ α₀ ∧ pb q < i ∧ i < P ∧
        Misses ends s c' (y i) β' ∧ Misses ends s c' (y P) β' := by
    intro t ht htP hunt β hβ i₀ hti₀ hi₀P hun hΓα
    have hyt : y t ∈ TV (L m) y (P - 1) := mem_TV_self (by omega) (by omega)
    have honly := S.only_at (by omega) htP hβ
    have hβα₀ : β ≠ α₀ := fun h => honly z₀ (base_subset_TV _ hz₀)
      (h ▸ hz₀α)
    have hβα : β ≠ α := fun h => honly u (TV_mono (by omega) huU) (h ▸ hua)
    have hβU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v β := fun v hv =>
      honly v (TV_mono (by omega) hv)
    have hR := claim56_top G hI hmM S hIH (Ne.symm hβα) ht htP (TV_mono (by omega) huU) hua
      hβ hαα₀ (fun i h1 _ h2 => hunt i h1 h2) (fun h => absurd huU h)
    obtain ⟨c', S', hm', hyβ, -, -, -⟩ := S.swap_last_out G hI hmM (Ne.symm hβα) hyα
      (TV_mono (by omega) huU) hyt hua hβ hR hrq hαα₀ huUr hclr
      (fun j hrj hjq z hz hmz => by
        rcases hz with rfl | rfl
        · exact hresa j hrj hjq hmz
        · obtain ⟨v, hv, hmv⟩ := hmz
          exact absurd hmv (hβU v (TV_mono (hLow.pb_mono (i := j + 1) (j := q) (by omega)
            le_rfl) hv)))
      (fun i hir hiq => by
        rcases Nat.lt_or_ge i 2 with hi1 | hi2
        · obtain rfl : i = 1 := by omega
          exact Or.inr ⟨vb, hvbUr, hvbI⟩
        · exact Or.inl ⟨hunla i hir hiq, S.not_col_of_only (by omega) htP hβ hi2 (by omega)⟩)
      (i₀ := i₀) (by omega) (by omega) (fun _ => ⟨u, TV_mono (by omega) huU, hua⟩)
      (fun _ => ⟨y t, mem_TV_self (by omega) hti₀, hβ⟩)
      (fun i hiq hii => by
        rcases hun i hiq hii with h | h
        · exact Or.inl h
        · exact Or.inr ⟨vb, hvbUr, by rw [h]; exact hvbI⟩)
      (fun hlt x hx d hd hxΓ => by
        rcases hx with rfl | rfl
        · exact hΓα hlt d hd hxΓ
        · obtain ⟨-, -, v, hv, hmv⟩ := S.hier.top.gsub d hd x hxΓ
          exact absurd hmv (hβU v hv))
    exact ⟨c', β, t, S', hβα₀, ht, htP, (hm' _ hyt β).mpr hβ, hyβ⟩
  have hfPα : c (f P) ≠ α := fun h => hyα (f P) hfP hJP.incident_left h
  by_cases hunused : ∀ i, pb q < i → i ≤ P → c (f i) ≠ α
  · -- (a) `α` is not used on the top edges
    obtain ⟨β, hβ⟩ := exists_misses G.hdeg s c (y (P - 1))
    refine key (P - 1) (by omega) (by omega) (fun i h1 h2 => hunused i h1 (by omega)) β hβ P
      (by omega) le_rfl (fun i hiq hiP => ?_) (fun h => absurd h (lt_irrefl P))
    rcases Nat.lt_or_ge i 2 with hi1 | hi2
    · exact Or.inr (by omega)
    · rcases Nat.eq_or_lt_of_le hiP with rfl | hlt
      · exact Or.inl ⟨hfPα, fun h => hβ (f i) hfP hJP.incident_right h⟩
      · exact Or.inl ⟨hunused i hiq hiP,
          S.not_col_of_only (by omega) (by omega) hβ hi2 (by omega)⟩
  · -- (b1) the first top edge coloured `α` is `f j₀`, `j₀ ≥ pb q + 2`
    push Not at hunused
    have hex : ∃ i, pb q < i ∧ i ≤ P ∧ c (f i) = α := hunused
    set j₀ := Nat.find hex with hj₀
    obtain ⟨hj₀q, hj₀P, hcj₀⟩ := Nat.find_spec hex
    have hmin : ∀ i, pb q < i → i < j₀ → c (f i) ≠ α := fun i h1 h2 h3 =>
      Nat.find_min hex h2 ⟨h1, by omega, h3⟩
    have hj₀1 : j₀ ≠ pb q + 1 := fun h => hf1 (h ▸ hcj₀)
    have hj₀P' : j₀ ≠ P := fun h => hfPα (h ▸ hcj₀)
    obtain ⟨β, hβ⟩ := exists_misses G.hdeg s c (y (j₀ - 1))
    refine key (j₀ - 1) (by omega) (by omega) (fun i h1 h2 => hmin i h1 (by omega)) β hβ
      (j₀ - 1) le_rfl (by omega) (fun i hiq hii => ?_) (fun _ d hd hΓ => ?_)
    · rcases Nat.lt_or_ge i 2 with hi1 | hi2
      · exact Or.inr (by omega)
      · exact Or.inl ⟨hmin i hiq (by omega),
          S.not_col_of_only (by omega) (by omega) hβ hi2 hii⟩
    · exact S.hier.top.use j₀ hj₀q hj₀P d hd (by rw [hcj₀]; exact hΓ)


set_option maxHeartbeats 8000000 in
/-- **Jing's Claim 5.10.** -/
theorem AState.claim510 (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hIH : ∀ (c' : ι → Fin k) (t : ℕ), pb q < t → t < P →
      Base ends s c' e α₀ γ δ n L w m →
      IsHier ends s c' α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q t →
      FirstE c' (δ n) (w m) y f t → Elementary ends s c' (TV (L m) y t))
    (h2 : pb q + 2 ≤ P) (hJP : Joins ends (f P) (y P) (y (P - 1)))
    {α : Fin k} (hαα₀ : α ≠ α₀) {u : V} (huU : u ∈ TV (L m) y (pb q))
    (hua : Misses ends s c u α) (hyα : Misses ends s c (y P) α) :
    ∃ (c' : ι → Fin k) (β : Fin k) (i : ℕ), AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      β ≠ α₀ ∧ pb q < i ∧ i < P ∧ Misses ends s c' (y i) β ∧ Misses ends s c' (y P) β := by
  by_cases hf1 : c (f (pb q + 1)) ≠ α
  · exact S.claim510_core G hI hmM hIH h2 hJP hαα₀ huU hua hyα hf1
  push Not at hf1
  have hLow := S.hier.low
  have hUP : TV (L m) y (pb q) ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have helU : Elementary ends s c (TV (L m) y (pb q)) := fun x hx z hz =>
    S.el x (hUP hx) z (hUP hz)
  have hxeL : (ends e).1 ∈ L m :=
    S.base.stage_sub (endsSet_subset_stage n (by simp [endsSet]))
  have hxeU : (ends e).1 ∈ TV (L m) y (pb q) := base_subset_TV _ hxeL
  -- the first top edge enters `U_q` with the colour `α`, missing in `U_q`
  obtain ⟨hmem1, u1, hu1, hJ1⟩ := S.hier.joins_all (by omega : 1 ≤ pb q + 1) (by omega)
  rw [Nat.add_sub_cancel] at hu1
  have hy1U : y (pb q + 1) ∉ TV (L m) y (pb q) := by
    have := S.hier.new_all (by omega : 1 ≤ pb q + 1) (by omega)
    rwa [Nat.add_sub_cancel] at this
  have hbd : IsBoundary ends (TV (L m) y (pb q)) (f (pb q + 1)) := hJ1.symm.isBoundary hu1 hy1U
  -- `q > 0`
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := by
    rcases Nat.eq_zero_or_pos q with hq0 | hq
    · exfalso
      subst hq0
      obtain ⟨-, hδ⟩ := S.first (by omega)
      have hpb0 : pb 0 = 0 := hLow.zero
      rw [hpb0, zero_add] at hf1
      rw [hpb0] at huU
      rw [TV_zero] at huU
      exact S.base.delta_not_missing u huU (by rw [← hδ, hf1]; exact hua)
    · exact ⟨q - 1, by omega⟩
  have hG := hLow.closed q' (Nat.lt_succ_self q') (f (pb (q' + 1) + 1)) hmem1 hbd
    ⟨u, huU, by rw [hf1]; exact hua⟩
  rw [hf1] at hG
  obtain ⟨-, hαγ, -⟩ :=
    (hLow.lvl q' (Nat.lt_succ_self q')).gamOf (hG.mono (TV_mono (hLow.lt q' (by omega)).le))
  have hαΓ : ∀ d, Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb (q' + 1))) d →
      α ∉ Γ (q' + 1) d := fun d hd hΓ => by
    obtain ⟨v, hv, hmv⟩ := S.hier.top.use (pb (q' + 1) + 1) (by omega) (by omega) d hd
      (by rw [hf1]; exact hΓ)
    rw [Nat.add_sub_cancel] at hv
    exact hd.2 v hv hmv
  -- swap `α` and `γ` on the chain of `y P`
  have hFq : FirstE c (δ n) (w m) y f (pb (q' + 1)) := fun h1 => S.first (by omega)
  have hR : (kempeGraph ends s c α γ).Reachable u (ends e).1 := by
    have h := claim56_low G hI hmM S.base hLow hFq helU (Ne.symm hαγ) hxeU huU S.base.gmiss hua
      (fun j _ _ => base_subset_TV _ hxeL)
    rw [kempeGraph_comm] at h
    exact h.symm
  obtain ⟨c', S', hm', hyγ, -, hkeepU, -⟩ := S.swap_last_outb G hI hmM hαγ hyα (hUP huU)
    (hUP hxeU) hua S.base.gmiss hR le_rfl S.base.gne hxeU
    (hLow.closed_γ S.base.closed S.base.exγL le_rfl)
    (fun j h1 h2 => absurd h2 (by omega)) (fun i h1 h2 => absurd h2 (by omega))
    (i₀ := pb (q' + 1) + 1) (by omega) (by omega) (fun _ => ⟨u, TV_mono (by omega) huU, hua⟩)
    (fun _ => ⟨_, TV_mono (by omega) hxeU, S.base.gmiss⟩)
    (fun i hiq hii => by
      obtain rfl : i = pb (q' + 1) + 1 := by omega
      exact Or.inr ⟨u1, hu1, hJ1.incident_right⟩)
    (fun _ x hx d hd hxΓ => by
      rcases hx with rfl | rfl
      · exact absurd hxΓ (hαΓ d hd)
      · obtain ⟨-, h', -⟩ := S.hier.top.gsub d hd x hxΓ
        exact absurd rfl h')
  -- back to the core with `γ`
  have hf1' : c' (f (pb (q' + 1) + 1)) ≠ γ := by
    rw [hkeepU _ hmem1 u1 hu1 hJ1.incident_right, hf1]
    exact hαγ
  exact S'.claim510_core G hI hmM hIH h2 hJP S'.base.gne hxeU
    ((hm' _ (hUP hxeU) γ).mpr S.base.gmiss) hyγ hf1'

end GoldbergSeymour

-- Source module GoldbergSeymour.HierClaim511
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's Claim 5.11: the common colour may be assumed missing at `y (P - 1)`

* `AState.swap_to_reserved`: `a` missing at the top vertex `y t` and at `y P`, `x` reserved for a
  dangerous colour `d₀` already missing up to `y T`: after `φ / P_{y_p}(a, x)`, `x` is missing at
  `y P`.
* `AState.swap_from_reserved`: `x` (reserved for `d₀`) missing at `y P`, `b` missing at the top
  vertex `y t`: after `φ / P_{y_p}(x, b)`, `b` is missing at `y P`.
* `AState.claim511_step`: in Case 1, a colour `α ≠ α₀` missing at `y i` and `y P`
  (`pb q < i < P - 1`) gives, after recolouring, a colour missing at `y (i + 1)` and `y P`.
  Jing's three cases: `α`, `β` not dangerous (one swap); `β = δ_m` dangerous (through a colour
  of `Γ_m`); `α = δ_m` dangerous (through a colour of `Γ_m` not used on `f (i + 1)`).
* `AState.claim511`: iterating, a colour `≠ α₀` missing at `y (P - 1)` and `y P`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

/-- The prefix induction hypothesis used by Claim 5.6. -/
def PrefixIH (ends : ι → V × V) (s : Finset ι) (e : ι) (n : ℕ) (α₀ γ : Fin k)
    (δ : ℕ → Fin k) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ) (y : ℕ → V) (f : ℕ → ι)
    (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k)) (q P : ℕ) : Prop :=
  ∀ (c' : ι → Fin k) (t : ℕ), pb q < t → t < P →
    Base ends s c' e α₀ γ δ n L w m →
    IsHier ends s c' α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q t →
    FirstE c' (δ n) (w m) y f t → Elementary ends s c' (TV (L m) y t)

set_option maxHeartbeats 8000000 in
/-- **Swap towards a reserved colour.** -/
theorem AState.swap_to_reserved (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P) {a : Fin k} (ha0 : a ≠ α₀) {t T : ℕ}
    (ht : pb q < t) (htT : t ≤ T) (hTP : T < P) (hat : Misses ends s c (y t) a)
    (haP : Misses ends s c (y P) a)
    (hunA : ∀ j, pb q < j → 2 ≤ j → j ≤ T → c (f j) ≠ a) {d₀ x : Fin k}
    (hd₀ : Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d₀) (hx : x ∈ Γ q d₀)
    (hd₀T : ∃ v ∈ TV (L m) y T, Misses ends s c v d₀)
    (hunX : ∀ j, pb q < j → j ≤ T → c (f j) ≠ x) :
    ∃ c' : ι → Fin k, AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) ∧
      Misses ends s c' (y P) x ∧ (∀ j, c j ≠ a → c j ≠ x → c' j = c j) ∧
      (∀ j ∈ s, ∀ v ∈ L m, Incident ends j v → c' j = c j) ∧
      (∀ j, c' j = c j ∨ ((c j = a ∨ c j = x) ∧ (c' j = a ∨ c' j = x))) := by
  have hLow := S.hier.low
  have hUP : TV (L m) y (pb q) ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have helU : Elementary ends s c (TV (L m) y (pb q)) := fun z hz z' hz' =>
    S.el z (hUP hz) z' (hUP hz')
  obtain ⟨hx0, -, w', hw'U, hw'x⟩ := S.hier.top.gsub d₀ hd₀ x hx
  have honlyA := S.only_at (by omega) (by omega) hat
  have haU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v a := fun v hv =>
    honlyA v (TV_mono (by omega) hv)
  have hxa : x ≠ a := fun h => haU w' hw'U (h ▸ hw'x)
  have hR : (kempeGraph ends s c a x).Reachable (y t) w' := by
    have h := claim56_top G hI hmM S hIH hxa ht (by omega) (TV_mono (by omega) hw'U) hw'x hat
      hx0 (fun j h1 _ h2 => hunX j h1 (by omega)) (fun h => absurd hw'U h)
    rw [kempeGraph_comm] at h
    exact h.symm
  obtain ⟨r, hrq, hw'Ur, hclx, hresx, hunlx⟩ := hLow.last_closed S.base.closed helU hw'U hw'x
  obtain ⟨vb, hvb, hvbI⟩ := S.first_end
  have hvbUr : vb ∈ TV (L m) y (pb r) := base_subset_TV _ hvb
  obtain ⟨c', S', hm', hyx, hkab, hkU, hst⟩ := S.swap_last_outb G hI hmM (Ne.symm hxa) haP
    (mem_TV_self (by omega) (by omega)) (hUP hw'U) hat hw'x hR hrq hx0 hw'Ur hclx
    (fun j hrj hjq z hz hmz => by
      rcases hz with rfl | rfl
      · obtain ⟨v, hv, hmv⟩ := hmz
        exact absurd hmv (haU v (TV_mono (hLow.pb_mono (i := j + 1) (j := q) (by omega)
          le_rfl) hv))
      · exact hresx j hrj hjq hmz)
    (fun j hjr hjq => by
      rcases Nat.lt_or_ge j 2 with hj1 | hj2
      · obtain rfl : j = 1 := by omega
        exact Or.inr ⟨vb, hvbUr, hvbI⟩
      · exact Or.inl ⟨S.not_col_of_only (by omega) (by omega) hat hj2 (by omega),
          hunlx j hjr hjq⟩)
    (i₀ := T) (by omega) (by omega) (fun _ => ⟨y t, mem_TV_self (by omega) htT, hat⟩)
    (fun _ => ⟨w', TV_mono (by omega) hw'U, hw'x⟩)
    (fun j hjq hjT => by
      rcases Nat.lt_or_ge j 2 with hj1 | hj2
      · obtain rfl : j = 1 := by omega
        exact Or.inr ⟨vb, hvbUr, hvbI⟩
      · exact Or.inl ⟨hunA j hjq hj2 hjT, hunX j hjq hjT⟩)
    (fun _ z hz d hd hzΓ => by
      rcases hz with rfl | rfl
      · obtain ⟨-, -, v, hv, hmv⟩ := S.hier.top.gsub d hd z hzΓ
        exact absurd hmv (haU v hv)
      · by_cases hdd : d = d₀
        · rw [hdd]; exact hd₀T
        · exact absurd hx (Finset.disjoint_left.mp (S.hier.top.gdisj d d₀ hd hd₀ hdd) hzΓ))
  exact ⟨c', S', hm', hyx, hkab, fun j hj v hv hIv => hkU j hj v (base_subset_TV _ hv) hIv,
    hst⟩

set_option maxHeartbeats 8000000 in
/-- **Swap away from a reserved colour.** -/
theorem AState.swap_from_reserved (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P) {d₀ x : Fin k}
    (hd₀ : Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d₀) (hx : x ∈ Γ q d₀)
    (hxP : Misses ends s c (y P) x) {b : Fin k} {t T : ℕ} (ht : pb q < t) (htT : t ≤ T)
    (hTP : T < P) (hbt : Misses ends s c (y t) b)
    (hd₀T : ∃ v ∈ TV (L m) y T, Misses ends s c v d₀)
    (hunX : ∀ j, pb q < j → j ≤ T → c (f j) ≠ x)
    (hunB : ∀ j, pb q < j → 2 ≤ j → j ≤ T → c (f j) ≠ b) :
    ∃ c' : ι → Fin k, AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) ∧
      Misses ends s c' (y P) b ∧ (∀ j, c j ≠ x → c j ≠ b → c' j = c j) ∧
      (∀ j ∈ s, ∀ v ∈ L m, Incident ends j v → c' j = c j) ∧
      (∀ j, c' j = c j ∨ ((c j = x ∨ c j = b) ∧ (c' j = x ∨ c' j = b))) := by
  have hLow := S.hier.low
  have hUP : TV (L m) y (pb q) ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have helU : Elementary ends s c (TV (L m) y (pb q)) := fun z hz z' hz' =>
    S.el z (hUP hz) z' (hUP hz')
  obtain ⟨hx0, -, w', hw'U, hw'x⟩ := S.hier.top.gsub d₀ hd₀ x hx
  have honlyB := S.only_at (by omega) (by omega) hbt
  have hbU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v b := fun v hv =>
    honlyB v (TV_mono (by omega) hv)
  have hxb : x ≠ b := fun h => hbU w' hw'U (h ▸ hw'x)
  have hR := claim56_top G hI hmM S hIH hxb ht (by omega) (TV_mono (by omega) hw'U) hw'x hbt
    hx0 (fun j h1 _ h2 => hunX j h1 (by omega)) (fun h => absurd hw'U h)
  obtain ⟨r, hrq, hw'Ur, hclx, hresx, hunlx⟩ := hLow.last_closed S.base.closed helU hw'U hw'x
  obtain ⟨vb, hvb, hvbI⟩ := S.first_end
  have hvbUr : vb ∈ TV (L m) y (pb r) := base_subset_TV _ hvb
  obtain ⟨c', S', hm', hyb, hkab, hkU, hst⟩ := S.swap_last_out G hI hmM hxb hxP (hUP hw'U)
    (mem_TV_self (by omega) (by omega)) hw'x hbt hR hrq hx0 hw'Ur hclx
    (fun j hrj hjq z hz hmz => by
      rcases hz with rfl | rfl
      · exact hresx j hrj hjq hmz
      · obtain ⟨v, hv, hmv⟩ := hmz
        exact absurd hmv (hbU v (TV_mono (hLow.pb_mono (i := j + 1) (j := q) (by omega)
          le_rfl) hv)))
    (fun j hjr hjq => by
      rcases Nat.lt_or_ge j 2 with hj1 | hj2
      · obtain rfl : j = 1 := by omega
        exact Or.inr ⟨vb, hvbUr, hvbI⟩
      · exact Or.inl ⟨hunlx j hjr hjq,
          S.not_col_of_only (by omega) (by omega) hbt hj2 (by omega)⟩)
    (i₀ := T) (by omega) (by omega) (fun _ => ⟨w', TV_mono (by omega) hw'U, hw'x⟩)
    (fun _ => ⟨y t, mem_TV_self (by omega) htT, hbt⟩)
    (fun j hjq hjT => by
      rcases Nat.lt_or_ge j 2 with hj1 | hj2
      · obtain rfl : j = 1 := by omega
        exact Or.inr ⟨vb, hvbUr, hvbI⟩
      · exact Or.inl ⟨hunX j hjq hjT, hunB j hjq hj2 hjT⟩)
    (fun _ z hz d hd hzΓ => by
      rcases hz with rfl | rfl
      · by_cases hdd : d = d₀
        · rw [hdd]; exact hd₀T
        · exact absurd hx (Finset.disjoint_left.mp (S.hier.top.gdisj d d₀ hd hd₀ hdd) hzΓ)
      · obtain ⟨-, -, v, hv, hmv⟩ := S.hier.top.gsub d hd z hzΓ
        exact absurd hmv (hbU v hv))
  exact ⟨c', S', hm', hyb, hkab, fun j hj v hv hIv => hkU j hj v (base_subset_TV _ hv) hIv,
    hst⟩

set_option maxHeartbeats 8000000 in
/-- **Jing's Claim 5.11, one step.** -/
theorem AState.claim511_step (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P)
    {j₀ : ℕ} (hpath : ∀ l, j₀ < l → l ≤ P → Joins ends (f l) (y l) (y (l - 1)))
    {α : Fin k} (hαα₀ : α ≠ α₀) {i : ℕ} (hi : pb q < i) (hj₀i : j₀ ≤ i) (hiP : i + 1 < P)
    (hαi : Misses ends s c (y i) α) (hαP : Misses ends s c (y P) α) :
    ∃ (c' : ι → Fin k) (β : Fin k), AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      β ≠ α₀ ∧ Misses ends s c' (y (i + 1)) β ∧ Misses ends s c' (y P) β := by
  obtain ⟨β, hβ⟩ := exists_misses G.hdeg s c (y (i + 1))
  have hJ1 : Joins ends (f (i + 1)) (y (i + 1)) (y i) := by
    have := hpath (i + 1) (by omega) (by omega)
    rwa [Nat.add_sub_cancel] at this
  have hfi1 : f (i + 1) ∈ s := (S.hier.joins_all (by omega) (by omega)).1
  have hyi1P : y (i + 1) ∈ TV (L m) y (P - 1) := mem_TV_self (by omega) (by omega)
  have hyiP : y i ∈ TV (L m) y (P - 1) := mem_TV_self (by omega) (by omega)
  have honlyα := S.only_at (by omega) (by omega) hαi
  have honlyβ := S.only_at (by omega) (by omega) hβ
  rw [Nat.add_sub_cancel] at honlyβ
  have hUi : TV (L m) y (pb q) ⊆ TV (L m) y (i - 1) := TV_mono (by omega)
  have hαU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v α := fun v hv => honlyα v (hUi hv)
  have hβU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v β := fun v hv =>
    honlyβ v (TV_mono (by omega) hv)
  obtain ⟨z₀, hz₀, hz₀α⟩ := S.base.exαL
  have hβα₀ : β ≠ α₀ := fun h => hβU z₀ (base_subset_TV _ hz₀) (h ▸ hz₀α)
  have hunα : ∀ j, pb q < j → 2 ≤ j → j ≤ i + 1 → c (f j) ≠ α := by
    intro j h1 h2 h3
    rcases Nat.eq_or_lt_of_le h3 with rfl | hlt
    · exact fun h => hαi (f (i + 1)) hfi1 hJ1.incident_right h
    · exact S.not_col_of_only (by omega) (by omega) hαi h2 (by omega)
  have hunβ : ∀ j, pb q < j → 2 ≤ j → j ≤ i + 1 → c (f j) ≠ β := fun j _ h2 h3 =>
    S.not_col_of_only (by omega) (by omega) hβ h2 h3
  obtain ⟨vb, hvb, hvbI⟩ := S.first_end
  -- after a swap keeping the edges at `L m` and the edges not coloured `a` or `x`, the top
  -- edges up to `y (i + 1)` keep their colours
  have hkeep : ∀ (c₁ : ι → Fin k) (a x : Fin k),
      (∀ j, pb q < j → 2 ≤ j → j ≤ i + 1 → c (f j) ≠ a) →
      (∀ j, pb q < j → j ≤ i + 1 → c (f j) ≠ x) →
      (∀ j, c j ≠ a → c j ≠ x → c₁ j = c j) →
      (∀ j ∈ s, ∀ v ∈ L m, Incident ends j v → c₁ j = c j) →
      ∀ j, pb q < j → j ≤ i + 1 → c₁ (f j) = c (f j) := by
    intro c₁ a x ha hx hk hkL j h1 h2
    rcases Nat.lt_or_ge j 2 with hj1 | hj2
    · obtain rfl : j = 1 := by omega
      exact hkL (f 1) (S.hier.joins_all le_rfl (by omega)).1 vb hvb hvbI
    · exact hk (f j) (ha j h1 hj2 h2) (hx j h1 h2)
  by_cases hβD : β ∈ (range (n + 1)).image δ
  · -- Case A: `β = δ_m` is dangerous
    have hdβ : Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) β := ⟨hβD, hβU⟩
    obtain ⟨x, hx⟩ : (Γ q β).Nonempty := by
      rw [← Finset.card_pos, S.hier.top.gcard β hdβ]; omega
    have hunX : ∀ j, pb q < j → j ≤ i + 1 → c (f j) ≠ x := by
      intro j h1 h2 hcx
      obtain ⟨v, hv, hmv⟩ := S.hier.top.use j h1 (by omega) β hdβ (by rw [hcx]; exact hx)
      exact honlyβ v (TV_mono (by omega) hv) hmv
    obtain ⟨c₁, S₁, hm₁, hyx, hk₁, hkL₁, -⟩ := S.swap_to_reserved G hI hmM hIH hαα₀ (t := i)
      (T := i + 1) hi (by omega) hiP hαi hαP hunα hdβ hx
      ⟨y (i + 1), mem_TV_self (by omega) le_rfl, hβ⟩ hunX
    have hU1 : ∀ v ∈ TV (L m) y (pb q), ∀ d,
        Misses ends s c₁ v d ↔ Misses ends s c v d := fun v hv =>
      hm₁ v (TV_mono (by omega) hv)
    have hk := hkeep c₁ α x hunα hunX hk₁ hkL₁
    have hβ₁ : Misses ends s c₁ (y (i + 1)) β := (hm₁ _ hyi1P β).mpr hβ
    obtain ⟨c₂, S₂, hm₂, hyβ, -, -⟩ := S₁.swap_from_reserved G hI hmM hIH
      ((dang_congr hU1).mpr hdβ) hx hyx (t := i + 1) (T := i + 1) (by omega) le_rfl hiP hβ₁
      ⟨y (i + 1), mem_TV_self (by omega) le_rfl, hβ₁⟩
      (fun j h1 h2 => by rw [hk j h1 h2]; exact hunX j h1 h2)
      (fun j h1 h2 h3 => by rw [hk j h1 h3]; exact hunβ j h1 h2 h3)
    exact ⟨c₂, β, S₂, hβα₀, (hm₂ _ hyi1P β).mpr hβ₁, hyβ⟩
  by_cases hαD : α ∈ (range (n + 1)).image δ
  · -- Case B: `α = δ_m` is dangerous
    have hdα : Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) α := ⟨hαD, hαU⟩
    obtain ⟨x, hx, hxne⟩ := Finset.exists_mem_ne
      (show 1 < (Γ q α).card by rw [S.hier.top.gcard α hdα]; omega) (c (f (i + 1)))
    have hunX : ∀ j, pb q < j → j ≤ i + 1 → c (f j) ≠ x := by
      intro j h1 h2 hcx
      rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
      · exact hxne hcx.symm
      · obtain ⟨v, hv, hmv⟩ := S.hier.top.use j h1 (by omega) α hdα (by rw [hcx]; exact hx)
        exact honlyα v (TV_mono (by omega) hv) hmv
    obtain ⟨c₁, S₁, hm₁, hyx, hk₁, hkL₁, -⟩ := S.swap_to_reserved G hI hmM hIH hαα₀ (t := i)
      (T := i + 1) hi (by omega) hiP hαi hαP hunα hdα hx
      ⟨y i, mem_TV_self (by omega) (by omega), hαi⟩ hunX
    have hU1 : ∀ v ∈ TV (L m) y (pb q), ∀ d,
        Misses ends s c₁ v d ↔ Misses ends s c v d := fun v hv =>
      hm₁ v (TV_mono (by omega) hv)
    have hk := hkeep c₁ α x hunα hunX hk₁ hkL₁
    have hβ₁ : Misses ends s c₁ (y (i + 1)) β := (hm₁ _ hyi1P β).mpr hβ
    have hαi₁ : Misses ends s c₁ (y i) α := (hm₁ _ hyiP α).mpr hαi
    obtain ⟨c₂, S₂, hm₂, hyβ, -, -⟩ := S₁.swap_from_reserved G hI hmM hIH
      ((dang_congr hU1).mpr hdα) hx hyx (t := i + 1) (T := i + 1) (by omega) le_rfl hiP hβ₁
      ⟨y i, mem_TV_self (by omega) (by omega), hαi₁⟩
      (fun j h1 h2 => by rw [hk j h1 h2]; exact hunX j h1 h2)
      (fun j h1 h2 h3 => by rw [hk j h1 h3]; exact hunβ j h1 h2 h3)
    exact ⟨c₂, β, S₂, hβα₀, (hm₂ _ hyi1P β).mpr hβ₁, hyβ⟩
  -- Case C: neither colour is dangerous
  have haD : ∀ j ≤ n, δ j ≠ α := fun j hj h =>
    hαD (by rw [← h]; exact mem_image_of_mem δ (mem_range.mpr (by omega)))
  have hbD : ∀ j ≤ n, δ j ≠ β := fun j hj h =>
    hβD (by rw [← h]; exact mem_image_of_mem δ (mem_range.mpr (by omega)))
  have hαβ : α ≠ β := fun h => honlyβ (y i) (mem_TV_self (by omega) le_rfl) (h ▸ hαi)
  have hR := claim56_top G hI hmM S hIH hαβ (t := i + 1) (by omega) hiP
    (by rw [Nat.add_sub_cancel]; exact mem_TV_self (by omega) le_rfl) hαi hβ hαα₀ hunα
    (fun _ => ⟨fun hd => hαD hd.1, fun hd => hβD hd.1⟩)
  have hf1 : 1 ≤ P → c (f 1) = δ n := fun h => (S.first h).2
  obtain ⟨c', S', hm', hyβ, -, -⟩ := S.swap_last_through G hαβ hαP hyiP hyi1P hαi hβ hR hαU hβU
    haD hbD (i₀ := i + 1) (by omega) (fun _ => ⟨y i, mem_TV_self (by omega) (by omega), hαi⟩)
    (fun _ => ⟨y (i + 1), mem_TV_self (by omega) le_rfl, hβ⟩)
    (fun j h1 h2 => by
      rcases Nat.lt_or_ge j 2 with hj1 | hj2
      · obtain rfl : j = 1 := by omega
        rw [hf1 (by omega)]
        exact ⟨haD n le_rfl, hbD n le_rfl⟩
      · exact ⟨hunα j h1 hj2 h2, hunβ j h1 hj2 h2⟩)
    (fun _ z hz d hd hzΓ => by
      obtain ⟨-, -, v, hv, hmv⟩ := S.hier.top.gsub d hd z hzΓ
      rcases hz with rfl | rfl
      · exact absurd hmv (hαU v hv)
      · exact absurd hmv (hβU v hv))
  exact ⟨c', β, S', hβα₀, (hm' _ hyi1P β).mpr hβ, hyβ⟩

/-- **Jing's Claim 5.11.** -/
theorem AState.claim511 (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (hIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P)
    {j₀ : ℕ} (hpath : ∀ l, j₀ < l → l ≤ P → Joins ends (f l) (y l) (y (l - 1))) :
    ∀ (N : ℕ) (c : ι → Fin k) (α : Fin k) (i : ℕ), P - 1 - i = N →
      AState ends s e n c α₀ γ δ L w m y f pb Γ q P → α ≠ α₀ → pb q < i → j₀ ≤ i → i < P →
      Misses ends s c (y i) α → Misses ends s c (y P) α →
      ∃ (c' : ι → Fin k) (β : Fin k), AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
        β ≠ α₀ ∧ Misses ends s c' (y (P - 1)) β ∧ Misses ends s c' (y P) β := by
  intro N
  induction N with
  | zero =>
    intro c α i hN S hαα₀ hi _ hiP hαi hαP
    obtain rfl : i = P - 1 := by omega
    exact ⟨c, α, S, hαα₀, hαi, hαP⟩
  | succ N ih =>
    intro c α i hN S hαα₀ hi hj₀i hiP hαi hαP
    obtain ⟨c', β, S', hβ, hβi, hβP⟩ :=
      S.claim511_step G hI hmM hIH hpath hαα₀ hi hj₀i (by omega) hαi hαP
    exact ih c' β (i + 1) (by omega) S' hβ (by omega) (by omega) (by omega) hβi hβP

end GoldbergSeymour

-- Source module GoldbergSeymour.HierCase1Full
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's Case 1: the top is a path

`AState.case1`: if the top of the tree is a path from its first vertex (path number `1`), has at
least two vertices, and the last vertex shares a colour `α ≠ α₀` with an earlier vertex, we get
a contradiction: by Claim 5.10 the earlier vertex may be taken in the top, by Claim 5.11 it may
be taken to be `y (P - 1)`, and then recolouring the last edge contradicts the induction
hypothesis (`AState.case1_final`).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

/-- The induction hypothesis on prefixes, from the lexicographic induction hypothesis. -/
theorem AIH.prefixIH {M j d : ℕ} (hIH : AIH ends s e k n M q j d) (hmM : m ≤ M)
    (hBL : ∀ c' : ι → Fin k, Base ends s c' e α₀ γ δ n L w m → Elementary ends s c' (L m))
    (hP : P = pb q + d) (hj : pb q ≤ j) (hjP : j ≤ P) (hpath : PathTop ends y f j P) :
    PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P := fun c' t ht htP hB H hF =>
  hIH.prefix hmM hP hj hjP hpath c' t ht.le htP hB (hBL c' hB) H hF

set_option maxHeartbeats 4000000 in
/-- **Jing's Case 1.** -/
theorem AState.case1 (G : GSCtx ends s e k n) {M j d : ℕ}
    (hI : ∀ j' ≤ q, StmtI ends s e k n M j') (hmM : m ≤ M) (hIH : AIH ends s e k n M q j d)
    (hBL : ∀ c' : ι → Fin k, Base ends s c' e α₀ γ δ n L w m → Elementary ends s c' (L m))
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) (hP : P = pb q + d) (hj : pb q ≤ j)
    (hj1 : j ≤ pb q + 1) (hjP : j ≤ P) (hpath : PathTop ends y f j P) (h2 : pb q + 2 ≤ P)
    {α : Fin k} (hαα₀ : α ≠ α₀) {v : V} (hv : v ∈ TV (L m) y (P - 1))
    (hvα : Misses ends s c v α) (hyα : Misses ends s c (y P) α) : False := by
  have hPIH := hIH.prefixIH (Γ := Γ) hmM hBL hP hj hjP hpath
  have hpath' : ∀ l, pb q + 1 < l → l ≤ P → Joins ends (f l) (y l) (y (l - 1)) :=
    fun l h1 h2 => hpath l (by omega) h2
  have hJP := hpath' P (by omega) le_rfl
  -- a colour `≠ α₀` missing at a top vertex and at `y P`
  obtain ⟨c₁, β, i, S₁, hβ0, hi, hiP, hβi, hβP⟩ : ∃ (c₁ : ι → Fin k) (β : Fin k) (i : ℕ),
      AState ends s e n c₁ α₀ γ δ L w m y f pb Γ q P ∧ β ≠ α₀ ∧ pb q < i ∧ i < P ∧
      Misses ends s c₁ (y i) β ∧ Misses ends s c₁ (y P) β := by
    by_cases hvU : v ∈ TV (L m) y (pb q)
    · exact S.claim510 G hI hmM hPIH h2 hJP hαα₀ hvU hvα hyα
    · rcases mem_TV.mp hv with hvL | ⟨t, ht1, htP, hyt⟩
      · exact absurd (base_subset_TV _ hvL) hvU
      · have htq : pb q < t := by
          by_contra hle
          push Not at hle
          exact hvU (hyt ▸ mem_TV_self ht1 hle)
        exact ⟨c, α, t, S, hαα₀, htq, by omega, hyt ▸ hvα, hyα⟩
  obtain ⟨c₂, β', S₂, hβ'0, hβ'1, hβ'P⟩ :=
    AState.claim511 G hI hmM hPIH hpath' (P - 1 - i) c₁ β i rfl S₁ hβ0 hi (by omega) hiP hβi
      hβP
  exact S₂.case1_final G hIH hmM (hBL c₂ S₂.base) hP hj hjP hpath h2 hJP hβ'0 hβ'1 hβ'P

end GoldbergSeymour

-- Source module GoldbergSeymour.HierClaim59
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's Claim 5.9, Case I (`q = 0`): the top has at least two vertices

`EarStep.not_missAB`: the vertex of an ear step is an inner vertex of an `α₀`/`d`-ear, so it
misses neither colour.

`AState.claim59_zero`: with no levels, a tree whose top is the single vertex `y 1 = w m` and
whose last vertex shares a colour `α ≠ α₀` with the base is impossible. The `α`/`α₀`-chain of
`w m` avoids the base level `L m` (closed for both colours), so the Kempe change on it keeps the
base colouring (Claim 5.4); afterwards `α₀` is missing at `w m`, the inner vertex of an ear.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {P : ℕ}

omit [Fintype V] [Fintype ι] in
/-- **The vertex of an ear step misses neither colour of the ear.** -/
theorem EarStep.not_missAB (hc : ProperOn ends s c) {d : Fin k} {T Li : Finset V} {v : V}
    (h : EarStep ends s c α₀ d T Li v) (hTL : T ⊆ Li) : ¬ MissAB ends s c α₀ d v := by
  obtain ⟨x, g, M, hP, h0, hM, hint, l, hlM, hseg, hxv, hvL⟩ := h
  have hl1M : l + 1 < M := by
    rcases Nat.lt_or_ge (l + 1) M with h | h
    · exact h
    · obtain rfl : M = l + 1 := by omega
      exact absurd (hxv ▸ hTL hM) hvL
  rw [← hxv]
  exact hP.not_missAB hc (by omega) (by omega)

set_option maxHeartbeats 2000000 in
/-- **Jing's Claim 5.9, Case I** (`q = 0`). -/
theorem AState.claim59_zero (G : GSCtx ends s e k n)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ 0 P) (hP : P = pb 0 + 1) {α : Fin k}
    (hαα₀ : α ≠ α₀) {v : V} (hv : v ∈ TV (L m) y (P - 1)) (hvα : Misses ends s c v α)
    (hyα : Misses ends s c (y P) α) : False := by
  have hc := S.base.proper
  have hLow := S.hier.low
  have hpb0 : pb 0 = 0 := hLow.zero
  have hP1 : P = 1 := by omega
  subst hP1
  have hvL : v ∈ L m := by rwa [Nat.sub_self, TV_zero] at hv
  obtain ⟨hy1, -⟩ := S.first le_rfl
  have hwL := S.base.w_notMem
  have hsub := S.base.stage_sub
  -- `α` and `α₀` are closed for the base level
  have hclα : ∀ g ∈ s, IsBoundary ends (L m) g → c g ≠ α := fun g hg hb h =>
    S.base.closed g hg hb v hvL (h ▸ hvα)
  obtain ⟨z₀, hz₀, hz₀α⟩ := S.base.exαL
  have hclα₀ : ∀ g ∈ s, IsBoundary ends (L m) g → c g ≠ α₀ := fun g hg hb h =>
    S.base.closed g hg hb z₀ hz₀ (h ▸ hz₀α)
  -- `α₀` is not missing at `w m`
  by_cases hyα₀ : Misses ends s c (y 1) α₀
  · exact S.base.ear.not_missAB hc hsub (Or.inl (hy1 ▸ hyα₀))
  have hedge : ∃ i ∈ s, Incident ends i (y 1) ∧ c i = α₀ := by
    unfold Misses at hyα₀
    push Not at hyα₀
    exact hyα₀
  obtain ⟨i₀, hi₀, hIy, hci₀⟩ := hedge
  obtain ⟨X, Xg, MX, hM1, hX, hX0, hXM⟩ :=
    exists_path_from hc G.hloop hαα₀ (Or.inl hyα) hi₀ hIy (Or.inr hci₀)
  have hX0' : MissAB ends s c α α₀ (X 0) := by rw [hX0]; exact Or.inl hyα
  have hK : KempeClosed ends s c α α₀ (pathSet X MX) := hX.kempeClosed hc hM1 hX0' hXM
  have hyX : y 1 ∈ pathSet X MX := mem_pathSet.mpr ⟨0, Nat.zero_le _, hX0⟩
  -- the chain of `w m` avoids `L m`
  have hKL : KempeClosed ends s c α α₀ {u | u ∈ L m} := kempeClosed_of_colClosed hclα hclα₀
  have hout : ∀ l ≤ MX, X l ∉ TV (L m) y (pb 0) := by
    intro l hl h
    rw [hpb0, TV_zero] at h
    have h' := (hX.mem_iff_of_closed hKL l hl).mp h
    rw [hX0, hy1] at h'
    exact hwL h'
  have hBπ := S.base.kempe_path G hLow le_rfl hαα₀ hαα₀
    ⟨v, by rw [hpb0, TV_zero]; exact hvL, hvα⟩ hX hM1 hX0' hXM hout
  -- afterwards `α₀` is missing at `w m`
  have hmiss : Misses ends s (kempeSwap ends c α α₀ (pathSet X MX)) (w m) α₀ := by
    have h2 := misses_kempeSwap_of_mem_iff hK hyX α₀
    rw [Equiv.swap_apply_right] at h2
    rw [← hy1]
    exact h2.mpr hyα
  exact hBπ.ear.not_missAB hBπ.proper hBπ.stage_sub (Or.inl hmiss)

end GoldbergSeymour

-- Source module GoldbergSeymour.HierClaim59b
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's Claim 5.9, Case II (`q > 0`): the top has at least two vertices

`AState.claim59_pos`: with `q > 0` levels, a tree whose top is a single vertex `y P` sharing a
colour `α ≠ α₀` with `U_q` is impossible.

The edge `f P` enters `y P` from `U_q` with a colour `β` missing in `U_q`, hence reserved by
`Γ (q - 1)`: `β ∉ {α₀, γ}`. After a Kempe change on the `γ`/`α`-chain of `y P` (avoiding `U_q`
by Claim 5.6 and exit uniqueness; it does not touch `f P`), `γ` is missing at `y P`. Then
`f P` is a `γ`/`β`-exit path of `U_q`, which has a unique `γ`/`β`-exit end (Claim 5.3 (b)), while
`γ` is missing at the end `x_e` of `e` and `β` in `U_q`: impossible (`no_exit_of_both_missing`,
or `no_exit_of_isolated` when `x_e` misses both colours).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

omit [Fintype V] [Fintype ι] in
/-- A vertex missing both colours is alone in its chain. -/
theorem reachable_eq_of_misses_both {a b : Fin k} {v x : V} (hva : Misses ends s c v a)
    (hvb : Misses ends s c v b) (hr : (kempeGraph ends s c a b).Reachable v x) : x = v := by
  obtain ⟨W⟩ := hr
  cases W with
  | nil => rfl
  | cons h _ =>
    exfalso
    obtain ⟨-, i, hi, hcol, hends⟩ := h
    have hI : Incident ends i v := by
      rcases hends with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    rcases hcol with h | h
    · exact hva i hi hI h
    · exact hvb i hi hI h

/-- **No exits when a vertex misses both colours**, given exit uniqueness. -/
theorem no_exit_of_isolated (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {W : Finset V} (hel : Elementary ends s c W) {γ' β : Fin k} (hγβ : γ' ≠ β) {z : V}
    (hzW : z ∈ W) (hzγ : Misses ends s c z γ') (hzβ : Misses ends s c z β)
    (hI : ∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ), IsExit ends s c γ' β W x₁ g₁ m₁ →
      IsExit ends s c γ' β W x₂ g₂ m₂ → x₁ m₁ = x₂ m₂)
    {x : ℕ → V} {g : ℕ → ι} {M : ℕ} (hE : IsExit ends s c γ' β W x g M) : False := by
  obtain ⟨hi, hI', hcol⟩ := hE.last_edge
  obtain ⟨z₂, hz₂a, hz₂m, hrz₂⟩ := exists_other_end hc hloop hγβ hE.last hi hI' hcol
  by_cases hz₂W : z₂ ∈ W
  · have hz₂z : z₂ = z := by
      by_contra hne
      rcases hz₂m with h | h
      · exact hel z₂ hz₂W z hzW hne γ' h hzγ
      · exact hel z₂ hz₂W z hzW hne β h hzβ
    rw [hz₂z] at hrz₂
    have hxz := reachable_eq_of_misses_both hzγ hzβ hrz₂.symm
    exact hE.out M hE.one_le le_rfl (by rw [hxz]; exact hzW)
  · obtain ⟨x', g', m', hE', hxm'⟩ := exists_exit_of_reachable
      (hrz₂.symm.trans (hE.path.reachable M le_rfl).symm) hE.start hz₂W hz₂m
    exact hz₂a (hxm'.symm.trans (hI _ _ _ _ _ _ hE' hE))

set_option maxHeartbeats 4000000 in
/-- **Jing's Claim 5.9, Case II** (`q > 0`). -/
theorem AState.claim59_pos (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) (hq : 0 < q) (hP : P = pb q + 1)
    {α : Fin k} (hαα₀ : α ≠ α₀) {v : V} (hv : v ∈ TV (L m) y (P - 1))
    (hvα : Misses ends s c v α) (hyα : Misses ends s c (y P) α) : False := by
  have hc := S.base.proper
  have hLow := S.hier.low
  have hP1 : P - 1 = pb q := by omega
  rw [hP1] at hv
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hpos : 1 ≤ pb (q' + 1) := by
    have h0 := hLow.zero
    have h1 := hLow.pb_mono (i := 0) (j := q') (Nat.zero_le _) (by omega)
    have h2 := hLow.lt q' (Nat.lt_succ_self q')
    omega
  set U := TV (L m) y (pb (q' + 1)) with hU
  have hxeL : (ends e).1 ∈ L m :=
    S.base.stage_sub (endsSet_subset_stage n (by simp [endsSet]))
  have hxeU : (ends e).1 ∈ U := base_subset_TV _ hxeL
  have hxeγ := S.base.gmiss
  have hγα₀ := S.base.gne
  have hUP : U ⊆ TV (L m) y (P - 1) := by rw [hP1]
  have hyU : y P ∉ U := by
    have := S.hier.new_all (by omega) le_rfl
    rwa [hP1] at this
  -- the entering edge `f P` and its colour `β`
  have hfmem : f P ∈ s := S.hier.top.mem P (by omega) le_rfl
  obtain ⟨u, huU', hJ⟩ := S.hier.top.joins P (by omega) le_rfl
  have huU : u ∈ U := by rwa [hP1] at huU'
  obtain ⟨vβ, hvβ', hvββ⟩ := S.hier.top.taa P (by omega) le_rfl (by omega)
  have hvβU : vβ ∈ U := by rwa [hP1] at hvβ'
  set β := c (f P) with hβdef
  have hbd : IsBoundary ends U (f P) := hJ.symm.isBoundary huU hyU
  have hG := hLow.closed q' (Nat.lt_succ_self q') (f P) hfmem hbd ⟨vβ, hvβU, hvββ⟩
  obtain ⟨hβα₀, hβγ, -⟩ :=
    (hLow.lvl q' (Nat.lt_succ_self q')).gamOf (hG.mono (TV_mono (hLow.lt q' (by omega)).le))
  have hβα : β ≠ α := fun h => hyα (f P) hfmem hJ.incident_left h
  -- a state with `γ` missing at `y P`, the edge `f P` unchanged
  obtain ⟨c', S', hm', hyγ', hfP'⟩ : ∃ c' : ι → Fin k,
      AState ends s e n c' α₀ γ δ L w m y f pb Γ (q' + 1) P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) ∧
      Misses ends s c' (y P) γ ∧ c' (f P) = β := by
    by_cases hyγ : Misses ends s c (y P) γ
    · exact ⟨c, S, fun _ _ _ => Iff.rfl, hyγ, rfl⟩
    have hγα : γ ≠ α := fun h => hyγ (h ▸ hyα)
    have hγedge : ∃ i ∈ s, Incident ends i (y P) ∧ c i = γ := by
      unfold Misses at hyγ
      push Not at hyγ
      exact hyγ
    obtain ⟨i₀, hi₀, hIy, hci₀⟩ := hγedge
    obtain ⟨X, Xg, MX, hM1, hX, hX0, hXM⟩ :=
      exists_path_from hc G.hloop hγα (Or.inr hyα) hi₀ hIy (Or.inl hci₀)
    have hX0' : MissAB ends s c γ α (X 0) := by rw [hX0]; exact Or.inr hyα
    have hK : KempeClosed ends s c γ α (pathSet X MX) := hX.kempeClosed hc hM1 hX0' hXM
    have hyX : y P ∈ pathSet X MX := mem_pathSet.mpr ⟨0, Nat.zero_le _, hX0⟩
    have helU : Elementary ends s c U := fun a ha b hb => S.el a (hUP ha) b (hUP hb)
    have hFq : FirstE c (δ n) (w m) y f (pb (q' + 1)) := fun h1 => S.first (by omega)
    have hR := claim56_low G hI hmM S.base hLow hFq helU hγα hxeU hv hxeγ hvα
      (fun j _ _ => base_subset_TV _ hxeL)
    have hm := chain_last_avoids S (hUP hxeU) (hUP hv) hxeγ hvα hR hX hX0 (Or.inr hyα)
    have hclγ := hLow.closed_γ S.base.closed S.base.exγL (le_refl (q' + 1))
    have huniq := hI (q' + 1) le_rfl c α₀ γ δ L w m y f pb Γ hmM S.base hLow hFq γ α hγα₀
      ⟨_, hxeU, hxeγ⟩ hclγ
    have hnr : ¬ (kempeGraph ends s c γ α).Reachable (y P) (ends e).1 := fun hr =>
      (hm _ (hUP hxeU) (KempeClosed.mem_of_reachable hK hyX hr)).1 hxeγ
    have havoid := chain_avoids_of_uniq hc G.hloop helU hγα hxeU hxeγ huniq hyU
      (Or.inr hyα) hnr
    have hdisj : ∀ l ≤ MX, X l ∉ U := fun l hl h =>
      havoid _ h (by have := hX.reachable l hl; rwa [hX0] at this)
    have hfP : kempeSwap ends c γ α (pathSet X MX) (f P) = c (f P) :=
      kempeSwap_eq_of_ne (fun h => hβγ h) (fun h => hβα h)
    obtain ⟨Sπ, hm''⟩ := S.swap_out G hγα hX hM1 hX0' hXM hm (i₀ := P) (by omega)
      (fun h => absurd h (lt_irrefl P)) (fun h => absurd h (lt_irrefl P))
      (fun i h1 h2 => by rw [show i = P by omega]; exact hfP)
      (fun h => absurd h (lt_irrefl P)) le_rfl (Or.inl rfl) hγα₀ ⟨_, hxeU, hxeγ⟩ hdisj
      (fun j h1 h2 => absurd h2 (by omega)) (fun i h1 h2 => absurd h2 (by omega))
    refine ⟨_, Sπ, hm'', ?_, hfP⟩
    have h2 := misses_kempeSwap_of_mem_iff hK hyX γ
    rw [Equiv.swap_apply_left] at h2
    exact h2.mpr hyα
  -- the exit path `u, y P` of `U` for `γ`/`β` under `c'`
  have hc' := S'.base.proper
  have hLow' := S'.hier.low
  have helU' : Elementary ends s c' U := fun a ha b hb => S'.el a (hUP ha) b (hUP hb)
  have hFq' : FirstE c' (δ n) (w m) y f (pb (q' + 1)) := fun h1 => S'.first (by omega)
  have hxeγ' : Misses ends s c' (ends e).1 γ := (hm' _ (hUP hxeU) γ).mpr hxeγ
  have hvβ' : Misses ends s c' vβ β := (hm' _ (hUP hvβU) β).mpr hvββ
  have hclγ' := hLow'.closed_γ S'.base.closed S'.base.exγL (le_refl (q' + 1))
  have huniq' := hI (q' + 1) le_rfl c' α₀ γ δ L w m y f pb Γ hmM S'.base hLow' hFq' γ β
    hγα₀ ⟨_, hxeU, hxeγ'⟩ hclγ'
  have huy : u ≠ y P := fun h => hyU (h ▸ huU)
  set x : ℕ → V := fun i => if i = 0 then u else y P with hxdef
  have hx0 : x 0 = u := if_pos rfl
  have hx1 : x 1 = y P := if_neg one_ne_zero
  have hE : IsExit ends s c' γ β U x (fun _ => f P) 1 := by
    refine ⟨le_rfl, ⟨?_, fun l _ _ => hfmem, fun l h1 h2 => Or.inr hfP', fun l h1 h2 => ?_⟩,
      by rw [hx0]; exact huU, fun l h1 h2 => ?_, by rw [hx1]; exact Or.inl hyγ'⟩
    · intro a ha b hb hab
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
      · rfl
      · rw [hx0, hx1] at hab; exact absurd hab huy
      · rw [hx0, hx1] at hab; exact absurd hab.symm huy
      · rfl
    · obtain rfl : l = 1 := by omega
      show Joins ends (f P) (x 1) (x (1 - 1))
      rw [Nat.sub_self, hx0, hx1]; exact hJ
    · obtain rfl : l = 1 := by omega
      rw [hx1]; exact hyU
  by_cases hxeβ : Misses ends s c' (ends e).1 β
  · exact no_exit_of_isolated hc' G.hloop helU' (Ne.symm hβγ) hxeU hxeγ' hxeβ huniq' hE
  · exact no_exit_of_both_missing hc' G.hloop helU' (Ne.symm hβγ) hxeU hvβU hxeγ' hvβ' hxeβ
      huniq' hE

end GoldbergSeymour

-- Source module GoldbergSeymour.HierAStep
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# One step of Jing's Statement A, given Cases 2 and 3

`astep`: the lexicographic induction step of Statement A, assuming the remaining cases of Jing
(`CaseRest`: the path number of the top is at least `2` and the top is not a path from one
vertex earlier). Its proof:

* if the top is empty, the tree is the level `U_q`, elementary by Statement A for fewer levels
  (or by the elementarity of the base level when `q = 0`);
* otherwise a non-elementary tree gives a state and a common colour (`AIH.state`); by Claim 5.8
  the colour may be taken different from `α₀`, by Claim 5.9 the top has at least two vertices;
* if the top is a path from one vertex earlier, the induction hypothesis applies; if the top is
  a path from its first vertex, Case 1 (`AState.case1`) gives a contradiction; otherwise
  `CaseRest` does.

`stmtA_of_rest`: hence Statement A for `q` levels, given `CaseRest` at every step.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι}

/-- Jing's Cases 2 and 3 (path number at least `2`, minimal). -/
def CaseRest (ends : ι → V × V) (s : Finset ι) (e : ι) (k n M q j d : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (α₀ γ : Fin k) (δ : ℕ → Fin k) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ)
    (y : ℕ → V) (f : ℕ → ι) (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k)) (P : ℕ), m ≤ M →
    (∀ c' : ι → Fin k, Base ends s c' e α₀ γ δ n L w m → Elementary ends s c' (L m)) →
    AState ends s e n c α₀ γ δ L w m y f pb Γ q P → P = pb q + d → pb q + 2 ≤ j →
    j ≤ P → PathTop ends y f j P → ¬ Joins ends (f j) (y j) (y (j - 1)) →
    ∀ α : Fin k, α ≠ α₀ → ∀ v ∈ TV (L m) y (P - 1), Misses ends s c v α →
    Misses ends s c (y P) α → False

/-- Elementarity of the base levels for all base colourings. -/
def BaseElem (ends : ι → V × V) (s : Finset ι) (e : ι) (k n M : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (α₀ γ : Fin k) (δ : ℕ → Fin k) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ),
    m ≤ M → Base ends s c e α₀ γ δ n L w m → Elementary ends s c (L m)

set_option maxHeartbeats 4000000 in
/-- **One step of Statement A.** -/
theorem astep (G : GSCtx ends s e k n) {M q j d : ℕ} (hI : ∀ j' ≤ q, StmtI ends s e k n M j')
    (hAprev : ∀ q' < q, StmtA ends s e k n M q') (hBE : BaseElem ends s e k n M)
    (hIH : AIH ends s e k n M q j d) (hrest : CaseRest ends s e k n M q j d) :
    AStep ends s e k n M q j d := by
  intro c α₀ γ δ L w m y f pb Γ P hmM hB helB H hF hPd hj hjP hpath
  have hBL : ∀ c' : ι → Fin k, Base ends s c' e α₀ γ δ n L w m → Elementary ends s c' (L m) :=
    fun c' hB' => hBE c' α₀ γ δ L w m hmM hB'
  -- the empty top
  by_cases hd0 : d = 0
  · subst hd0
    rw [Nat.add_zero] at hPd
    subst hPd
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rw [H.low.zero, TV_zero]; exact helB
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      exact hAprev q' (by omega) c α₀ γ δ L w m y f pb Γ (pb (q' + 1)) hmM hB H.low.isHier hF
  by_contra hnot
  obtain ⟨S, α, v, hv, hvα, hyα⟩ := hIH.state hmM hB helB H hF hPd hj hjP hpath (by omega) hnot
  have hxeP : (ends e).1 ∈ TV (L m) y (P - 1) :=
    base_subset_TV _ (hB.stage_sub (endsSet_subset_stage n (by simp [endsSet])))
  -- Claim 5.8: a common colour different from `α₀`
  obtain ⟨c₁, α₁, v₁, S₁, hα₁, hv₁, hv₁α, hyα₁⟩ : ∃ (c₁ : ι → Fin k) (α₁ : Fin k) (v₁ : V),
      AState ends s e n c₁ α₀ γ δ L w m y f pb Γ q P ∧ α₁ ≠ α₀ ∧
      v₁ ∈ TV (L m) y (P - 1) ∧ Misses ends s c₁ v₁ α₁ ∧ Misses ends s c₁ (y P) α₁ := by
    by_cases hαα₀ : α = α₀
    · subst hαα₀
      obtain ⟨c', S', -, hxe, hyγ⟩ := S.claim58 G hI hmM hyα
      exact ⟨c', γ, _, S', hB.gne, hxeP, hxe, hyγ⟩
    · exact ⟨c, α, v, S, hαα₀, hv, hvα, hyα⟩
  -- Claim 5.9: at least two top vertices
  have h2 : pb q + 2 ≤ P := by
    by_contra hlt
    have hP1 : P = pb q + 1 := by have := S₁.lt; omega
    rcases Nat.eq_zero_or_pos q with hq0 | hq
    · subst hq0
      exact S₁.claim59_zero G hP1 hα₁ hv₁ hv₁α hyα₁
    · exact S₁.claim59_pos G hI hmM hq hP1 hα₁ hv₁ hv₁α hyα₁
  -- Case 1
  by_cases hj1 : j ≤ pb q + 1
  · exact S₁.case1 G hI hmM hIH hBL hPd hj hj1 hjP hpath h2 hα₁ hv₁ hv₁α hyα₁
  -- the top is a path from `y (j - 1)`: induction hypothesis
  by_cases hJ : Joins ends (f j) (y j) (y (j - 1))
  · have hpath' : PathTop ends y f (j - 1) P := by
      intro l h1 h2'
      rcases Nat.eq_or_lt_of_le (show j ≤ l by omega) with rfl | hlt
      · exact hJ
      · exact hpath l hlt h2'
    have hel := hIH.1 (j - 1) (by omega) d c₁ α₀ γ δ L w m y f pb Γ P hmM S₁.base
      (hBL c₁ S₁.base) S₁.hier S₁.first hPd (by omega) (by omega) hpath'
    have hyPP : y P ∈ TV (L m) y P := mem_TV_self (by omega) le_rfl
    have hvne : v₁ ≠ y P := fun h => S₁.hier.new_all (by omega) le_rfl (h ▸ hv₁)
    exact hel v₁ (TV_mono (by omega) hv₁) (y P) hyPP hvne α₁ hv₁α hyα₁
  -- Cases 2 and 3
  exact hrest c₁ α₀ γ δ L w m y f pb Γ P hmM hBL S₁ hPd (by omega) hjP hpath hJ α₁ hα₁ v₁ hv₁
    hv₁α hyα₁

/-- **Statement A for `q` levels**, given Cases 2 and 3 at every step. -/
theorem stmtA_of_rest (G : GSCtx ends s e k n) {M q : ℕ}
    (hI : ∀ j' ≤ q, StmtI ends s e k n M j') (hAprev : ∀ q' < q, StmtA ends s e k n M q')
    (hBE : BaseElem ends s e k n M)
    (hrest : ∀ j d, AIH ends s e k n M q j d → CaseRest ends s e k n M q j d) :
    StmtA ends s e k n M q := by
  intro c α₀ γ δ L w m y f pb Γ P hmM hB H hF
  exact stmtA_of_steps (fun j d hIH => astep G hI hAprev hBE hIH (hrest j d hIH))
    c α₀ γ δ L w m y f pb Γ P hmM hB (hBE c α₀ γ δ L w m hmM hB) H hF

end GoldbergSeymour

-- Source module GoldbergSeymour.HierGraft
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Grafting a chain path onto a prefix of the top (Jing's `T′`)

In Claims 5.12 and 5.14 Jing replaces the top `y_1, …, y_P` of a non-elementary tree by
`T′ = T(y_t) ∪ P′`, where `P′` is the piece of an `α`/`β`-chain from `y_P` up to its first vertex
`u` in `T(y_{j-1})`, and `t = j - 1` if `u = y_{j-1}`, else `t = j - 2`. The colours `α`, `β` are
missing in `T(y_{j-2})`, so `T′` is again a hierarchy (TAA and Definition 5 (i)), its top is a path
from `j - 1` on (smaller path index), and it contains `y_P` and a vertex of `T(y_{j-2})` missing
`α`: the induction hypothesis gives a contradiction.

* `IsLvl.graft`, `IsHier.graft`, `pathTop_graft`: the grafted sequence is a hierarchy whose top
  is a path from `t + 1` (from `t` if the chain starts at `y t`).
* `AState.graft_contra`: Jing's contradiction with the minimality of the path index.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

theorem TV_graft_le {B : Finset V} {x : ℕ → V} {t i : ℕ} (h : i ≤ t) :
    TV B (graftV y x t) i = TV B y i :=
  TV_congr fun j _ h2 => graftV_of_le (by omega)

theorem mem_TV_graft {B : Finset V} {x : ℕ → V} {t l : ℕ} {v : V} :
    v ∈ TV B (graftV y x t) (t + l) ↔ v ∈ TV B y t ∨ ∃ i, 1 ≤ i ∧ i ≤ l ∧ x i = v := by
  rw [mem_TV, mem_TV]
  constructor
  · rintro (h | ⟨j, h1, h2, h3⟩)
    · exact Or.inl (Or.inl h)
    · by_cases hjt : j ≤ t
      · rw [graftV_of_le hjt] at h3
        exact Or.inl (Or.inr ⟨j, h1, hjt, h3⟩)
      · rw [graftV_of_gt (by omega)] at h3
        exact Or.inr ⟨j - t, by omega, by omega, h3⟩
  · rintro ((h | ⟨j, h1, h2, h3⟩) | ⟨i, h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, h1, by omega, by rw [graftV_of_le h2]; exact h3⟩
    · exact Or.inr ⟨t + i, by omega, by omega, by
        rw [graftV_of_gt (by omega), Nat.add_sub_cancel_left]; exact h3⟩

omit [Fintype ι] in
/-- **Grafting a chain path onto a prefix of a level.** -/
theorem IsLvl.graft {Dn : Finset (Fin k)} {B : Finset V} {a t : ℕ}
    {G : Fin k → Finset (Fin k)} (h : IsLvl ends s c α₀ γ Dn B y f a P G) (hat : a ≤ t)
    (htP : t ≤ P) {α β : Fin k} (hα : ∃ v ∈ TV B y t, Misses ends s c v α)
    (hβ : ∃ v ∈ TV B y t, Misses ends s c v β)
    (hαu : ∀ d, Dang ends s c Dn (TV B y a) d → α ∈ G d → ∃ v ∈ TV B y t, Misses ends s c v d)
    (hβu : ∀ d, Dang ends s c Dn (TV B y a) d → β ∈ G d → ∃ v ∈ TV B y t, Misses ends s c v d)
    {x : ℕ → V} {g : ℕ → ι} {M : ℕ} (hP : IsChainPath ends s c α β x g M)
    (hx0 : x 0 ∈ TV B y t) (hout : ∀ l, 1 ≤ l → l ≤ M → x l ∉ TV B y t) :
    IsLvl ends s c α₀ γ Dn B (graftV y x t) (graftE f g t) a (t + M) G := by
  have h0 : IsLvl ends s c α₀ γ Dn B (graftV y x t) (graftE f g t) a t G :=
    (h.take hat htP).congr_seq (fun j _ hj => graftV_of_le hj) (fun j _ hj => graftE_of_le hj)
  have hTVt : ∀ i, t ≤ i → TV B y t ⊆ TV B (graftV y x t) i := fun i hi => by
    rw [← TV_graft_le (x := x) (le_refl t)]; exact TV_mono hi
  have hTVa : TV B (graftV y x t) a = TV B y a := TV_graft_le hat
  have hcol : ∀ i, t < i → i ≤ t + M → (c (graftE f g t i) = α ∨ c (graftE f g t i) = β) :=
    fun i h1 h2 => by rw [graftE_of_gt h1]; exact hP.col (i - t) (by omega) (by omega)
  refine ⟨by omega, h0.gsub, h0.gcard, h0.gdisj, fun i h1 h2 => ?_, fun i h1 h2 => ?_,
    fun i h1 h2 => ?_, fun i h1 h2 h3 => ?_, fun i h1 h2 d hd hG => ?_⟩
  · by_cases hit : i ≤ t
    · exact h0.mem i h1 hit
    · rw [graftE_of_gt (by omega)]; exact hP.mem (i - t) (by omega) (by omega)
  · by_cases hit : i ≤ t
    · exact h0.new i h1 hit
    · rw [graftV_of_gt (by omega)]
      intro hmem
      rw [show i - 1 = t + (i - 1 - t) by omega, mem_TV_graft] at hmem
      rcases hmem with hm | ⟨i', h1', h2', h3'⟩
      · exact hout (i - t) (by omega) (by omega) hm
      · have := hP.inj i' (by omega) (i - t) (by omega) h3'
        omega
  · by_cases hit : i ≤ t
    · exact h0.joins i h1 hit
    · have hJ := hP.joins (i - t) (by omega) (by omega)
      rw [graftE_of_gt (by omega), graftV_of_gt (by omega)]
      by_cases hi1 : i = t + 1
      · subst hi1
        refine ⟨x 0, hTVt _ (by omega) hx0, ?_⟩
        simpa using hJ
      · refine ⟨graftV y x t (i - 1), mem_TV_self (by omega) le_rfl, ?_⟩
        rw [graftV_of_gt (by omega), show i - 1 - t = i - t - 1 by omega]
        exact hJ
  · by_cases hit : i ≤ t
    · exact h0.taa i h1 hit h3
    · rcases hcol i (by omega) h2 with hc | hc <;> rw [hc]
      · obtain ⟨v, hv, hmv⟩ := hα
        exact ⟨v, hTVt _ (by omega) hv, hmv⟩
      · obtain ⟨v, hv, hmv⟩ := hβ
        exact ⟨v, hTVt _ (by omega) hv, hmv⟩
  · by_cases hit : i ≤ t
    · exact h0.use i h1 hit d hd hG
    · rw [hTVa] at hd
      rcases hcol i (by omega) h2 with hc | hc <;> rw [hc] at hG
      · obtain ⟨v, hv, hmv⟩ := hαu d hd hG
        exact ⟨v, hTVt _ (by omega) hv, hmv⟩
      · obtain ⟨v, hv, hmv⟩ := hβu d hd hG
        exact ⟨v, hTVt _ (by omega) hv, hmv⟩

omit [Fintype ι] in
/-- **Grafting a chain path onto a prefix of the top of a hierarchy.** -/
theorem IsHier.graft {Dn : Finset (Fin k)} {B : Finset V}
    (H : IsHier ends s c α₀ γ Dn B y f pb Γ q P) {t : ℕ} (ht : pb q ≤ t) (htP : t ≤ P)
    {α β : Fin k} (hα : ∃ v ∈ TV B y t, Misses ends s c v α)
    (hβ : ∃ v ∈ TV B y t, Misses ends s c v β)
    (hαu : ∀ d, Dang ends s c Dn (TV B y (pb q)) d → α ∈ Γ q d →
      ∃ v ∈ TV B y t, Misses ends s c v d)
    (hβu : ∀ d, Dang ends s c Dn (TV B y (pb q)) d → β ∈ Γ q d →
      ∃ v ∈ TV B y t, Misses ends s c v d)
    {x : ℕ → V} {g : ℕ → ι} {M : ℕ} (hP : IsChainPath ends s c α β x g M)
    (hx0 : x 0 ∈ TV B y t) (hout : ∀ l, 1 ≤ l → l ≤ M → x l ∉ TV B y t) :
    IsHier ends s c α₀ γ Dn B (graftV y x t) (graftE f g t) pb Γ q (t + M) := by
  refine ⟨H.low.congr_seq (fun i _ h2 => graftV_of_le (by omega))
    (fun i _ h2 => graftE_of_le (by omega)),
    H.top.graft ht htP hα hβ hαu hβu hP hx0 hout, fun j hj => ?_⟩
  have h1 : pb j ≤ pb q := H.low.pb_mono (i := j) (j := q) (by omega) le_rfl
  have h2 : pb (j + 1) = pb q := by rw [hj]
  rw [TV_graft_le (by omega), TV_graft_le (by omega)]
  exact H.fresh j hj

omit [DecidableEq V] [Fintype V] [Fintype ι] in
/-- The grafted top is a path from `t + 1` on, and from `t` on if the chain starts at `y t`. -/
theorem pathTop_graft {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {M t : ℕ}
    (hP : IsChainPath ends s c α β x g M) :
    PathTop ends (graftV y x t) (graftE f g t) (t + 1) (t + M) ∧
      (x 0 = y t → PathTop ends (graftV y x t) (graftE f g t) t (t + M)) := by
  have hmain : ∀ l, t + 1 < l → l ≤ t + M →
      Joins ends (graftE f g t l) (graftV y x t l) (graftV y x t (l - 1)) := by
    intro l h1 h2
    have hJ := hP.joins (l - t) (by omega) (by omega)
    rw [graftE_of_gt (by omega), graftV_of_gt (by omega), graftV_of_gt (by omega),
      show l - 1 - t = l - t - 1 by omega]
    exact hJ
  refine ⟨hmain, fun hx0 l h1 h2 => ?_⟩
  by_cases hl : l = t + 1
  · subst hl
    have hJ := hP.joins 1 le_rfl (by omega)
    rw [graftE_of_gt (by omega), graftV_of_gt (by omega), Nat.add_sub_cancel,
      graftV_of_le le_rfl, Nat.add_sub_cancel_left, ← hx0]
    simpa using hJ
  · exact hmain l (by omega) h2

/-- **Jing's `T′` (Claims 5.12, 5.14).** In a state whose top is a path from `j` on, let `a` be
missing at `y P` and `a`, `b` be missing in `T(y_{j-2})`, with Definition 5 (i) for `a` and `b`
relative to `T(y_{j-2})`. Then the `a`/`b`-chain of `y P` does not meet `T(y_{j-1})`. -/
theorem AState.graft_contra {M j d : ℕ} (hIH : AIH ends s e k n M q j d) (hmM : m ≤ M)
    (helB : Elementary ends s c (L m)) (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hj2 : pb q + 2 ≤ j) (hjP : j ≤ P) {a b : Fin k} (hya : Misses ends s c (y P) a)
    (ha : ∃ v ∈ TV (L m) y (j - 2), Misses ends s c v a)
    (hb : ∃ v ∈ TV (L m) y (j - 2), Misses ends s c v b)
    (hau : ∀ d, Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → a ∈ Γ q d →
      ∃ v ∈ TV (L m) y (j - 2), Misses ends s c v d)
    (hbu : ∀ d, Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → b ∈ Γ q d →
      ∃ v ∈ TV (L m) y (j - 2), Misses ends s c v d)
    {z : V} (hz : z ∈ TV (L m) y (j - 1)) (hr : (kempeGraph ends s c a b).Reachable (y P) z) :
    False := by
  have hyP : y P ∉ TV (L m) y (j - 1) := fun h =>
    S.hier.top.new P S.lt le_rfl (TV_mono (by omega) h)
  obtain ⟨W⟩ := hr
  obtain ⟨x, g, M', hM1, hPc, hx0, hxm, hout⟩ :=
    exists_chainPath (↑(TV (L m) y (j - 1)) : Set V) W (Finset.mem_coe.mpr hz)
      (fun h => hyP (Finset.mem_coe.mp h))
  have hx0' : x 0 ∈ TV (L m) y (j - 1) := Finset.mem_coe.mp hx0
  have hout' : ∀ l, 1 ≤ l → l ≤ M' → x l ∉ TV (L m) y (j - 1) := fun l h1 h2 h =>
    hout l h1 h2 (Finset.mem_coe.mpr h)
  -- the core argument, for `t ∈ {j - 2, j - 1}` with `1 ≤ t`
  have core : ∀ t, j - 2 ≤ t → t ≤ j - 1 → 1 ≤ t → x 0 ∈ TV (L m) y t →
      PathTop ends (graftV y x t) (graftE f g t) (j - 1) (t + M') → False := by
    intro t ht1 ht2 ht0 hx0t hpath
    have hsub : TV (L m) y (j - 2) ⊆ TV (L m) y t := TV_mono ht1
    have H' := S.hier.graft (t := t) (by omega) (by omega)
      (by obtain ⟨v, hv, h⟩ := ha; exact ⟨v, hsub hv, h⟩)
      (by obtain ⟨v, hv, h⟩ := hb; exact ⟨v, hsub hv, h⟩)
      (fun d hd hG => by obtain ⟨v, hv, h⟩ := hau d hd hG; exact ⟨v, hsub hv, h⟩)
      (fun d hd hG => by obtain ⟨v, hv, h⟩ := hbu d hd hG; exact ⟨v, hsub hv, h⟩)
      hPc hx0t (fun l h1 h2 h => hout' l h1 h2 (TV_mono ht2 h))
    have hF' : FirstE c (δ n) (w m) (graftV y x t) (graftE f g t) (t + M') := fun _ => by
      rw [graftV_of_le ht0, graftE_of_le ht0]; exact S.first (by have := S.lt; omega)
    have hel := hIH.1 (j - 1) (by omega) (t + M' - pb q) c α₀ γ δ L w m (graftV y x t)
      (graftE f g t) pb Γ (t + M') hmM S.base helB H' hF' (by omega) (by omega) (by omega) hpath
    obtain ⟨v, hv, hva⟩ := ha
    have hv' : v ∈ TV (L m) (graftV y x t) (t + M') := by
      rw [mem_TV_graft]; exact Or.inl (hsub hv)
    have hyP' : y P ∈ TV (L m) (graftV y x t) (t + M') := by
      rw [mem_TV_graft]; exact Or.inr ⟨M', hM1, le_rfl, hxm⟩
    have hne : v ≠ y P := fun h => hyP (TV_mono (by omega) (h ▸ hv))
    exact hel v hv' (y P) hyP' hne a hva hya
  by_cases hu : x 0 = y (j - 1)
  · exact core (j - 1) (by omega) le_rfl (by omega) hx0' ((pathTop_graft hPc).2 hu)
  · have hx0'' : x 0 ∈ TV (L m) y (j - 2) := by
      rcases mem_TV.mp hx0' with h | ⟨i, h1, h2, h3⟩
      · exact mem_TV.mpr (Or.inl h)
      · have hi : i ≠ j - 1 := fun h => hu (h ▸ h3.symm)
        exact mem_TV.mpr (Or.inr ⟨i, h1, by omega, h3⟩)
    by_cases ht0 : 1 ≤ j - 2
    · exact core (j - 2) le_rfl (by omega) ht0 hx0''
        (by have := (pathTop_graft (t := j - 2) (f := f) (y := y) hPc).1
            rwa [show j - 2 + 1 = j - 1 by omega] at this)
    · -- `j - 2 = 0`: the chain leaves the closed base `L m` along a colour missing there
      have hj0 : j - 2 = 0 := by omega
      rw [hj0, TV_zero] at hx0''
      have hJ := hPc.joins 1 le_rfl hM1
      have hx1 : x 1 ∉ L m := fun h => hout' 1 le_rfl hM1 (base_subset_TV _ h)
      have hbd : IsBoundary ends (L m) (g 1) := Joins.isBoundary (by simpa using hJ.symm) hx0'' hx1
      rcases hPc.col 1 le_rfl hM1 with hc | hc
      · obtain ⟨v, hv, hmv⟩ := ha
        rw [hj0, TV_zero] at hv
        exact S.base.closed (g 1) (hPc.mem 1 le_rfl hM1) hbd v hv (hc ▸ hmv)
      · obtain ⟨v, hv, hmv⟩ := hb
        rw [hj0, TV_zero] at hv
        exact S.base.closed (g 1) (hPc.mem 1 le_rfl hM1) hbd v hv (hc ▸ hmv)

end GoldbergSeymour

-- Source module GoldbergSeymour.HierReorder
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The tree sequences `T⁻` and `T*` of Jing's Case 2

When the last edge `f P` does not join `y P` and `y (P - 1)`, Jing uses

* `T⁻`: the sequence without `y (P - 1)` (`dropY`, `dropF`, length `P - 1`);
* `T*`: the sequence with the last two vertices exchanged (`swapY`, `swapF`, length `P`).

`IsHier.drop` and `IsHier.swap`: both are hierarchies with the same levels, provided the colour
`θ = c (f P)` is missing before `y (P - 1)` and every dangerous colour for which `θ` is reserved
is missing before `y (P - 1)` (Definition 5 (i)). `T*` needs `P ≥ 3` (the connecting edge stays
first).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {Dn : Finset (Fin k)} {B : Finset V} {y : ℕ → V} {f : ℕ → ι}
  {α₀ γ : Fin k} {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

/-- `T⁻`: drop the vertex `y (P - 1)`. -/
def dropY (y : ℕ → V) (P : ℕ) : ℕ → V := fun i => if i = P - 1 then y P else y i

/-- `T⁻`: drop the edge `f (P - 1)`. -/
def dropF (f : ℕ → ι) (P : ℕ) : ℕ → ι := fun i => if i = P - 1 then f P else f i

/-- `T*`: exchange the last two vertices. -/
def swapY (y : ℕ → V) (P : ℕ) : ℕ → V :=
  fun i => if i = P - 1 then y P else if i = P then y (P - 1) else y i

/-- `T*`: exchange the last two edges. -/
def swapF (f : ℕ → ι) (P : ℕ) : ℕ → ι :=
  fun i => if i = P - 1 then f P else if i = P then f (P - 1) else f i

omit [Fintype V] in
theorem dropY_lt {i : ℕ} (h : i < P - 1) : dropY y P i = y i := if_neg (by omega)

omit [Fintype V] in
theorem dropY_last : dropY y P (P - 1) = y P := if_pos rfl

omit [Fintype V] in
theorem dropF_lt {i : ℕ} (h : i < P - 1) : dropF f P i = f i := if_neg (by omega)

omit [Fintype V] in
theorem dropF_last : dropF f P (P - 1) = f P := if_pos rfl

omit [Fintype V] in
theorem swapY_lt {i : ℕ} (h : i < P - 1) : swapY y P i = y i := by
  unfold swapY; rw [if_neg (by omega), if_neg (by omega)]

omit [Fintype V] in
theorem swapY_pm1 (hP : 1 ≤ P) : swapY y P (P - 1) = y P := if_pos rfl

omit [Fintype V] in
theorem swapY_p (hP : 1 ≤ P) : swapY y P P = y (P - 1) := by
  unfold swapY; rw [if_neg (by omega), if_pos rfl]

omit [Fintype V] in
theorem swapF_lt {i : ℕ} (h : i < P - 1) : swapF f P i = f i := by
  unfold swapF; rw [if_neg (by omega), if_neg (by omega)]

omit [Fintype V] in
theorem swapF_pm1 (hP : 1 ≤ P) : swapF f P (P - 1) = f P := if_pos rfl

omit [Fintype V] in
theorem swapF_p (hP : 1 ≤ P) : swapF f P P = f (P - 1) := by
  unfold swapF; rw [if_neg (by omega), if_pos rfl]

theorem TV_dropY_lt {i : ℕ} (h : i < P - 1) : TV B (dropY y P) i = TV B y i :=
  TV_congr fun l _ h2 => dropY_lt (by omega)

theorem TV_dropY_last (hP : 2 ≤ P) :
    TV B (dropY y P) (P - 1) = insert (y P) (TV B y (P - 2)) := by
  obtain ⟨P', hP'⟩ : ∃ P', P - 1 = P' + 1 := ⟨P - 2, by omega⟩
  rw [hP', TV_succ, ← hP', dropY_last, show P - 2 = P' by omega, TV_dropY_lt (by omega)]

theorem TV_swapY_lt {i : ℕ} (h : i < P - 1) : TV B (swapY y P) i = TV B y i :=
  TV_congr fun l _ h2 => swapY_lt (by omega)

theorem TV_swapY_pm1 (hP : 2 ≤ P) :
    TV B (swapY y P) (P - 1) = insert (y P) (TV B y (P - 2)) := by
  obtain ⟨P', hP'⟩ : ∃ P', P - 1 = P' + 1 := ⟨P - 2, by omega⟩
  rw [hP', TV_succ, ← hP', swapY_pm1 (by omega), show P - 2 = P' by omega,
    TV_swapY_lt (by omega)]

theorem TV_swapY_p (hP : 2 ≤ P) : TV B (swapY y P) P = TV B y P := by
  obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
  have h1 : TV B (swapY y (P' + 1)) (P' + 1) =
      insert (y P') (insert (y (P' + 1)) (TV B y (P' - 1))) := by
    rw [TV_succ, swapY_p (by omega), Nat.add_sub_cancel]
    have h := TV_swapY_pm1 (B := B) (y := y) (P := P' + 1) hP
    rw [Nat.add_sub_cancel, show P' + 1 - 2 = P' - 1 by omega] at h
    rw [h]
  have h2 : TV B y (P' + 1) = insert (y (P' + 1)) (insert (y P') (TV B y (P' - 1))) := by
    obtain ⟨P'', rfl⟩ : ∃ P'', P' = P'' + 1 := ⟨P' - 1, by omega⟩
    rw [TV_succ, TV_succ, Nat.add_sub_cancel]
  rw [h1, h2, Finset.insert_comm]

/-- The data of the last two steps of a level that allow dropping or exchanging them. -/
structure LastTwo (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (Dn : Finset (Fin k))
    (B : Finset V) (y : ℕ → V) (f : ℕ → ι) (a P : ℕ) (G : Fin k → Finset (Fin k)) : Prop where
  lo : a + 2 ≤ P
  notj : ¬ Joins ends (f P) (y P) (y (P - 1))
  taa : ∃ v ∈ TV B y (P - 2), Misses ends s c v (c (f P))
  use : ∀ d, Dang ends s c Dn (TV B y a) d → c (f P) ∈ G d →
    ∃ v ∈ TV B y (P - 2), Misses ends s c v d

/-- The last edge joins `y P` to a vertex before `y (P - 1)`. -/
theorem IsLvl.last_joins {a : ℕ} {G : Fin k → Finset (Fin k)}
    (h : IsLvl ends s c α₀ γ Dn B y f a P G) (hl : LastTwo ends s c Dn B y f a P G) :
    ∃ u ∈ TV B y (P - 2), Joins ends (f P) (y P) u := by
  obtain ⟨u, hu, hJ⟩ := h.joins P (by have := hl.lo; omega) le_rfl
  refine ⟨u, ?_, hJ⟩
  have hTV : TV B y (P - 1) = insert (y (P - 1)) (TV B y (P - 2)) := by
    obtain ⟨P', hP'⟩ : ∃ P', P - 1 = P' + 1 := ⟨P - 2, by have := hl.lo; omega⟩
    rw [hP', TV_succ, show P - 2 = P' by omega]
  rw [hTV] at hu
  rcases mem_insert.mp hu with h' | h'
  · exact absurd (h' ▸ hJ) hl.notj
  · exact h'

/-- **`T⁻` is a level.** -/
theorem IsLvl.drop {a : ℕ} {G : Fin k → Finset (Fin k)}
    (h : IsLvl ends s c α₀ γ Dn B y f a P G) (hl : LastTwo ends s c Dn B y f a P G) :
    IsLvl ends s c α₀ γ Dn B (dropY y P) (dropF f P) a (P - 1) G := by
  have hlo := hl.lo
  have hTa : TV B (dropY y P) a = TV B y a := TV_dropY_lt (by omega)
  obtain ⟨u, hu, hJ⟩ := h.last_joins hl
  refine ⟨by omega, by rw [hTa]; exact h.gsub, by rw [hTa]; exact h.gcard,
    by rw [hTa]; exact h.gdisj, fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i h1 h2 => ?_,
    fun i h1 h2 h3 => ?_, fun i h1 h2 d hd hG => ?_⟩
  · rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · rw [dropF_last]; exact h.mem P (by omega) le_rfl
    · rw [dropF_lt hlt]; exact h.mem i h1 (by omega)
  · rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · rw [dropY_last, TV_dropY_lt (by omega)]
      exact fun h' => h.new P (by omega) le_rfl (TV_mono (by omega) h')
    · rw [dropY_lt hlt, TV_dropY_lt (by omega)]; exact h.new i h1 (by omega)
  · rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · rw [dropY_last, dropF_last, TV_dropY_lt (by omega), show P - 1 - 1 = P - 2 by omega]
      exact ⟨u, hu, hJ⟩
    · rw [dropY_lt hlt, dropF_lt hlt, TV_dropY_lt (by omega)]; exact h.joins i h1 (by omega)
  · rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · rw [dropF_last, TV_dropY_lt (by omega), show P - 1 - 1 = P - 2 by omega]; exact hl.taa
    · rw [dropF_lt hlt, TV_dropY_lt (by omega)]; exact h.taa i h1 (by omega) h3
  · rw [hTa] at hd
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · rw [dropF_last] at hG
      rw [TV_dropY_lt (by omega), show P - 1 - 1 = P - 2 by omega]; exact hl.use d hd hG
    · rw [dropF_lt hlt] at hG
      rw [TV_dropY_lt (by omega)]; exact h.use i h1 (by omega) d hd hG

/-- **`T*` is a level** (for `P ≥ 3`). -/
theorem IsLvl.swap {a : ℕ} {G : Fin k → Finset (Fin k)}
    (h : IsLvl ends s c α₀ γ Dn B y f a P G) (hl : LastTwo ends s c Dn B y f a P G)
    (h3 : 3 ≤ P) : IsLvl ends s c α₀ γ Dn B (swapY y P) (swapF f P) a P G := by
  have hlo := hl.lo
  have hTa : TV B (swapY y P) a = TV B y a := TV_swapY_lt (by omega)
  obtain ⟨u, hu, hJ⟩ := h.last_joins hl
  have hTm1 := TV_swapY_pm1 (B := B) (y := y) (P := P) (by omega)
  have hnP : y P ∉ TV B y (P - 1) := h.new P (by omega) le_rfl
  have hnP1 : y (P - 1) ∉ TV B y (P - 2) := by
    have := h.new (P - 1) (by omega) (by omega)
    rwa [show P - 1 - 1 = P - 2 by omega] at this
  obtain ⟨u', hu', hJ'⟩ := h.joins (P - 1) (by omega) (by omega)
  rw [show P - 1 - 1 = P - 2 by omega] at hu'
  refine ⟨by omega, by rw [hTa]; exact h.gsub, by rw [hTa]; exact h.gcard,
    by rw [hTa]; exact h.gdisj, fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i h1 h2 => ?_,
    fun i h1 h2 h2' => ?_, fun i h1 h2 d hd hG => ?_⟩
  · rcases Nat.eq_or_lt_of_le h2 with heq | hlt
    · rw [heq, swapF_p (by omega)]; exact h.mem (P - 1) (by omega) (by omega)
    · rcases Nat.eq_or_lt_of_le (show i ≤ P - 1 by omega) with rfl | hlt'
      · rw [swapF_pm1 (by omega)]; exact h.mem P (by omega) le_rfl
      · rw [swapF_lt hlt']; exact h.mem i h1 (by omega)
  · rcases Nat.eq_or_lt_of_le h2 with heq | hlt
    · rw [heq, swapY_p (by omega), hTm1]
      intro h'
      rcases mem_insert.mp h' with h'' | h''
      · exact hnP (h'' ▸ mem_TV_self (by omega) le_rfl)
      · exact hnP1 h''
    · rcases Nat.eq_or_lt_of_le (show i ≤ P - 1 by omega) with rfl | hlt'
      · rw [swapY_pm1 (by omega), TV_swapY_lt (by omega)]
        exact fun h' => hnP (TV_mono (by omega) h')
      · rw [swapY_lt hlt', TV_swapY_lt (by omega)]; exact h.new i h1 (by omega)
  · rcases Nat.eq_or_lt_of_le h2 with heq | hlt
    · rw [heq, swapY_p (by omega), swapF_p (by omega), hTm1]
      exact ⟨u', mem_insert_of_mem hu', hJ'⟩
    · rcases Nat.eq_or_lt_of_le (show i ≤ P - 1 by omega) with rfl | hlt'
      · rw [swapY_pm1 (by omega), swapF_pm1 (by omega), TV_swapY_lt (by omega),
          show P - 1 - 1 = P - 2 by omega]
        exact ⟨u, hu, hJ⟩
      · rw [swapY_lt hlt', swapF_lt hlt', TV_swapY_lt (by omega)]
        exact h.joins i h1 (by omega)
  · rcases Nat.eq_or_lt_of_le h2 with heq | hlt
    · rw [heq, swapF_p (by omega), hTm1]
      obtain ⟨v, hv, hmv⟩ := h.taa (P - 1) (by omega) (by omega) (by omega)
      rw [show P - 1 - 1 = P - 2 by omega] at hv
      exact ⟨v, mem_insert_of_mem hv, hmv⟩
    · rcases Nat.eq_or_lt_of_le (show i ≤ P - 1 by omega) with rfl | hlt'
      · rw [swapF_pm1 (by omega), TV_swapY_lt (by omega), show P - 1 - 1 = P - 2 by omega]
        exact hl.taa
      · rw [swapF_lt hlt', TV_swapY_lt (by omega)]; exact h.taa i h1 (by omega) h2'
  · rw [hTa] at hd
    rcases Nat.eq_or_lt_of_le h2 with heq | hlt
    · rw [heq, swapF_p (by omega)] at hG
      rw [heq, hTm1]
      obtain ⟨v, hv, hmv⟩ := h.use (P - 1) (by omega) (by omega) d hd hG
      rw [show P - 1 - 1 = P - 2 by omega] at hv
      exact ⟨v, mem_insert_of_mem hv, hmv⟩
    · rcases Nat.eq_or_lt_of_le (show i ≤ P - 1 by omega) with rfl | hlt'
      · rw [swapF_pm1 (by omega)] at hG
        rw [TV_swapY_lt (by omega), show P - 1 - 1 = P - 2 by omega]
        exact hl.use d hd hG
      · rw [swapF_lt hlt'] at hG
        rw [TV_swapY_lt (by omega)]; exact h.use i h1 (by omega) d hd hG

end GoldbergSeymour

-- Source module GoldbergSeymour.HierCase2Pre
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Preparations for Jing's Case 2

* `IsHier.drop`, `IsHier.swap`: `T⁻` and `T*` are hierarchies (given `LastTwo` for the top).
* `AState.star`: `T*` is a state, when `T⁻` is elementary.
* `AState.star_contra`: Jing's use of `T*`: if a colour `a` is missing at `y (P - 1)` and at
  `y P`, and `x` is missing at a vertex `w` before both, then Claim 5.6 on `T` and on `T*` puts
  `y (P - 1)` and `y P` on the `x`/`a`-chain of `w`: three ends of one chain.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

omit [Fintype ι] in
/-- **`T⁻` is a hierarchy.** -/
theorem IsHier.drop {Dn : Finset (Fin k)} {B : Finset V}
    (H : IsHier ends s c α₀ γ Dn B y f pb Γ q P)
    (hl : LastTwo ends s c Dn B y f (pb q) P (Γ q)) :
    IsHier ends s c α₀ γ Dn B (dropY y P) (dropF f P) pb Γ q (P - 1) := by
  have hlo := hl.lo
  refine ⟨H.low.congr_seq (fun i _ h2 => dropY_lt (by omega))
    (fun i _ h2 => dropF_lt (by omega)), H.top.drop hl, fun j hj => ?_⟩
  have h1 : pb j ≤ pb q := H.low.pb_mono (i := j) (j := q) (by omega) le_rfl
  have h2 : pb (j + 1) = pb q := by rw [hj]
  rw [TV_dropY_lt (by omega), TV_dropY_lt (by omega)]
  exact H.fresh j hj

omit [Fintype ι] in
/-- **`T*` is a hierarchy.** -/
theorem IsHier.swap {Dn : Finset (Fin k)} {B : Finset V}
    (H : IsHier ends s c α₀ γ Dn B y f pb Γ q P)
    (hl : LastTwo ends s c Dn B y f (pb q) P (Γ q)) (h3 : 3 ≤ P) :
    IsHier ends s c α₀ γ Dn B (swapY y P) (swapF f P) pb Γ q P := by
  have hlo := hl.lo
  refine ⟨H.low.congr_seq (fun i _ h2 => swapY_lt (by omega))
    (fun i _ h2 => swapF_lt (by omega)), H.top.swap hl h3, fun j hj => ?_⟩
  have h1 : pb j ≤ pb q := H.low.pb_mono (i := j) (j := q) (by omega) le_rfl
  have h2 : pb (j + 1) = pb q := by rw [hj]
  rw [TV_swapY_lt (by omega), TV_swapY_lt (by omega)]
  exact H.fresh j hj

/-- In a state, the last two steps of the top can be dropped or exchanged when the colour of
the last edge is missing before `y (P - 1)` and the dangerous colours for which it is reserved
are not missing at `y (P - 1)` (Definition 5 (i)). -/
theorem AState.lastTwo (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (h2 : pb q + 2 ≤ P) (hnotj : ¬ Joins ends (f P) (y P) (y (P - 1)))
    (hθ : ¬ Misses ends s c (y (P - 1)) (c (f P)))
    (hres : ∀ d, Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d →
      c (f P) ∈ Γ q d → ¬ Misses ends s c (y (P - 1)) d) :
    LastTwo ends s c ((range (n + 1)).image δ) (L m) y f (pb q) P (Γ q) := by
  have hTV : TV (L m) y (P - 1) = insert (y (P - 1)) (TV (L m) y (P - 2)) := by
    obtain ⟨P', hP'⟩ : ∃ P', P - 1 = P' + 1 := ⟨P - 2, by omega⟩
    rw [hP', TV_succ, show P - 2 = P' by omega]
  refine ⟨h2, hnotj, ?_, fun d hd hG => ?_⟩
  · obtain ⟨v, hv, hmv⟩ := S.hier.taa_all (by omega : 2 ≤ P) le_rfl
    rw [hTV] at hv
    rcases mem_insert.mp hv with h' | h'
    · exact absurd (h' ▸ hmv) hθ
    · exact ⟨v, h', hmv⟩
  · obtain ⟨v, hv, hmv⟩ := S.hier.top.use P (by omega) le_rfl d hd hG
    rw [hTV] at hv
    rcases mem_insert.mp hv with h' | h'
    · exact absurd (h' ▸ hmv) (hres d hd hG)
    · exact ⟨v, h', hmv⟩

/-- In Case 2 (path index `j = P`), every tree with fewer top vertices is elementary. -/
theorem AIH.short {M q j d : ℕ} (hIH : AIH ends s e k n M q j d)
    (hBE : BaseElem ends s e k n M) (c' : ι → Fin k) (α₀' γ' : Fin k) (δ' : ℕ → Fin k)
    (L' : ℕ → Finset V) (w' : ℕ → V) (m' : ℕ) (y' : ℕ → V) (f' : ℕ → ι) (pb' : ℕ → ℕ)
    (Γ' : ℕ → Fin k → Finset (Fin k)) (t : ℕ) (hmM : m' ≤ M) (htj : t < j) (ht : pb' q ≤ t)
    (hB : Base ends s c' e α₀' γ' δ' n L' w' m')
    (H : IsHier ends s c' α₀' γ' ((range (n + 1)).image δ') (L' m') y' f' pb' Γ' q t)
    (hF : FirstE c' (δ' n) (w' m') y' f' t) : Elementary ends s c' (TV (L' m') y' t) :=
  hIH.1 t htj (t - pb' q) c' α₀' γ' δ' L' w' m' y' f' pb' Γ' t hmM hB
    (hBE c' α₀' γ' δ' L' w' m' hmM hB) H hF (by omega) ht le_rfl (PathTop.self ends y' f' t)

/-- **`T*` is a state**, when `T⁻` is elementary. -/
theorem AState.star (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hl : LastTwo ends s c ((range (n + 1)).image δ) (L m) y f (pb q) P (Γ q)) (h3 : 3 ≤ P)
    (hel : Elementary ends s c (TV (L m) (dropY y P) (P - 1))) :
    AState ends s e n c α₀ γ δ L w m (swapY y P) (swapF f P) pb Γ q P := by
  refine ⟨S.base, S.hier.swap hl h3, fun h1 => ?_, S.lt, ?_⟩
  · obtain ⟨hy1, hf1⟩ := S.first h1
    rw [swapY_lt (by omega), swapF_lt (by omega)]
    exact ⟨hy1, hf1⟩
  · rw [TV_swapY_pm1 (by omega), ← TV_dropY_last (by omega)]
    exact hel

set_option maxHeartbeats 4000000 in
/-- **Jing's use of `T*`**: three ends of one chain. -/
theorem AState.star_contra (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P)
    (S' : AState ends s e n c α₀ γ δ L w m (swapY y P) (swapF f P) pb Γ q P)
    (hIH' : PrefixIH ends s e n α₀ γ δ L w m (swapY y P) (swapF f P) pb Γ q P)
    (h2 : pb q + 2 ≤ P) {a x : Fin k} (hxa : x ≠ a) (hx0 : x ≠ α₀) {u : V}
    (hu : u ∈ TV (L m) y (P - 2)) (hux : Misses ends s c u x)
    (ha1 : Misses ends s c (y (P - 1)) a) (ha2 : Misses ends s c (y P) a)
    (hun : ∀ j, pb q < j → 2 ≤ j → j ≤ P - 1 → c (f j) ≠ x) (hunP : c (f P) ≠ x)
    (hnd : u ∉ TV (L m) y (pb q) →
      ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) x ∧
      ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) a) : False := by
  have hR1 := claim56_top G hI hmM S hIH hxa (t := P - 1) (by omega) (by omega)
    (by rw [show P - 1 - 1 = P - 2 by omega]; exact hu) hux ha1 hx0 hun hnd
  have hTq : TV (L m) (swapY y P) (pb q) = TV (L m) y (pb q) := TV_swapY_lt (by omega)
  have hR2 := claim56_top G hI hmM S' hIH' hxa (t := P - 1) (by omega) (by omega)
    (by rw [show P - 1 - 1 = P - 2 by omega, TV_swapY_lt (by omega)]; exact hu) hux
    (by rw [swapY_pm1 (by omega)]; exact ha2) hx0
    (fun j h1 h2' h3 => by
      rcases Nat.eq_or_lt_of_le h3 with h' | hlt
      · rw [h', swapF_pm1 (by omega)]; exact hunP
      · rw [swapF_lt hlt]; exact hun j h1 h2' h3)
    (by rw [hTq]; exact hnd)
  rw [swapY_pm1 (by omega)] at hR2
  have hnP : y P ∉ TV (L m) y (P - 1) := S.hier.new_all (by omega) le_rfl
  have hnP1 : y (P - 1) ∉ TV (L m) y (P - 2) := by
    have := S.hier.new_all (show 1 ≤ P - 1 by omega) (by omega)
    rwa [show P - 1 - 1 = P - 2 by omega] at this
  have hu1 : u ≠ y (P - 1) := fun h => hnP1 (h ▸ hu)
  have hu2 : u ≠ y P := fun h => hnP (h ▸ TV_mono (by omega) hu)
  have h12 : y (P - 1) ≠ y P := fun h => hnP (h ▸ mem_TV_self (by omega) le_rfl)
  exact not_three_missing_in_chain S.base.proper hu1 hu2 h12 (Or.inl hux) (Or.inr ha1)
    (Or.inr ha2) hR1 hR2

/-- In Case 2 the top has at least three vertices: otherwise the last edge would leave the
closed base level with a colour missing in it. -/
theorem AState.three_le (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hl : LastTwo ends s c ((range (n + 1)).image δ) (L m) y f (pb q) P (Γ q)) : 3 ≤ P := by
  have hlo := hl.lo
  by_contra hlt
  have hP2 : P - 2 = 0 := by omega
  obtain ⟨u, hu, hJ⟩ := S.hier.top.last_joins hl
  obtain ⟨v, hv, hvθ⟩ := hl.taa
  rw [hP2, TV_zero] at hu hv
  have hyP : y P ∉ L m := fun h =>
    S.hier.new_all (by omega) le_rfl (base_subset_TV _ h)
  exact S.base.closed (f P) (S.hier.joins_all (by omega) le_rfl).1
    (hJ.symm.isBoundary hu hyP) v hv hvθ

/-- **`T⁻` is elementary** under any base colouring keeping its hierarchy, by the induction
hypothesis of Case 2. -/
theorem AState.minus_elem {M d : ℕ} (hIH : AIH ends s e k n M q P d)
    (hBE : BaseElem ends s e k n M) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hl : LastTwo ends s c ((range (n + 1)).image δ) (L m) y f (pb q) P (Γ q)) :
    Elementary ends s c (TV (L m) (dropY y P) (P - 1)) := by
  have h3 := S.three_le hl
  refine hIH.short hBE c α₀ γ δ L w m (dropY y P) (dropF f P) pb Γ (P - 1) hmM (by omega)
    (by have := hl.lo; omega) S.base (S.hier.drop hl) (fun h1 => ?_)
  obtain ⟨hy1, hf1⟩ := S.first (by omega)
  rw [dropY_lt (by omega), dropF_lt (by omega)]
  exact ⟨hy1, hf1⟩

/-- The prefix induction hypothesis in Case 2, for any sequence. -/
theorem AIH.prefixIH_short {M d : ℕ} (hIH : AIH ends s e k n M q P d)
    (hBE : BaseElem ends s e k n M) (hmM : m ≤ M) (y' : ℕ → V) (f' : ℕ → ι) :
    PrefixIH ends s e n α₀ γ δ L w m y' f' pb Γ q P := fun c' t ht htP hB H hF =>
  hIH.short hBE c' α₀ γ δ L w m y' f' pb Γ t hmM htP ht.le hB H hF

end GoldbergSeymour

-- Source module GoldbergSeymour.HierCase2
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's Case 2 (the top is not a path at its end)

Throughout, the last edge `f P` does not join `y P` and `y (P - 1)`, and the path index is `P`
(every shorter tree is elementary, `AIH.short`).

* `AState.case211a` (Case 2.1.1, first part): a dangerous colour `a` is missing at `y (P - 1)`
  and at `y P`, the colour `θ` of `f P` is not missing at `y (P - 1)`, and no dangerous colour
  for which `θ` is reserved is missing at `y (P - 1)`. Then `T*` is a state, and a colour `x`
  of `Γ_a` different from `θ` gives three ends of one `x`/`a`-chain (`AState.star_contra`).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

set_option maxHeartbeats 4000000 in
/-- **Jing's Case 2.1.1, first part.** -/
theorem AState.case211a (G : GSCtx ends s e k n) {M d : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M) (hIH : AIH ends s e k n M q P d)
    (hBE : BaseElem ends s e k n M) (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (h2 : pb q + 2 ≤ P) (hnotj : ¬ Joins ends (f P) (y P) (y (P - 1)))
    (hθ1 : ¬ Misses ends s c (y (P - 1)) (c (f P)))
    (hres : ∀ d', Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d' →
      c (f P) ∈ Γ q d' → ¬ Misses ends s c (y (P - 1)) d')
    {a : Fin k} (hda : Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) a)
    (ha1 : Misses ends s c (y (P - 1)) a) (ha2 : Misses ends s c (y P) a) : False := by
  have hl := S.lastTwo h2 hnotj hθ1 hres
  have h3 := S.three_le hl
  have S' := S.star hl h3 (S.minus_elem hIH hBE hmM hl)
  obtain ⟨x, hx, hxne⟩ := Finset.exists_mem_ne
    (show 1 < (Γ q a).card by rw [S.hier.top.gcard a hda]; omega) (c (f P))
  obtain ⟨hx0, -, u, huU, hux⟩ := S.hier.top.gsub a hda x hx
  have hxa : x ≠ a := fun h => hda.2 u huU (h ▸ hux)
  have honly := S.only_at (t := P - 1) (by omega) (by omega) ha1
  rw [show P - 1 - 1 = P - 2 by omega] at honly
  have hun : ∀ j, pb q < j → 2 ≤ j → j ≤ P - 1 → c (f j) ≠ x := by
    intro j h1 _ h3' hcx
    obtain ⟨v, hv, hmv⟩ := S.hier.top.use j h1 (by omega) a hda (by rw [hcx]; exact hx)
    exact honly v (TV_mono (by omega) hv) hmv
  exact S.star_contra G hI hmM (hIH.prefixIH_short hBE hmM y f) S'
    (hIH.prefixIH_short hBE hmM (swapY y P) (swapF f P)) h2 hxa hx0
    (TV_mono (by omega) huU) hux ha1 ha2 hun (fun h => hxne h.symm) (fun h => absurd huU h)

set_option maxHeartbeats 4000000 in
/-- **Jing's Case 2.2.1, first part**: as `case211a`, for a colour `a ≠ α₀` that is not
dangerous, with a free colour (Claim 5.5) in place of the reserved one. -/
theorem AState.case221a (G : GSCtx ends s e k n) {M d : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M) (hIH : AIH ends s e k n M q P d)
    (hBE : BaseElem ends s e k n M) (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (h2 : pb q + 2 ≤ P) (hnotj : ¬ Joins ends (f P) (y P) (y (P - 1)))
    (hθ1 : ¬ Misses ends s c (y (P - 1)) (c (f P)))
    (hres : ∀ d', Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d' →
      c (f P) ∈ Γ q d' → ¬ Misses ends s c (y (P - 1)) d')
    {a : Fin k} (ha0 : a ≠ α₀)
    (hnda : ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) a)
    (ha1 : Misses ends s c (y (P - 1)) a) (ha2 : Misses ends s c (y P) a) : False := by
  have hl := S.lastTwo h2 hnotj hθ1 hres
  have h3 := S.three_le hl
  have S' := S.star hl h3 (S.minus_elem hIH hBE hmM hl)
  have hel : Elementary ends s c (TV (L m) y (P - 2)) := fun x hx z hz =>
    S.el x (TV_mono (by omega) hx) z (TV_mono (by omega) hz)
  obtain ⟨β, ⟨u, hu, huβ⟩, hβ0, hβF, hβun, hβnd, -⟩ :=
    exists_free_colour_hier G S.base S.hier (t := P - 2) (by omega) (by omega) hel
      {c (f (P - 1)), c (f P), a} (le_trans (Finset.card_le_three) (by omega))
  have hβ1 : β ≠ c (f (P - 1)) := fun h => hβF (by simp [h])
  have hβP : β ≠ c (f P) := fun h => hβF (by simp [h])
  have hβa : β ≠ a := fun h => hβF (by simp [h])
  have hun : ∀ j, pb q < j → 2 ≤ j → j ≤ P - 1 → c (f j) ≠ β := by
    intro j h1 _ h3'
    rcases Nat.eq_or_lt_of_le h3' with h' | hlt
    · rw [h']; exact fun h => hβ1 h.symm
    · exact hβun j h1 (by omega)
  exact S.star_contra G hI hmM (hIH.prefixIH_short hBE hmM y f) S'
    (hIH.prefixIH_short hBE hmM (swapY y P) (swapF f P)) h2 hβa hβ0 hu huβ ha1 ha2 hun
    (fun h => hβP h.symm) (fun _ => ⟨hβnd, hnda⟩)

/-- **The `T*` cases of Jing's Case 2** (2.1.1 first part and 2.2.1 first part): a colour
`a ≠ α₀` missing at `y (P - 1)` and `y P`, the colour of `f P` not missing at `y (P - 1)`, and
Definition 5 (i) for `T*`. -/
theorem AState.case_star (G : GSCtx ends s e k n) {M d : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M) (hIH : AIH ends s e k n M q P d)
    (hBE : BaseElem ends s e k n M) (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (h2 : pb q + 2 ≤ P) (hnotj : ¬ Joins ends (f P) (y P) (y (P - 1)))
    (hθ1 : ¬ Misses ends s c (y (P - 1)) (c (f P)))
    (hres : ∀ d', Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d' →
      c (f P) ∈ Γ q d' → ¬ Misses ends s c (y (P - 1)) d')
    {a : Fin k} (ha0 : a ≠ α₀) (ha1 : Misses ends s c (y (P - 1)) a)
    (ha2 : Misses ends s c (y P) a) : False := by
  by_cases hda : Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) a
  · exact S.case211a G hI hmM hIH hBE h2 hnotj hθ1 hres hda ha1 ha2
  · exact S.case221a G hI hmM hIH hBE h2 hnotj hθ1 hres ha0 hda ha1 ha2

end GoldbergSeymour

-- Source module GoldbergSeymour.HierSwapMore
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Kempe changes with both colours missing in `U_q`

* `claim56_low'`: Claim 5.6 for two vertices of `U_q`, with the orientation chosen by the levels
  at which the two vertices enter.
* `AState.swap_last_low`: `π = φ / P_{y_p}(a, b)` when `a` and `b` (both `≠ α₀`) are missing in
  `U_q`: the chain of `y P` avoids the last level for which `a` or `b` is closed (Jing's proof of
  Claim 5.7 (i)).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

/-- **Claim 5.6 inside `U_q`, any orientation.** -/
theorem claim56_low' (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (hB : Base ends s c e α₀ γ δ n L w m)
    (hLow : IsLow ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q)
    (hF : FirstE c (δ n) (w m) y f (pb q))
    (helU : Elementary ends s c (TV (L m) y (pb q))) {a b : Fin k} (hab : a ≠ b) {u w' : V}
    (hu : u ∈ TV (L m) y (pb q)) (hw : w' ∈ TV (L m) y (pb q)) (hua : Misses ends s c u a)
    (hwb : Misses ends s c w' b) : (kempeGraph ends s c a b).Reachable u w' := by
  have hexu : ∃ j, u ∈ TV (L m) y (pb j) := ⟨q, hu⟩
  have hexw : ∃ j, w' ∈ TV (L m) y (pb j) := ⟨q, hw⟩
  have heu : Nat.find hexu ≤ q := Nat.find_min' hexu hu
  have hew : Nat.find hexw ≤ q := Nat.find_min' hexw hw
  rcases le_total (Nat.find hexu) (Nat.find hexw) with hle | hle
  · refine claim56_low G hI hmM hB hLow hF helU hab hu hw hua hwb (fun j hj hwj => ?_)
    have := Nat.find_min' hexw hwj
    exact TV_mono (hLow.pb_mono (i := Nat.find hexu) (j := j) (by omega) hj) (Nat.find_spec hexu)
  · have h := claim56_low G hI hmM hB hLow hF helU hab.symm hw hu hwb hua (fun j hj huj => by
      have := Nat.find_min' hexu huj
      exact TV_mono (hLow.pb_mono (i := Nat.find hexw) (j := j) (by omega) hj)
        (Nat.find_spec hexw))
    rw [kempeGraph_comm] at h
    exact h.symm

set_option maxHeartbeats 8000000 in
/-- **`π = φ / P_{y_p}(a, b)` with both colours missing in `U_q`.** -/
theorem AState.swap_last_low (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {a b : Fin k} (hab : a ≠ b)
    (hya : Misses ends s c (y P) a) {u w' : V} (hu : u ∈ TV (L m) y (pb q))
    (hw : w' ∈ TV (L m) y (pb q)) (hua : Misses ends s c u a) (hwb : Misses ends s c w' b)
    (ha0 : a ≠ α₀) (hb0 : b ≠ α₀) {i₀ : ℕ} (hi₀ : pb q ≤ i₀) (hi₀P : i₀ ≤ P)
    (hun : ∀ i, pb q < i → i ≤ i₀ →
      (c (f i) ≠ a ∧ c (f i) ≠ b) ∨ ∃ v ∈ L m, Incident ends (f i) v)
    (hΓ : i₀ < P → ∀ x, (x = a ∨ x = b) → ∀ d,
      Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → x ∈ Γ q d →
      ∃ v ∈ TV (L m) y i₀, Misses ends s c v d) :
    ∃ c' : ι → Fin k, AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) ∧
      Misses ends s c' (y P) b ∧ (∀ i, c i ≠ a → c i ≠ b → c' i = c i) ∧
      (∀ i ∈ s, ∀ v ∈ L m, Incident ends i v → c' i = c i) ∧
      (∀ i, c' i = c i ∨ ((c i = a ∨ c i = b) ∧ (c' i = a ∨ c' i = b))) := by
  have hLow := S.hier.low
  have hUP : TV (L m) y (pb q) ⊆ TV (L m) y (P - 1) := TV_mono (by have := S.lt; omega)
  have helU : Elementary ends s c (TV (L m) y (pb q)) := fun x hx z hz =>
    S.el x (hUP hx) z (hUP hz)
  have hFq : FirstE c (δ n) (w m) y f (pb q) := fun h1 => S.first (by have := S.lt; omega)
  have hR := claim56_low' G hI hmM S.base hLow hFq helU hab hu hw hua hwb
  obtain ⟨ra, hraq, huA, hclA, hresA, hunA⟩ := hLow.last_closed S.base.closed helU hu hua
  obtain ⟨rb, hrbq, hwB, hclB, hresB, hunB⟩ := hLow.last_closed S.base.closed helU hw hwb
  have hun' : ∀ r, ∀ i, pb q < i → i ≤ i₀ →
      (c (f i) ≠ a ∧ c (f i) ≠ b) ∨ ∃ v ∈ TV (L m) y (pb r), Incident ends (f i) v :=
    fun r i h1 h2 => (hun i h1 h2).imp id fun ⟨v, hv, hI'⟩ => ⟨v, base_subset_TV _ hv, hI'⟩
  have hu₀ : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u a := fun _ =>
    ⟨u, TV_mono hi₀ hu, hua⟩
  have hw₀ : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u b := fun _ =>
    ⟨w', TV_mono hi₀ hw, hwb⟩
  rcases le_total rb ra with hle | hle
  · obtain ⟨c', S', hm', hyb, hk, hkU, hst⟩ := S.swap_last_out G hI hmM hab hya (hUP hu)
      (hUP hw) hua hwb hR hraq ha0 huA hclA
      (fun j hrj hjq z hz hmz => by
        rcases hz with rfl | rfl
        · exact hresA j hrj hjq hmz
        · exact hresB j (by omega) hjq hmz)
      (fun i h1 h2 => Or.inl ⟨hunA i h1 h2, hunB i (by
        have := hLow.pb_mono (i := rb) (j := ra) hle hraq; omega) h2⟩)
      hi₀ hi₀P hu₀ hw₀ (hun' ra) hΓ
    exact ⟨c', S', hm', hyb, hk, fun i hi v hv hIv => hkU i hi v (base_subset_TV _ hv) hIv,
      hst⟩
  · obtain ⟨c', S', hm', hyb, hk, hkU, hst⟩ := S.swap_last_outb G hI hmM hab hya (hUP hu)
      (hUP hw) hua hwb hR hrbq hb0 hwB hclB
      (fun j hrj hjq z hz hmz => by
        rcases hz with rfl | rfl
        · exact hresA j (by omega) hjq hmz
        · exact hresB j hrj hjq hmz)
      (fun i h1 h2 => Or.inl ⟨hunA i (by
        have := hLow.pb_mono (i := ra) (j := rb) hle hrbq; omega) h2, hunB i h1 h2⟩)
      hi₀ hi₀P hu₀ hw₀ (hun' rb) hΓ
    exact ⟨c', S', hm', hyb, hk, fun i hi v hv hIv => hkU i hi v (base_subset_TV _ hv) hIv,
      hst⟩

end GoldbergSeymour

-- Source module GoldbergSeymour.HierSwapGen
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# A general form of `π = φ / P_{y_p}(a, b)`

`AState.swap_gen`: `a` is missing at `y P` and at `u`, `b` at `w` (both before `y P`, both colours
`≠ α₀`). The top edges after the first one up to `y (P - 1)` are not coloured `a` or `b`, the
dangerous colours for which `a` or `b` is reserved are missing before `y P`, and if neither `u`
nor `w` lies in `U_q` then `a` and `b` are not dangerous. Then a Kempe change gives a state with
`b` missing at `y P`, the same missing colours before `y P`, and only the colours `a`, `b`
exchanged. The mode (`swap_last_low`, `swap_last_out`, `swap_last_outb`, `swap_last_through`) is
chosen by the positions of `u` and `w`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

/-- A vertex before `y P` outside `U_q` is a top vertex. -/
theorem AState.top_index (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {v : V}
    (hv : v ∈ TV (L m) y (P - 1)) (hvU : v ∉ TV (L m) y (pb q)) :
    ∃ t, pb q < t ∧ t ≤ P - 1 ∧ y t = v := by
  rcases mem_TV.mp hv with h' | ⟨t, ht1, htP, hyt⟩
  · exact absurd (base_subset_TV _ h') hvU
  · refine ⟨t, ?_, htP, hyt⟩
    by_contra hle
    push Not at hle
    exact hvU (hyt ▸ mem_TV_self ht1 hle)

omit [Fintype ι] in
/-- A vertex of `TV i` outside `U_q` is a top vertex of index at most `i`. -/
theorem top_index_at {Dn : Finset (Fin k)} {B : Finset V}
    (hLow : IsLow ends s c α₀ γ Dn B y f pb Γ q) {i : ℕ} {v : V} (hv : v ∈ TV B y i)
    (hvU : v ∉ TV B y (pb q)) : ∃ t, pb q < t ∧ t ≤ i ∧ y t = v := by
  rcases mem_TV.mp hv with h' | ⟨t, ht1, htP, hyt⟩
  · exact absurd (base_subset_TV _ h') hvU
  · refine ⟨t, ?_, htP, hyt⟩
    by_contra hle
    push Not at hle
    exact hvU (hyt ▸ mem_TV_self ht1 hle)

/-- A top vertex before `y P` has index at most `P - 1`. -/
theorem AState.top_le (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {v : V}
    (hv : v ∈ TV (L m) y (P - 1)) {t : ℕ} (ht1 : 1 ≤ t) (htP : t ≤ P) (hyt : y t = v) :
    t ≤ P - 1 := by
  by_contra h
  obtain rfl : t = P := by omega
  exact S.hier.new_all ht1 le_rfl (hyt ▸ hv)

set_option maxHeartbeats 16000000 in
/-- **`π = φ / P_{y_p}(a, b)` in general**, with the colours `a`, `b` controlled up to `y i₀`
(Claim 5.7 (ii)). -/
theorem AState.swap_gen_at (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P) {a b : Fin k} (hab : a ≠ b)
    (hya : Misses ends s c (y P) a) (ha0 : a ≠ α₀) (hb0 : b ≠ α₀) {i₀ : ℕ}
    (hi₀ : pb q ≤ i₀) (hi₀P : i₀ ≤ P) {u w' : V}
    (hu : u ∈ TV (L m) y i₀) (hw : w' ∈ TV (L m) y i₀) (hu' : u ∈ TV (L m) y (P - 1))
    (hw' : w' ∈ TV (L m) y (P - 1)) (hua : Misses ends s c u a)
    (hwb : Misses ends s c w' b)
    (hun : ∀ j, pb q < j → 2 ≤ j → j ≤ i₀ → c (f j) ≠ a ∧ c (f j) ≠ b)
    (hΓ : i₀ < P → ∀ x, (x = a ∨ x = b) → ∀ d,
      Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → x ∈ Γ q d →
      ∃ v ∈ TV (L m) y i₀, Misses ends s c v d)
    (hnd : u ∉ TV (L m) y (pb q) → w' ∉ TV (L m) y (pb q) →
      ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) a ∧
      ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) b) :
    ∃ c' : ι → Fin k, AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) ∧
      Misses ends s c' (y P) b ∧ (∀ i, c i ≠ a → c i ≠ b → c' i = c i) ∧
      (∀ i, c' i = c i ∨ ((c i = a ∨ c i = b) ∧ (c' i = a ∨ c' i = b))) := by
  have hLow := S.hier.low
  have hlt := S.lt
  have hUP : TV (L m) y (pb q) ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have helU : Elementary ends s c (TV (L m) y (pb q)) := fun x hx z hz =>
    S.el x (hUP hx) z (hUP hz)
  obtain ⟨vb, hvb, hvbI⟩ := S.first_end
  -- the colour of a top vertex is missing nowhere in `U_q`
  have htopU : ∀ {t : ℕ} {x : Fin k}, pb q < t → t ≤ P - 1 → Misses ends s c (y t) x →
      ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v x := fun ht htP hx v hv =>
    S.only_at (by omega) (by omega) hx v (TV_mono (by omega) hv)
  -- the top edges up to `y (P - 1)`, for the modes avoiding a level
  have hunO : ∀ (r : ℕ), ∀ i, pb q < i → i ≤ i₀ →
      (c (f i) ≠ a ∧ c (f i) ≠ b) ∨ ∃ v ∈ TV (L m) y (pb r), Incident ends (f i) v := by
    intro r i h1 h3
    rcases Nat.lt_or_ge i 2 with hi | hi
    · obtain rfl : i = 1 := by omega
      exact Or.inr ⟨vb, base_subset_TV _ hvb, hvbI⟩
    · exact Or.inl (hun i h1 hi h3)
  have hΓ' : i₀ < P → ∀ x, (x = a ∨ x = b) → ∀ d,
      Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → x ∈ Γ q d →
      ∃ v ∈ TV (L m) y i₀, Misses ends s c v d := hΓ
  by_cases huU : u ∈ TV (L m) y (pb q) <;> by_cases hwU : w' ∈ TV (L m) y (pb q)
  · -- both in `U_q`
    obtain ⟨c', S', hm', hyb, hk, -, hst⟩ := S.swap_last_low G hI hmM hab hya huU hwU hua hwb
      ha0 hb0 (i₀ := i₀) hi₀ (by omega)
      (fun i h1 h3 => by
        rcases Nat.lt_or_ge i 2 with hi | hi
        · obtain rfl : i = 1 := by omega
          exact Or.inr ⟨vb, hvb, hvbI⟩
        · exact Or.inl (hun i h1 hi h3)) hΓ'
    exact ⟨c', S', hm', hyb, hk, hst⟩
  · -- `u ∈ U_q`, `w'` a top vertex
    obtain ⟨t, ht, htP₀, hyt⟩ := top_index_at hLow hw hwU
    have htP : t ≤ P - 1 := S.top_le hw' (by omega) (by omega) hyt
    have hbU := htopU ht htP (hyt ▸ hwb)
    have hR := claim56_top G hI hmM S hIH hab ht (by omega) (TV_mono (by omega) huU) hua
      (hyt ▸ hwb) ha0 (fun j h1 h2 h3 => (hun j h1 h2 (by omega)).1) (fun h => absurd huU h)
    rw [hyt] at hR
    obtain ⟨r, hrq, huUr, hclr, hresa, hunla⟩ := hLow.last_closed S.base.closed helU huU hua
    obtain ⟨c', S', hm', hyb, hk, -, hst⟩ := S.swap_last_out G hI hmM hab hya hu' hw' hua hwb
      hR hrq ha0 huUr hclr
      (fun j hrj hjq z hz hmz => by
        rcases hz with rfl | rfl
        · exact hresa j hrj hjq hmz
        · obtain ⟨v, hv, hmv⟩ := hmz
          exact absurd hmv (hbU v (TV_mono (hLow.pb_mono (i := j + 1) (j := q) (by omega)
            le_rfl) hv)))
      (fun i h1 h3 => by
        rcases Nat.lt_or_ge i 2 with hi | hi
        · obtain rfl : i = 1 := by omega
          exact Or.inr ⟨vb, base_subset_TV _ hvb, hvbI⟩
        · exact Or.inl ⟨hunla i h1 h3, S.not_col_of_only (by omega) (by omega)
            (hyt ▸ hwb) hi (by have := hLow.pb_mono hrq le_rfl; omega)⟩)
      (i₀ := i₀) hi₀ (by omega) (fun _ => ⟨u, hu, hua⟩) (fun _ => ⟨w', hw, hwb⟩)
      (hunO r) hΓ'
    exact ⟨c', S', hm', hyb, hk, hst⟩
  · -- `u` a top vertex, `w' ∈ U_q`
    obtain ⟨t, ht, htP₀, hyt⟩ := top_index_at hLow hu huU
    have htP : t ≤ P - 1 := S.top_le hu' (by omega) (by omega) hyt
    have haU := htopU ht htP (hyt ▸ hua)
    have hR : (kempeGraph ends s c a b).Reachable u w' := by
      have h := claim56_top G hI hmM S hIH hab.symm ht (by omega) (TV_mono (by omega) hwU) hwb
        (hyt ▸ hua) hb0 (fun j h1 h2 h3 => (hun j h1 h2 (by omega)).2) (fun h => absurd hwU h)
      rw [kempeGraph_comm, hyt] at h
      exact h.symm
    obtain ⟨r, hrq, hwUr, hclr, hresb, hunlb⟩ := hLow.last_closed S.base.closed helU hwU hwb
    obtain ⟨c', S', hm', hyb, hk, -, hst⟩ := S.swap_last_outb G hI hmM hab hya hu' hw' hua hwb
      hR hrq hb0 hwUr hclr
      (fun j hrj hjq z hz hmz => by
        rcases hz with rfl | rfl
        · obtain ⟨v, hv, hmv⟩ := hmz
          exact absurd hmv (haU v (TV_mono (hLow.pb_mono (i := j + 1) (j := q) (by omega)
            le_rfl) hv))
        · exact hresb j hrj hjq hmz)
      (fun i h1 h3 => by
        rcases Nat.lt_or_ge i 2 with hi | hi
        · obtain rfl : i = 1 := by omega
          exact Or.inr ⟨vb, base_subset_TV _ hvb, hvbI⟩
        · exact Or.inl ⟨S.not_col_of_only (by omega) (by omega) (hyt ▸ hua) hi
            (by have := hLow.pb_mono hrq le_rfl; omega), hunlb i h1 h3⟩)
      (i₀ := i₀) hi₀ (by omega) (fun _ => ⟨u, hu, hua⟩) (fun _ => ⟨w', hw, hwb⟩)
      (hunO r) hΓ'
    exact ⟨c', S', hm', hyb, hk, hst⟩
  · -- both top vertices
    obtain ⟨t₁, ht₁, ht₁P₀, hyt₁⟩ := top_index_at hLow hu huU
    obtain ⟨t₂, ht₂, ht₂P₀, hyt₂⟩ := top_index_at hLow hw hwU
    have ht₁P : t₁ ≤ P - 1 := S.top_le hu' (by omega) (by omega) hyt₁
    have ht₂P : t₂ ≤ P - 1 := S.top_le hw' (by omega) (by omega) hyt₂
    obtain ⟨hnda, hndb⟩ := hnd huU hwU
    have haU := htopU ht₁ ht₁P (hyt₁ ▸ hua)
    have hbU := htopU ht₂ ht₂P (hyt₂ ▸ hwb)
    have hR : (kempeGraph ends s c a b).Reachable u w' := by
      rcases lt_trichotomy t₁ t₂ with h12 | h12 | h12
      · have h := claim56_top G hI hmM S hIH hab ht₂ (by omega)
          (by rw [← hyt₁]; exact mem_TV_self (by omega) (by omega)) hua (hyt₂ ▸ hwb) ha0
          (fun j h1 h2 h3 => (hun j h1 h2 (by omega)).1)
          (fun _ => ⟨hnda, hndb⟩)
        rwa [hyt₂] at h
      · subst h12
        rw [← hyt₁, ← hyt₂]
      · have h := claim56_top G hI hmM S hIH hab.symm ht₁ (by omega)
          (by rw [← hyt₂]; exact mem_TV_self (by omega) (by omega)) hwb (hyt₁ ▸ hua) hb0
          (fun j h1 h2 h3 => (hun j h1 h2 (by omega)).2)
          (fun _ => ⟨hndb, hnda⟩)
        rw [kempeGraph_comm, hyt₁] at h
        exact h.symm
    have haD : ∀ i ≤ n, δ i ≠ a := fun i hi h =>
      hnda ⟨by rw [← h]; exact mem_image_of_mem δ (mem_range.mpr (by omega)), haU⟩
    have hbD : ∀ i ≤ n, δ i ≠ b := fun i hi h =>
      hndb ⟨by rw [← h]; exact mem_image_of_mem δ (mem_range.mpr (by omega)), hbU⟩
    obtain ⟨c', S', hm', hyb, hk, hst⟩ := S.swap_last_through G hab hya hu' hw' hua hwb hR haU
      hbU haD hbD (i₀ := i₀) hi₀ (fun _ => ⟨u, hu, hua⟩) (fun _ => ⟨w', hw, hwb⟩)
      (fun i h1 h3 => by
        rcases Nat.lt_or_ge i 2 with hi | hi
        · obtain rfl : i = 1 := by omega
          rw [(S.first (by omega)).2]
          exact ⟨haD n le_rfl, hbD n le_rfl⟩
        · exact hun i h1 hi h3) hΓ'
    exact ⟨c', S', hm', hyb, hk, hst⟩

/-- **`π = φ / P_{y_p}(a, b)` in general.** -/
theorem AState.swap_gen (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P) {a b : Fin k} (hab : a ≠ b)
    (hya : Misses ends s c (y P) a) (ha0 : a ≠ α₀) (hb0 : b ≠ α₀) {u w' : V}
    (hu : u ∈ TV (L m) y (P - 1)) (hw : w' ∈ TV (L m) y (P - 1)) (hua : Misses ends s c u a)
    (hwb : Misses ends s c w' b)
    (hun : ∀ j, pb q < j → 2 ≤ j → j ≤ P - 1 → c (f j) ≠ a ∧ c (f j) ≠ b)
    (hΓ : ∀ x, (x = a ∨ x = b) → ∀ d,
      Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → x ∈ Γ q d →
      ∃ v ∈ TV (L m) y (P - 1), Misses ends s c v d)
    (hnd : u ∉ TV (L m) y (pb q) → w' ∉ TV (L m) y (pb q) →
      ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) a ∧
      ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) b) :
    ∃ c' : ι → Fin k, AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) ∧
      Misses ends s c' (y P) b ∧ (∀ i, c i ≠ a → c i ≠ b → c' i = c i) ∧
      (∀ i, c' i = c i ∨ ((c i = a ∨ c i = b) ∧ (c' i = a ∨ c' i = b))) :=
  S.swap_gen_at G hI hmM hIH hab hya ha0 hb0 (i₀ := P - 1) (by have := S.lt; omega)
    (by omega) hu hw hu hw hua hwb hun (fun _ => hΓ) hnd

end GoldbergSeymour

-- Source module GoldbergSeymour.HierCase3Pre
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# A Kempe change on a chain far from the tree (end of Jing's Claims 5.12, 5.14)

`AState.swap_far`: `a` is missing at `y P`, `b` is not; both are missing in `T(y_{j-2})`, are not
dangerous, satisfy Definition 5 (i) relative to `T(y_{j-2})`, and the `a`/`b`-chain of `y P`
does not meet `T(y_{j-1})`. Then the Kempe change on that chain gives a state with `b` missing at
`y P`, the same missing colours before `y P`, and the same colours on the edges at `T(y_{j-1})`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The Kempe change on a chain of `y P` far from `T(y_{j-1})`.** -/
theorem AState.swap_far (G : GSCtx ends s e k n)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {j : ℕ} (hj : pb q + 2 ≤ j)
    (hjP : j ≤ P) {a b : Fin k} (hab : a ≠ b) (hya : Misses ends s c (y P) a)
    (hyb : ¬ Misses ends s c (y P) b) (ha0 : a ≠ α₀) (hb0 : b ≠ α₀)
    (ha : ∃ v ∈ TV (L m) y (j - 2), Misses ends s c v a)
    (hb : ∃ v ∈ TV (L m) y (j - 2), Misses ends s c v b)
    (hnda : ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) a)
    (hndb : ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) b)
    (hau : ∀ d, Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → a ∈ Γ q d →
      ∃ v ∈ TV (L m) y (j - 2), Misses ends s c v d)
    (hbu : ∀ d, Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → b ∈ Γ q d →
      ∃ v ∈ TV (L m) y (j - 2), Misses ends s c v d)
    (hfar : ∀ z ∈ TV (L m) y (j - 1), ¬ (kempeGraph ends s c a b).Reachable (y P) z) :
    ∃ c' : ι → Fin k, AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) ∧
      Misses ends s c' (y P) b ∧
      (∀ i ∈ s, ∀ v ∈ TV (L m) y (j - 1), Incident ends i v → c' i = c i) := by
  have hc := S.base.proper
  have hLow := S.hier.low
  have hlt := S.lt
  obtain ⟨X, Xg, MX, hM1, hX, hX0, hX0', hXM⟩ := S.last_chain G hab hya hyb
  have hK : KempeClosed ends s c a b (pathSet X MX) := hX.kempeClosed hc hM1 hX0' hXM
  have hyX : y P ∈ pathSet X MX := mem_pathSet.mpr ⟨0, Nat.zero_le _, hX0⟩
  have hXout : ∀ l ≤ MX, X l ∉ TV (L m) y (j - 1) := fun l hl h =>
    hfar _ h (by have := hX.reachable l hl; rwa [hX0] at this)
  have hout : ∀ v ∈ TV (L m) y (j - 1), v ∉ pathSet X MX := by
    rintro v hv ⟨l, hl, rfl⟩
    exact hXout l hl hv
  have hUj : TV (L m) y (pb q) ⊆ TV (L m) y (j - 1) := TV_mono (by omega)
  have hj2 : TV (L m) y (j - 2) ⊆ TV (L m) y (j - 1) := TV_mono (by omega)
  -- chain vertices before `y P` miss neither colour
  have hm : ∀ v ∈ TV (L m) y (P - 1), v ∈ pathSet X MX →
      ¬ Misses ends s c v a ∧ ¬ Misses ends s c v b := by
    intro v hv hvX
    have hvj : v ∉ TV (L m) y (j - 2) := fun h => hout v (hj2 h) hvX
    obtain ⟨va, hva, hma⟩ := ha
    obtain ⟨vb, hvb, hmb⟩ := hb
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact S.el va (TV_mono (by omega) hva) v hv (fun he => hvj (he ▸ hva)) a hma h
    · exact S.el vb (TV_mono (by omega) hvb) v hv (fun he => hvj (he ▸ hvb)) b hmb h
  -- the base
  have hBπ : Base ends s (kempeSwap ends c a b (pathSet X MX)) e α₀ γ δ n L w m := by
    have hdisjU : ∀ l ≤ MX, X l ∉ TV (L m) y (pb q) := fun l hl h => hXout l hl (hUj h)
    by_cases haU : ∃ v ∈ TV (L m) y (pb q), Misses ends s c v a
    · exact S.base.kempe_path G hLow le_rfl ha0 hab haU hX hM1 hX0' hXM hdisjU
    by_cases hbU : ∃ v ∈ TV (L m) y (pb q), Misses ends s c v b
    · have h1 := S.base.kempe_path G hLow le_rfl hb0 hab.symm hbU hX.symm hM1 hX0'.symm
        hXM.symm hdisjU
      rwa [kempeSwap_comm] at h1
    push Not at haU hbU
    have haD : ∀ i ≤ n, δ i ≠ a := fun i hi h =>
      hnda ⟨by rw [← h]; exact mem_image_of_mem δ (mem_range.mpr (by omega)), haU⟩
    have hbD : ∀ i ≤ n, δ i ≠ b := fun i hi h =>
      hndb ⟨by rw [← h]; exact mem_image_of_mem δ (mem_range.mpr (by omega)), hbU⟩
    exact S.base.kempe_same G hK (fun v hv => haU v (base_subset_TV _ hv))
      (fun v hv => hbU v (base_subset_TV _ hv)) haD hbD
  -- the tree edges up to `y (j - 1)` keep their colours
  have hun : ∀ i, 1 ≤ i → i ≤ j - 1 → kempeSwap ends c a b (pathSet X MX) (f i) = c (f i) := by
    intro i h1 hi
    obtain ⟨hmem, u, -, hJ⟩ := S.hier.joins_all h1 (by omega)
    exact kempeSwap_keep hK hmem (Or.inr ⟨y i, hout _ (mem_TV_self h1 hi), hJ.incident_left⟩)
  have hLowπ : IsLow ends s (kempeSwap ends c a b (pathSet X MX)) α₀ γ
      ((range (n + 1)).image δ) (L m) y f pb Γ q :=
    hLow.kempe hK (fun v hv hC => hm v (TV_mono (by omega) hv) hC)
      (fun i h1 hi => hun i h1 (by omega))
      (fun l hl => Or.inl fun v hv => hout v (TV_mono (le_trans
        (hLow.pb_mono (i := l + 1) (j := q) (by omega) le_rfl) (by omega)) hv))
  have hHπ := S.hier.kempe_top hK hlt hLowπ hm (i₀ := j - 2) (by omega)
    (fun _ => ha) (fun _ => hb) (fun i h1 hi => hun i (by omega) (by omega))
    (fun _ x hx d hd hxΓ => by
      rcases hx with rfl | rfl
      · exact hau d hd hxΓ
      · exact hbu d hd hxΓ)
  have hm' : ∀ v ∈ TV (L m) y (P - 1), ∀ d,
      Misses ends s (kempeSwap ends c a b (pathSet X MX)) v d ↔ Misses ends s c v d :=
    fun v hv d => misses_kempeSwap_of_clean hK (hm v hv) d
  refine ⟨_, ⟨hBπ, hHπ, fun h1 => ?_, hlt, fun u hu' v hv huv d h1 h2 =>
    S.el u hu' v hv huv d ((hm' u hu' d).mp h1) ((hm' v hv d).mp h2)⟩, hm', ?_,
    fun i hi v hv hI => kempeSwap_keep hK hi (Or.inr ⟨v, hout v hv, hI⟩)⟩
  · obtain ⟨hy1, hf1⟩ := S.first h1
    exact ⟨hy1, by rw [hun 1 le_rfl (by omega)]; exact hf1⟩
  · have h2 := misses_kempeSwap_of_mem_iff hK hyX b
    rw [Equiv.swap_apply_right] at h2
    exact h2.mpr hya

end GoldbergSeymour
