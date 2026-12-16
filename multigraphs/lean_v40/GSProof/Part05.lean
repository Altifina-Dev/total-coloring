-- Adapted for Lean 4.34.1 from Juan Pablo Traverso Gianini's Apache-2.0 proofs.
-- See LICENSE. Imports narrowed, modules grouped, exposure markers removed.
-- jtraverso/shannon-edge-colouring d590cfeb50d88710b454905f896aab928fcb5156
-- jtraverso/goldberg-seymour 76b97d2544ab1d30f00833e99270c19f964055df
import GSProof.Part04

-- Source module GoldbergSeymour.Claim7B
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's claim (7): the subcase `v₂ ≺ v₁` (Lemma 4.6)

Notation as in `claim7`: `c₁ = φ_η` (interchange `α`/`γ` outside the closed elementary set
`Lm`), `σ = c₁ / P_j` (`P_j = x₃`), `T₀ = stage n`, `X` the `γ'`/`δ n` chain through `P_j`
under `c_γ'`, `E` the exit of `T₀` under `c₁` (from `v₂`), `y` the exit under `σ` (from `v₁`),
and `v₂` in the prefix of `v₁`.

In our setting every `γ_h` is `α₀`, so Jing's first recolouring `μ` is not needed: `τ := γ'`.
With `α'` missing at `v₁` (`α' ≠ γ'`), let `ν = σ / (α₀ ↔ α' outside T₀)` (Jing's `μ₁`) and
`μ₂ = ν / (γ' ↔ γ on C)`, where `C` consists of the vertices outside `Lm` not in the
`γ'`/`γ`-component of `x₃ 1`. The only `γ'`/`γ` boundary edge of `Lm` under `ν` is the first
edge `g₃ 1` of `P_j`; the maximal `γ'`/`γ` chain `P₁` from `xe` leaves `Lm` through it, at
`b_j = x₃ 0`; under `μ₂` the `γ`-edges of `X` are edges of `P₁` after `b_j`. Then `lemma46S`
applies under `μ₂` (`claim7_subB`).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}

set_option maxHeartbeats 8000000 in
/-- **Jing's claim (7), subcase `v₂ ≺ v₁`.** -/
theorem claim7_subB [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEUall : ∀ i ≤ n, ExitUniq ends s e k i)
    (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ n)
    {z₀ : V} (hz₀ : z₀ ∈ stage ends s c e α₀ δ n) (hz₀α : Misses ends s c z₀ α₀)
    (hαδ : α₀ ≠ δ n) {Lm : Finset V} (helL : Elementary ends s c Lm)
    (hT₀L : stage ends s c e α₀ δ n ⊆ Lm)
    (hnoδT : ∀ x ∈ stage ends s c e α₀ δ n, ¬ Misses ends s c x (δ n)) {α : Fin k}
    (hα₀α : α₀ ≠ α) {x₃ : ℕ → V} {g₃ : ℕ → ι} {m₃ : ℕ}
    (hE₃ : IsExit ends s c α (δ n) Lm x₃ g₃ m₃) (hx₃0T : x₃ 0 ∉ stage ends s c e α₀ δ n)
    {γ' : Fin k} (hγ'e : Misses ends s c (ends e).1 γ') (hγ'α₀ : γ' ≠ α₀)
    {γ : Fin k} (hγ : Misses ends s c (x₃ 0) γ)
    (hclα : ∀ g ∈ s, IsBoundary ends Lm g → c g ≠ α)
    (hclγ : ∀ g ∈ s, IsBoundary ends Lm g → c g ≠ γ)
    (hclγ' : ∀ g ∈ s, IsBoundary ends Lm g → c g ≠ γ')
    {X : ℕ → V} {G : ℕ → ι} {MX : ℕ}
    (hX : IsChainPath ends s (kempeSwap ends c α γ' {u | u ∉ Lm}) γ' (δ n) X G MX)
    (hmX : m₃ < MX) (hXx : ∀ l ≤ m₃, X l = x₃ (m₃ - l))
    (hXM : MissAB ends s (kempeSwap ends c α γ' {u | u ∉ Lm}) γ' (δ n) (X MX))
    (hXout : ∀ l ≤ MX, X l ∉ stage ends s c e α₀ δ n)
    {E : ℕ → V} {Eg : ℕ → ι} {ME : ℕ}
    (hE : IsExit ends s (kempeSwap ends c α γ {u | u ∉ Lm}) α₀ (δ n) (stage ends s c e α₀ δ n)
      E Eg ME)
    {y : ℕ → V} {h : ℕ → ι} {M' : ℕ}
    (hY : IsExit ends s (kempeSwap ends (kempeSwap ends c α γ {u | u ∉ Lm}) γ (δ n)
      (pathSet x₃ m₃)) α₀ (δ n) (stage ends s c e α₀ δ n) y h M')
    (hv : E 0 ≠ y 0) {j₁ r₁ : ℕ} (hj₁ : j₁ ≤ n)
    (hr₁ : y 0 ∈ layer ends s c (Wset ends s c e α₀ δ j₁) r₁)
    (hmin₁j : 1 ≤ j₁ → y 0 ∉ stage ends s c e α₀ δ (j₁ - 1))
    (hmin₁r : ∀ r' < r₁, y 0 ∉ layer ends s c (Wset ends s c e α₀ δ j₁) r')
    (hB : E 0 ∈ layer ends s c (Wset ends s c e α₀ δ j₁) r₁) : False := by
  set T₀ := stage ends s c e α₀ δ n with hT₀def
  have hEU : ∀ i < n, ExitUniq ends s e k i := fun i hi => hEUall i hi.le
  have hx₃0L : x₃ 0 ∈ Lm := hE₃.start
  have hxeT : (ends e).1 ∈ T₀ := endsSet_subset_stage n (by simp [endsSet])
  have hxeL : (ends e).1 ∈ Lm := hT₀L hxeT
  have hx₃e : x₃ 0 ≠ (ends e).1 := fun h' => hx₃0T (h' ▸ hxeT)
  have hv1T : y 0 ∈ T₀ := hY.start
  have hv2T : E 0 ∈ T₀ := hE.start
  have hfirst₃ : c (g₃ 1) = δ n := hE₃.first_colour_of hclα
  have hfjJ := hE₃.path.joins 1 le_rfl hE₃.one_le
  simp only [Nat.sub_self] at hfjJ
  have hx₃1L : x₃ 1 ∉ Lm := hE₃.out 1 le_rfl hE₃.one_le
  have hb₃ : IsBoundary ends Lm (g₃ 1) := by
    unfold IsBoundary
    rcases hfjJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨hx₃1L, hx₃0L⟩
    · left; rw [e1, e2]; exact ⟨hx₃0L, hx₃1L⟩
  have hg₃1 : g₃ 1 ∈ s := hE₃.path.mem 1 le_rfl hE₃.one_le
  have hnoδx : ¬ Misses ends s c (x₃ 0) (δ n) := fun hm' =>
    hm' _ hg₃1 hfjJ.incident_right hfirst₃
  have hαδn : α ≠ δ n := fun h' => hclα _ hg₃1 hb₃ (hfirst₃.trans h'.symm)
  have hγδn : γ ≠ δ n := fun h' => hnoδx (h' ▸ hγ)
  have hγ'δn : γ' ≠ δ n := fun h' => hnoδT _ hxeT (h' ▸ hγ'e)
  have hγα₀ : γ ≠ α₀ := fun h' =>
    helL _ hx₃0L z₀ (hT₀L hz₀) (fun h'' => hx₃0T (h'' ▸ hz₀)) γ hγ (h' ▸ hz₀α)
  have hγ'γ : γ' ≠ γ := fun h' => helL _ hxeL _ hx₃0L hx₃e.symm γ' hγ'e (h' ▸ hγ)
  -- `c₁` and `σ`
  have hK₁ : KempeClosed ends s c α γ {u | u ∉ Lm} := kempeClosed_compl_of_colClosed hclα hclγ
  set c₁ := kempeSwap ends c α γ {u | u ∉ Lm} with hc₁def
  have hc₁ : ProperOn ends s c₁ := hc.kempeSwap hK₁
  have hA₁ : AgreeAt ends s c c₁ Lm := agreeAt_kempeSwap_of_disjoint hK₁ (fun v hv h => h hv)
  have hE₃' : IsExit ends s c₁ γ (δ n) Lm x₃ g₃ m₃ :=
    hE₃.swap_compl hK₁ hclα hαδn hγδn
  have hγ₁ : Misses ends s c₁ (x₃ 0) γ := (hA₁.misses_iff hx₃0L γ).mp hγ
  have hK : KempeClosed ends s c₁ γ (δ n) (pathSet x₃ m₃) :=
    hE₃'.path.kempeClosed hc₁ hE₃'.one_le (Or.inl hγ₁) hE₃'.last
  set σ := kempeSwap ends c₁ γ (δ n) (pathSet x₃ m₃) with hσdef
  have hσ : ProperOn ends s σ := hc₁.kempeSwap hK
  have hx₃T : ∀ v ∈ T₀, v ∉ pathSet x₃ m₃ := by
    rintro v hv ⟨l, hl, rfl⟩
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · exact hx₃0T hv
    · exact hE₃.out l hpos hl (hT₀L hv)
  have hAσ : AgreeAt ends s c₁ σ T₀ := agreeAt_kempeSwap_of_disjoint hK hx₃T
  have hA₁T : AgreeAt ends s c c₁ T₀ := hA₁.mono hT₀L
  have hAcσ : AgreeAt ends s c σ T₀ := hA₁T.trans hAσ T₀ Subset.rfl Subset.rfl
  have hdiff : ∀ i ∈ s, σ i ≠ c₁ i →
      (ends i).1 ∈ pathSet x₃ m₃ ∧ (ends i).2 ∈ pathSet x₃ m₃ := by
    intro i hi hne
    obtain ⟨hcol, -, h1⟩ := kempeSwap_ne_cases hne
    exact ⟨h1, (hK i hi hcol).mp h1⟩
  -- the colour `α'`
  obtain ⟨α', hα', hα'γ'⟩ : ∃ α', Misses ends s c (y 0) α' ∧ α' ≠ γ' := by
    by_cases hye : y 0 = (ends e).1
    · rw [hye]; exact exists_misses_ne hdeg he c (Or.inl rfl) γ'
    · obtain ⟨a, ha⟩ := exists_misses hdeg s c (y 0)
      exact ⟨a, ha, fun h' => helL _ (hT₀L hv1T) _ hxeL hye a ha (h' ▸ hγ'e)⟩
  have hα'γ : α' ≠ γ := fun h' =>
    helL _ (hT₀L hv1T) _ hx₃0L (fun h'' => hx₃0T (h'' ▸ hv1T)) α' hα' (h' ▸ hγ)
  have hα'δn : α' ≠ δ n := fun h' => hnoδT _ hv1T (h' ▸ hα')
  -- `ν = μ₁`: interchange `α₀`/`α'` outside `T₀`
  have hclσ : Closed ends s σ T₀ := hAcσ.closed_iff.mp (stage_closed n)
  have hz₀σ : Misses ends s σ z₀ α₀ := (hAcσ.misses_iff hz₀ α₀).mp hz₀α
  have hα'σ : Misses ends s σ (y 0) α' := (hAcσ.misses_iff hv1T α').mp hα'
  have hKν : KempeClosed ends s σ α₀ α' {u | u ∉ T₀} :=
    hclσ.kempeClosed_compl hz₀ hv1T hz₀σ hα'σ
  set ν := kempeSwap ends σ α₀ α' {u | u ∉ T₀} with hνdef
  have hν : ProperOn ends s ν := hσ.kempeSwap hKν
  have hAν : AgreeAt ends s σ ν T₀ := agreeAt_kempeSwap_of_disjoint hKν (fun v hv h => h hv)
  have hνσ : ∀ i, ∀ d, d ≠ α₀ → d ≠ α' → (ν i = d ↔ σ i = d) := by
    intro i d h1 h2
    constructor
    · intro hi
      by_contra hne
      have hne' : ν i ≠ σ i := fun h' => hne (h' ▸ hi)
      obtain ⟨-, hc2, -⟩ := kempeSwap_ne_cases hne'
      rcases hc2 with h' | h'
      · exact h1 (hi.symm.trans h')
      · exact h2 (hi.symm.trans h')
    · intro hi
      have : ν i = σ i :=
        kempeSwap_eq_of_ne (fun h' => h1 (hi.symm.trans h')) (fun h' => h2 (hi.symm.trans h'))
      exact this.trans hi
  have hmν : ∀ v d, d ≠ α₀ → d ≠ α' → (Misses ends s ν v d ↔ Misses ends s σ v d) :=
    fun v d h1 h2 => misses_kempeSwap_of_ne_iff hKν v h1 h2
  have hmσoff : ∀ v, v ∉ pathSet x₃ m₃ → ∀ d, (Misses ends s σ v d ↔ Misses ends s c₁ v d) := by
    intro v hv d
    rw [misses_kempeSwap_iff hK, if_neg hv]
  have hmσbj : ∀ d, (Misses ends s σ (x₃ 0) d ↔
      Misses ends s c₁ (x₃ 0) (Equiv.swap γ (δ n) d)) := by
    intro d
    rw [misses_kempeSwap_iff hK, if_pos (show x₃ 0 ∈ pathSet x₃ m₃ from ⟨0, Nat.zero_le _, rfl⟩)]
  have hLoff : ∀ v ∈ Lm, v ≠ x₃ 0 → v ∉ pathSet x₃ m₃ := by
    rintro v hv hne ⟨l, hl, rfl⟩
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · exact hne rfl
    · exact hE₃.out l hpos hl hv
  -- in `Lm`, under `ν`: `γ'` is missing only at `xe`, `γ` nowhere
  have hγ'ν : ∀ v ∈ Lm, Misses ends s ν v γ' → v = (ends e).1 := by
    intro v hv hm
    rw [hmν v γ' hγ'α₀ hα'γ'.symm] at hm
    by_cases hvb : v = x₃ 0
    · subst hvb
      rw [hmσbj, Equiv.swap_apply_of_ne_of_ne hγ'γ hγ'δn] at hm
      exact (helL _ hx₃0L _ hxeL hx₃e γ' ((hA₁.misses_iff hx₃0L γ').mpr hm) hγ'e).elim
    · rw [hmσoff v (hLoff v hv hvb)] at hm
      by_contra hne
      exact helL _ hv _ hxeL hne γ' ((hA₁.misses_iff hv γ').mpr hm) hγ'e
  have hγν : ∀ v ∈ Lm, ¬ Misses ends s ν v γ := by
    intro v hv hm
    rw [hmν v γ hγα₀ hα'γ.symm] at hm
    by_cases hvb : v = x₃ 0
    · subst hvb
      rw [hmσbj, Equiv.swap_apply_left] at hm
      exact hnoδx ((hA₁.misses_iff hx₃0L _).mpr hm)
    · rw [hmσoff v (hLoff v hv hvb)] at hm
      exact helL _ hv _ hx₃0L hvb γ ((hA₁.misses_iff hv γ).mpr hm) hγ
  -- the only `γ'`/`γ` boundary edge of `Lm` under `ν` is `g₃ 1`
  have hfj : ∀ i ∈ s, IsBoundary ends Lm i → (ν i = γ' ∨ ν i = γ) → i = g₃ 1 := by
    intro i hi hb hcol
    have hσcol : σ i = γ' ∨ σ i = γ := by
      rcases hcol with h' | h'
      · exact Or.inl ((hνσ i γ' hγ'α₀ hα'γ'.symm).mp h')
      · exact Or.inr ((hνσ i γ hγα₀ hα'γ.symm).mp h')
    by_cases hch : σ i = c₁ i
    · rw [hch] at hσcol
      have hcc : c₁ i = c i := by
        by_contra hne
        obtain ⟨hc1, -, -⟩ := kempeSwap_ne_cases hne
        rcases hc1 with h' | h'
        · exact hclα i hi hb h'
        · exact hclγ i hi hb h'
      rw [hcc] at hσcol
      rcases hσcol with h' | h'
      · exact (hclγ' i hi hb h').elim
      · exact (hclγ i hi hb h').elim
    · obtain ⟨h1, h2⟩ := hdiff i hi hch
      obtain ⟨hcol₁, -, -⟩ := kempeSwap_ne_cases hch
      have hinc : Incident ends i (x₃ 0) := by
        unfold IsBoundary at hb
        rcases hb with ⟨hin, -⟩ | ⟨-, hin⟩
        · obtain ⟨l, hl, hl'⟩ := h1
          have hl0 : l = 0 := by
            by_contra hl0
            exact hE₃.out l (by omega) hl (hl' ▸ hin)
          subst hl0
          exact Or.inl hl'.symm
        · obtain ⟨l, hl, hl'⟩ := h2
          have hl0 : l = 0 := by
            by_contra hl0
            exact hE₃.out l (by omega) hl (hl' ▸ hin)
          subst hl0
          exact Or.inr hl'.symm
      rcases hE₃'.path.eq_of_incident hc₁ hE₃'.one_le (Or.inl hγ₁) hE₃'.last hi hcol₁
        (Nat.zero_le _) hinc with ⟨h0, -⟩ | ⟨-, h'⟩
      · omega
      · exact h'
  have hfjν : ν (g₃ 1) = γ := by
    have h1 : c₁ (g₃ 1) = δ n := by
      have : c₁ (g₃ 1) = c (g₃ 1) :=
        kempeSwap_eq_of_ne (by rw [hfirst₃]; exact hαδn.symm) (by rw [hfirst₃]; exact hγδn.symm)
      exact this.trans hfirst₃
    have h2 : σ (g₃ 1) = γ := by
      show kempeSwap ends c₁ γ (δ n) (pathSet x₃ m₃) (g₃ 1) = γ
      rw [kempeSwap_mem_or (Or.inr h1), if_pos (hE₃.path.ends_mem le_rfl hE₃.one_le).1, h1,
        Equiv.swap_apply_right]
    exact (hνσ _ γ hγα₀ hα'γ.symm).mpr h2
  -- the chain `P₁` from `xe`
  have hxeν : Misses ends s ν (ends e).1 γ' :=
    (hmν _ γ' hγ'α₀ hα'γ'.symm).mpr ((hAcσ.misses_iff hxeT γ').mp hγ'e)
  have hxnb := hγν _ hxeL
  unfold Misses at hxnb
  push Not at hxnb
  obtain ⟨i₀, hi₀, hinc₀, hcol₀⟩ := hxnb
  obtain ⟨p₁, q₁, M₁, hM₁, hP₁, hp₁0, hq₁1, hmax⟩ :=
    exists_maxChainPath_from (c := ν) (α := γ') (β := γ) hloop hi₀ hinc₀ (Or.inr hcol₀)
  have hend₁ : MissAB ends s ν γ' γ (p₁ M₁) := by
    apply hP₁.end_missAB_of hν hloop hγ'γ hM₁ _ hmax
    intro i hi hcolI hJi hne
    rw [hp₁0] at hJi
    rw [hq₁1, hcol₀] at hne
    rcases hcolI with h' | h'
    · exact hxeν _ hi hJi.incident_left h'
    · exact hne h'
  have hendL : p₁ M₁ ∉ Lm := by
    intro hin
    rcases hend₁ with h' | h'
    · have h1 := hγ'ν _ hin h'
      have := hP₁.inj M₁ le_rfl 0 (Nat.zero_le _) (h1.trans hp₁0.symm)
      omega
    · exact hγν _ hin h'
  set lw := Nat.findGreatest (fun l => p₁ l ∈ Lm) M₁ with hlwdef
  have hlwL : p₁ lw ∈ Lm :=
    Nat.findGreatest_spec (P := fun l => p₁ l ∈ Lm) (Nat.zero_le _) (hp₁0 ▸ hxeL)
  have hlwM : lw ≤ M₁ := Nat.findGreatest_le M₁
  have hafter : ∀ l, lw < l → l ≤ M₁ → p₁ l ∉ Lm := fun l h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  have hlwlt : lw < M₁ := by
    rcases Nat.lt_or_ge lw M₁ with h' | h'
    · exact h'
    · exact absurd (show lw = M₁ by omega ▸ hlwL) hendL
  have hJw := hP₁.joins (lw + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hJw
  have hbw : IsBoundary ends Lm (q₁ (lw + 1)) := by
    have h1 := hafter (lw + 1) (by omega) (by omega)
    unfold IsBoundary
    rcases hJw with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨h1, hlwL⟩
    · left; rw [e1, e2]; exact ⟨hlwL, h1⟩
  have hqw : q₁ (lw + 1) = g₃ 1 :=
    hfj _ (hP₁.mem _ (by omega) (by omega)) hbw (hP₁.col _ (by omega) (by omega))
  have hpw : p₁ lw = x₃ 0 ∧ p₁ (lw + 1) = x₃ 1 := by
    rw [hqw] at hJw
    rcases hJw with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hfjJ with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact ⟨e2.symm.trans f2, e1.symm.trans f1⟩
    · exact absurd hlwL (by rw [e2.symm.trans f2]; exact hx₃1L)
    · exact absurd hlwL (by rw [e1.symm.trans f1]; exact hx₃1L)
    · exact ⟨e1.symm.trans f1, e2.symm.trans f2⟩
  have hbefore : ∀ l ≤ lw, p₁ l ∈ Lm := by
    by_contra hno
    push Not at hno
    have hex : ∃ l, l ≤ lw ∧ p₁ l ∉ Lm := hno
    obtain ⟨hl'1, hl'2⟩ := Nat.find_spec hex
    have hl'0 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0, hp₁0] at hl'2
      exact hl'2 hxeL
    have hprev : p₁ (Nat.find hex - 1) ∈ Lm := by
      by_contra h'
      exact Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega) ⟨by omega, h'⟩
    have hJ' := hP₁.joins (Nat.find hex) (by omega) (by omega)
    have hb' : IsBoundary ends Lm (q₁ (Nat.find hex)) := by
      unfold IsBoundary
      rcases hJ' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · right; rw [e1, e2]; exact ⟨hl'2, hprev⟩
      · left; rw [e1, e2]; exact ⟨hprev, hl'2⟩
    have h1 := hfj _ (hP₁.mem _ (by omega) (by omega)) hb' (hP₁.col _ (by omega) (by omega))
    have := hP₁.edge_inj (by omega : 1 ≤ Nat.find hex) (by omega) (by omega : 1 ≤ lw + 1)
      (by omega) (h1.trans hqw.symm)
    omega
  -- `C` and `μ₂`
  set C : Set V := {v | v ∉ Lm ∧ v ∉ chain ends s ν γ' γ (x₃ 1)} with hCdef
  have hKC : KempeClosed ends s ν γ' γ C := by
    intro i hi hcol
    have hch := chain_closed hloop s ν γ' γ (x₃ 1) i hi hcol
    have key : ∀ a b : V, ((ends i).1 = a ∧ (ends i).2 = b ∨ (ends i).1 = b ∧ (ends i).2 = a) →
        (a ∈ chain ends s ν γ' γ (x₃ 1) ↔ b ∈ chain ends s ν γ' γ (x₃ 1)) → a ∈ C → b ∈ C := by
      rintro a b hab hiff ⟨haL, hach⟩
      refine ⟨fun hbL => ?_, fun hb => hach (hiff.mpr hb)⟩
      have hbd : IsBoundary ends Lm i := by
        unfold IsBoundary
        rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · right; rw [e1, e2]; exact ⟨haL, hbL⟩
        · left; rw [e1, e2]; exact ⟨hbL, haL⟩
      have hig := hfj i hi hbd hcol
      have ha : a = x₃ 1 := by
        rw [hig] at hab
        rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hfjJ with ⟨f1, f2⟩ | ⟨f1, f2⟩
        · exact e1.symm.trans f1
        · exact absurd hbL (by rw [e2.symm.trans f2]; exact hx₃1L)
        · exact absurd hbL (by rw [e1.symm.trans f1]; exact hx₃1L)
        · exact e2.symm.trans f2
      exact hach (by rw [ha]; exact mem_chain_self s ν γ' γ (x₃ 1))
    exact ⟨key _ _ (Or.inl ⟨rfl, rfl⟩) hch, key _ _ (Or.inr ⟨rfl, rfl⟩) hch.symm⟩
  set μ₂ := kempeSwap ends ν γ' γ C with hμ₂def
  have hμ₂ : ProperOn ends s μ₂ := hν.kempeSwap hKC
  have hAμ₂ : AgreeAt ends s ν μ₂ Lm := agreeAt_kempeSwap_of_disjoint hKC (fun v hv h => h.1 hv)
  have hmμ₂ := fun (v : V) (d : Fin k) => misses_kempeSwap_iff hKC v d
  have hmμ₂δ : ∀ v, (Misses ends s μ₂ v (δ n) ↔ Misses ends s ν v (δ n)) :=
    fun v => misses_kempeSwap_of_ne_iff hKC v hγ'δn.symm hγδn.symm
  have hLC : ∀ v ∈ Lm, v ∉ C := fun v hv h => h.1 hv
  -- `P₁` under `μ₂`
  have hp₁C : ∀ l ≤ M₁, p₁ l ∉ C := by
    rintro l hl ⟨hL, hch⟩
    rcases Nat.lt_or_ge lw l with h' | h'
    · apply hch
      have r1 := hP₁.reachable (lw + 1) (by omega)
      have r2 := hP₁.reachable l hl
      rw [hpw.2] at r1
      exact r1.symm.trans r2
    · exact hL (hbefore l h')
  have hP₁μ : IsChainPath ends s μ₂ γ' γ p₁ q₁ M₁ := hP₁.of_eq fun l h1 h2 => by
    symm
    apply kempeSwap_of_first_notMem
    rcases hP₁.joins l h1 h2 with ⟨e1, -⟩ | ⟨e1, -⟩
    · rw [e1]; exact hp₁C l h2
    · rw [e1]; exact hp₁C (l - 1) (by omega)
  have hend₁μ : MissAB ends s μ₂ γ' γ (p₁ M₁) := by
    rcases hend₁ with h' | h'
    · exact Or.inl (by rw [hmμ₂, if_neg (hp₁C M₁ le_rfl)]; exact h')
    · exact Or.inr (by rw [hmμ₂, if_neg (hp₁C M₁ le_rfl)]; exact h')
  -- agreement with `c` on `T₀`
  have hAcμ : AgreeAt ends s c μ₂ T₀ :=
    (hAcσ.trans hAν T₀ Subset.rfl Subset.rfl).trans hAμ₂ T₀ Subset.rfl hT₀L
  have hstμ : ∀ i ≤ n, stage ends s μ₂ e α₀ δ i = stage ends s c e α₀ δ i :=
    stage_eq_of_agree_adm hc hloop hadm hEU hAcμ
  have hLμ : ∀ j ≤ n, ∀ r, layer ends s μ₂ (Wset ends s μ₂ e α₀ δ j) r =
      layer ends s c (Wset ends s c e α₀ δ j) r :=
    fun j hj r => layer_eq_of_agreeT hc hloop hμ₂ hadm hEU hAcμ hj r
  have hadmμ : Adm ends s e μ₂ α₀ j₁ := by
    rcases hadm.of_agreeAt hAcμ with h0 | h'
    · exact Or.inl (by omega)
    · exact Or.inr h'
  have hsub : stage ends s c e α₀ δ j₁ ⊆ T₀ := stage_mono hj₁
  have hS₁T : layer ends s c (Wset ends s c e α₀ δ j₁) r₁ ⊆ T₀ :=
    (layer_Wset_subset_stage j₁ r₁).trans hsub
  have hmT : ∀ v ∈ T₀, ∀ d, (Misses ends s c v d ↔ Misses ends s μ₂ v d) :=
    fun v hv d => hAcμ.misses_iff hv d
  -- colours of the edges coloured `γ'` or `δ n` under `c_γ'`
  have hKγ' : KempeClosed ends s c α γ' {u | u ∉ Lm} := kempeClosed_compl_of_colClosed hclα hclγ'
  have hσν : ∀ i d, d ≠ α₀ → d ≠ α' → σ i = d → ν i = d := fun i d a b hh =>
    (hνσ i d a b).mpr hh
  have hσc : ∀ i d, c₁ i = d → (d = γ ∨ d = δ n) → (σ i = γ ∨ σ i = δ n) := by
    intro i d hd hdd
    have hcases : σ i = c₁ i ∨ σ i = γ ∨ σ i = δ n := kempeSwap_col_cases i
    rcases hcases with h' | h' | h'
    · rw [h', hd]; exact hdd
    · exact Or.inl h'
    · exact Or.inr h'
  have hedge : ∀ i ∈ s, (kempeSwap ends c α γ' {u | u ∉ Lm} i = γ' ∨
      kempeSwap ends c α γ' {u | u ∉ Lm} i = δ n) →
      (ν i = γ' ∧ (ends i).1 ∈ Lm ∧ (ends i).2 ∈ Lm) ∨
      (ν i = γ ∧ (((ends i).1 ∉ Lm ∧ (ends i).2 ∉ Lm) ∨ i = g₃ 1)) ∨ ν i = δ n := by
    intro i hi hκcol
    rcases hκcol with hκ | hκ
    · by_cases hin : (ends i).1 ∈ Lm
      · have hci : c i = γ' := by
          have : kempeSwap ends c α γ' {u | u ∉ Lm} i = c i :=
            kempeSwap_of_first_notMem (fun h' => h' hin)
          exact this.symm.trans hκ
        have hin2 : (ends i).2 ∈ Lm := by
          by_contra hout
          exact hclγ' i hi (Or.inl ⟨hin, hout⟩) hci
        have hc₁i : c₁ i = γ' := by
          have : c₁ i = c i := kempeSwap_of_first_notMem (fun h' => h' hin)
          exact this.trans hci
        have hσi : σ i = γ' := by
          have : σ i = c₁ i :=
            kempeSwap_eq_of_ne (by rw [hc₁i]; exact hγ'γ) (by rw [hc₁i]; exact hγ'δn)
          exact this.trans hc₁i
        exact Or.inl ⟨hσν i γ' hγ'α₀ hα'γ'.symm hσi, hin, hin2⟩
      · have hci : c i = α := by
          by_cases hcol : c i = α ∨ c i = γ'
          · have hk : kempeSwap ends c α γ' {u | u ∉ Lm} i = Equiv.swap α γ' (c i) := by
              rw [kempeSwap_mem_or hcol, if_pos (show (ends i).1 ∈ {u | u ∉ Lm} from hin)]
            rw [hk] at hκ
            have := congrArg (Equiv.swap α γ') hκ
            rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
          · have hk : kempeSwap ends c α γ' {u | u ∉ Lm} i = c i := kempeSwap_of_not hcol
            exact absurd (Or.inr (hk.symm.trans hκ)) hcol
        have hin2 : (ends i).2 ∉ Lm := by
          intro h2in
          exact hclα i hi (Or.inr ⟨hin, h2in⟩) hci
        have hc₁i : c₁ i = γ := by
          show kempeSwap ends c α γ {u | u ∉ Lm} i = γ
          rw [kempeSwap_mem_or (Or.inl hci), if_pos (show (ends i).1 ∈ {u | u ∉ Lm} from hin),
            hci, Equiv.swap_apply_left]
        rcases hσc i γ hc₁i (Or.inl rfl) with h' | h'
        · exact Or.inr (Or.inl ⟨hσν i γ hγα₀ hα'γ.symm h', Or.inl ⟨hin, hin2⟩⟩)
        · exact Or.inr (Or.inr (hσν i (δ n) hαδ.symm hα'δn.symm h'))
    · have hci : c i = δ n := by
        by_contra hne
        have hne' : kempeSwap ends c α γ' {u | u ∉ Lm} i ≠ c i := fun h' =>
          hne (h'.symm.trans hκ)
        obtain ⟨-, hc2, -⟩ := kempeSwap_ne_cases hne'
        rcases hc2 with h' | h'
        · exact hαδn (h'.symm.trans hκ)
        · exact hγ'δn (h'.symm.trans hκ)
      have hc₁i : c₁ i = δ n := by
        have : c₁ i = c i :=
          kempeSwap_eq_of_ne (by rw [hci]; exact hαδn.symm) (by rw [hci]; exact hγδn.symm)
        exact this.trans hci
      by_cases hch : σ i = c₁ i
      · exact Or.inr (Or.inr (hσν i (δ n) hαδ.symm hα'δn.symm (hch.trans hc₁i)))
      · obtain ⟨hp1, hp2⟩ := hdiff i hi hch
        have hσi : σ i = γ := by
          rcases hσc i (δ n) hc₁i (Or.inr rfl) with h' | h'
          · exact h'
          · exact absurd (h'.trans hc₁i.symm) hch
        refine Or.inr (Or.inl ⟨hσν i γ hγα₀ hα'γ.symm hσi, ?_⟩)
        have hfromL : ∀ a : V, a ∈ pathSet x₃ m₃ → a ∈ Lm → Incident ends i a → i = g₃ 1 := by
          rintro a ⟨t, ht, ht'⟩ haL hinc
          have ht0 : t = 0 := by
            by_contra h0
            exact hE₃.out t (by omega) ht (ht' ▸ haL)
          subst ht0
          rw [← ht'] at hinc
          rcases hE₃'.path.eq_of_incident hc₁ hE₃'.one_le (Or.inl hγ₁) hE₃'.last hi
            (Or.inr hc₁i) (Nat.zero_le _) hinc with ⟨h0, -⟩ | ⟨-, h'⟩
          · omega
          · exact h'
        by_cases hin1 : (ends i).1 ∈ Lm
        · exact Or.inr (hfromL _ hp1 hin1 (Or.inl rfl))
        · by_cases hin2 : (ends i).2 ∈ Lm
          · exact Or.inr (hfromL _ hp2 hin2 (Or.inr rfl))
          · exact Or.inl ⟨hin1, hin2⟩
  have hXcol : ∀ l, 1 ≤ l → l ≤ MX →
      (ν (G l) = γ' ∧ (ends (G l)).1 ∈ Lm ∧ (ends (G l)).2 ∈ Lm) ∨
      (ν (G l) = γ ∧ (((ends (G l)).1 ∉ Lm ∧ (ends (G l)).2 ∉ Lm) ∨ G l = g₃ 1)) ∨
      ν (G l) = δ n := fun l h1 h2 => hedge _ (hX.mem l h1 h2) (hX.col l h1 h2)
  have hPcolμ : ∀ t, 1 ≤ t → t ≤ MX →
      μ₂ (G t) = γ' ∨ μ₂ (G t) = γ ∨ μ₂ (G t) = δ n := by
    intro t h1 h2
    have hcases : μ₂ (G t) = ν (G t) ∨ μ₂ (G t) = γ' ∨ μ₂ (G t) = γ := kempeSwap_col_cases (G t)
    rcases hcases with h' | h' | h'
    · rcases hXcol t h1 h2 with ⟨hh, -⟩ | ⟨hh, -⟩ | hh
      · exact Or.inl (h'.trans hh)
      · exact Or.inr (Or.inl (h'.trans hh))
      · exact Or.inr (Or.inr (h'.trans hh))
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  have hp₁K : KempeClosed ends s ν γ' γ (pathSet p₁ M₁) :=
    hP₁.kempeClosed hν hM₁ (Or.inl (hp₁0 ▸ hxeν)) hend₁
  have hηP : ∀ t, 1 ≤ t → t ≤ MX → μ₂ (G t) = γ → ∃ l, lw < l ∧ l ≤ M₁ ∧ q₁ l = G t := by
    intro t h1 h2 hcol
    have hi := hX.mem t h1 h2
    by_cases hch : μ₂ (G t) = ν (G t)
    · rw [hch] at hcol
      have hnC : (ends (G t)).1 ∉ C := by
        intro hin
        have hsw : μ₂ (G t) = Equiv.swap γ' γ (ν (G t)) := by
          show kempeSwap ends ν γ' γ C (G t) = _
          rw [kempeSwap_mem_or (Or.inr hcol), if_pos hin]
        rw [hch, hcol, Equiv.swap_apply_right] at hsw
        exact hγ'γ hsw.symm
      rcases hXcol t h1 h2 with ⟨hh, -⟩ | ⟨-, hh⟩ | hh
      · exact absurd (hh.symm.trans hcol) hγ'γ
      · rcases hh with ⟨ho1, ho2⟩ | hg
        · have hch1 : (ends (G t)).1 ∈ chain ends s ν γ' γ (x₃ 1) := by
            by_contra h'
            exact hnC ⟨ho1, h'⟩
          have hx1P : x₃ 1 ∈ pathSet p₁ M₁ := ⟨lw + 1, by omega, hpw.2⟩
          obtain ⟨a, ha, ha'⟩ := chain_subset_of_kempeClosed hp₁K hx1P hch1
          have hinc : Incident ends (G t) (p₁ a) := Or.inl ha'.symm
          rcases hP₁.eq_of_incident hν hM₁ (Or.inl (hp₁0 ▸ hxeν)) hend₁ hi (Or.inr hcol) ha hinc
            with ⟨ha1, hq⟩ | ⟨ha1, hq⟩
          · refine ⟨a, ?_, ha, hq.symm⟩
            by_contra hle
            push Not at hle
            exact ho1 (by rw [← ha']; exact hbefore a hle)
          · refine ⟨a + 1, ?_, ha1, hq.symm⟩
            by_contra hle
            push Not at hle
            exact ho1 (by rw [← ha']; exact hbefore a (by omega))
        · exact ⟨lw + 1, by omega, by omega, hqw.trans hg.symm⟩
      · exact absurd (hh.symm.trans hcol) hγδn.symm
    · obtain ⟨hc1, -, hin⟩ := kempeSwap_ne_cases hch
      rcases hXcol t h1 h2 with ⟨hh, hL1, -⟩ | ⟨hh, -⟩ | hh
      · exact (hin.1 hL1).elim
      · have hsw : μ₂ (G t) = Equiv.swap γ' γ (ν (G t)) := by
          show kempeSwap ends ν γ' γ C (G t) = _
          rw [kempeSwap_mem_or (Or.inr hh), if_pos hin]
        rw [hh, Equiv.swap_apply_right] at hsw
        exact (hγ'γ (hsw.symm.trans hcol)).elim
      · rcases hc1 with h' | h'
        · exact (hγ'δn (h'.symm.trans hh)).elim
        · exact (hγδn (h'.symm.trans hh)).elim
  -- the exit from `v₁` and the ear from `v₂` under `μ₂`
  have hSν : SameOn ends s ν μ₂ α' (δ n) :=
    sameOn_kempeSwap _ hα'γ' hα'γ hγ'δn.symm hγδn.symm
  have hYν : IsExit ends s ν α' (δ n) T₀ y h M' :=
    hY.swap_out hclσ hz₀ hz₀σ hv1T hα'σ hαδ hα'δn
  have hYμ : IsExit ends s μ₂ α' (δ n) T₀ y h M' := hYν.of_sameOn hSν
  have hα'μ : Misses ends s μ₂ (y 0) α' := (hmT _ hv1T α').mp hα'
  have hstσc : stage ends s σ e α₀ δ n = T₀ :=
    stage_eq_of_agree_adm hc hloop hadm hEU hAcσ n le_rfl
  have hadmσ : Adm ends s e σ α₀ n := hadm.of_agreeAt hAcσ
  have hst₁ : stage ends s c₁ e α₀ δ n = T₀ :=
    stage_eq_of_agree_adm hc hloop hadm hEU hA₁T n le_rfl
  have hadm₁ : Adm ends s e c₁ α₀ n := hadm.of_agreeAt hA₁T
  have hnoδσ : ∀ w ∈ T₀, ¬ Misses ends s σ w (δ n) := fun w hw h' =>
    hnoδT w hw ((hAcσ.misses_iff hw _).mpr h')
  obtain ⟨⟨l₁, m₁', hl₁, hm₁', hyx₃⟩, ⟨D, Dg, l₂, m₂', hD, hD0, hDout, hm₂', hDx₃⟩⟩ :=
    a3_meets_core (c := σ) (c' := c₁) hσ hloop hc₁ (hEUall n le_rfl) hadmσ hadm₁
      (by rw [hstσc, hst₁]) (by rw [hstσc]; exact hAσ.symm) ⟨z₀, by rw [hstσc]; exact hz₀, hz₀σ⟩
      (by rw [hstσc]; exact hnoδσ) (P := x₃) (MP := m₃)
      (by rw [hstσc]; exact fun l hl h' => hx₃T _ h' ⟨l, hl, rfl⟩)
      (fun i hi hne => hdiff i hi (Ne.symm hne)) (by rw [hstσc]; exact hY)
      (by rw [hstσc]; exact hE) (Ne.symm hv)
  rw [hstσc] at hDout
  have hDν : IsChainPath ends s ν α' (δ n) D Dg l₂ := by
    have := hD.swap_out hclσ hz₀ hv1T hz₀σ hα'σ (hD.out_of_tail hDout)
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hαδ.symm hα'δn.symm] at this
  have hDμ : IsChainPath ends s μ₂ α' (δ n) D Dg l₂ := hDν.of_sameOn hSν
  -- first meetings with `X`
  have hx₃X : ∀ t ≤ m₃, x₃ t ∈ pathSet X MX := fun t ht =>
    ⟨m₃ - t, by omega, by rw [hXx (m₃ - t) (by omega)]; congr 1; omega⟩
  have hmeetY : ∃ l, l ≤ M' ∧ y l ∈ pathSet X MX := ⟨l₁, hl₁, hyx₃ ▸ hx₃X m₁' hm₁'⟩
  have hmeetD : ∃ l, l ≤ l₂ ∧ D l ∈ pathSet X MX := ⟨l₂, le_rfl, hDx₃ ▸ hx₃X m₂' hm₂'⟩
  obtain ⟨a₁, ⟨ha₁, ha₁P⟩, ha₁min⟩ : ∃ l, (l ≤ M' ∧ y l ∈ pathSet X MX) ∧
      ∀ l' < l, ¬ (l' ≤ M' ∧ y l' ∈ pathSet X MX) :=
    ⟨Nat.find hmeetY, Nat.find_spec hmeetY, fun l' h => Nat.find_min hmeetY h⟩
  obtain ⟨b₁, hb₁, hb₁eq⟩ := mem_pathSet.mp ha₁P
  obtain ⟨a₂, ⟨ha₂, ha₂P⟩, ha₂min⟩ : ∃ l, (l ≤ l₂ ∧ D l ∈ pathSet X MX) ∧
      ∀ l' < l, ¬ (l' ≤ l₂ ∧ D l' ∈ pathSet X MX) :=
    ⟨Nat.find hmeetD, Nat.find_spec hmeetD, fun l' h => Nat.find_min hmeetD h⟩
  obtain ⟨b₂, hb₂, hb₂eq⟩ := mem_pathSet.mp ha₂P
  have hb12 : b₁ ≠ b₂ := by
    intro hbb
    have hyD : y a₁ = D a₂ := hb₁eq.symm.trans (by rw [hbb]; exact hb₂eq)
    have hKy : KempeClosed ends s μ₂ α' (δ n) (pathSet y M') :=
      hYμ.path.kempeClosed hμ₂ hYμ.one_le (Or.inl hα'μ) hYμ.last
    have h0 := (hDμ.mono ha₂).mem_start_of_kempeClosed hKy a₂ le_rfl ⟨a₁, ha₁, hyD⟩
    rw [hD0] at h0
    obtain ⟨t, ht, ht'⟩ := mem_pathSet.mp h0
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · exact hv ht'.symm
    · exact hYμ.out t hpos ht (ht' ▸ hv2T)
  -- the third colour `π`
  have helS : Elementary ends s c (layer ends s c (Wset ends s c e α₀ δ j₁) r₁) :=
    fun a ha b hb => helL a (hT₀L (hS₁T ha)) b (hT₀L (hS₁T hb))
  have hendsS : endsSet ends e ⊆ layer ends s c (Wset ends s c e α₀ δ j₁) r₁ :=
    (endsSet_subset_Wset j₁).trans (subset_layer _ r₁)
  obtain ⟨π, hπγ', hπα', z', hz'S, hz'π⟩ := exists_missing_avoid hloop hdeg he helS hendsS γ' α'
  have hπδ : π ≠ δ n := fun h' => hnoδT z' (hS₁T hz'S) (h' ▸ hz'π)
  have hπγ : π ≠ γ := fun h' =>
    helL _ (hT₀L (hS₁T hz'S)) _ hx₃0L (fun h'' => hx₃0T (h'' ▸ hS₁T hz'S)) π hz'π (h' ▸ hγ)
  -- the ends and the inner vertex of `X`
  have hendμ : ∀ v, (Misses ends s ν v γ ∨ Misses ends s ν v γ' ∨ Misses ends s ν v (δ n)) →
      (Misses ends s μ₂ v γ ∨ Misses ends s μ₂ v γ' ∨ Misses ends s μ₂ v (δ n)) := by
    rintro v (h' | h' | h')
    · by_cases hvC : v ∈ C
      · exact Or.inr (Or.inl (by rw [hmμ₂, if_pos hvC, Equiv.swap_apply_left]; exact h'))
      · exact Or.inl (by rw [hmμ₂, if_neg hvC]; exact h')
    · by_cases hvC : v ∈ C
      · exact Or.inl (by rw [hmμ₂, if_pos hvC, Equiv.swap_apply_right]; exact h')
      · exact Or.inr (Or.inl (by rw [hmμ₂, if_neg hvC]; exact h'))
    · exact Or.inr (Or.inr ((hmμ₂δ v).mpr h'))
  have hmνσ3 : ∀ v, (Misses ends s σ v γ ∨ Misses ends s σ v γ' ∨ Misses ends s σ v (δ n)) →
      (Misses ends s ν v γ ∨ Misses ends s ν v γ' ∨ Misses ends s ν v (δ n)) := by
    rintro v (h' | h' | h')
    · exact Or.inl ((hmν v γ hγα₀ hα'γ.symm).mpr h')
    · exact Or.inr (Or.inl ((hmν v γ' hγ'α₀ hα'γ'.symm).mpr h'))
    · exact Or.inr (Or.inr ((hmν v (δ n) hαδ.symm hα'δn.symm).mpr h'))
  have hX0 : X 0 = x₃ m₃ := by
    have := hXx 0 (Nat.zero_le _)
    simpa using this
  have hXm₃ : X m₃ = x₃ 0 := by
    have := hXx m₃ le_rfl
    simpa using this
  have hu : Misses ends s μ₂ (X 0) γ ∨ Misses ends s μ₂ (X 0) γ' ∨
      Misses ends s μ₂ (X 0) (δ n) := by
    apply hendμ
    apply hmνσ3
    rw [hX0]
    have hin : x₃ m₃ ∈ pathSet x₃ m₃ := ⟨m₃, le_rfl, rfl⟩
    rcases hE₃'.last with h' | h'
    · exact Or.inr (Or.inr (by
        show Misses ends s (kempeSwap ends c₁ γ (δ n) (pathSet x₃ m₃)) (x₃ m₃) (δ n)
        rw [misses_kempeSwap_iff hK, if_pos hin, Equiv.swap_apply_right]; exact h'))
    · exact Or.inl (by
        show Misses ends s (kempeSwap ends c₁ γ (δ n) (pathSet x₃ m₃)) (x₃ m₃) γ
        rw [misses_kempeSwap_iff hK, if_pos hin, Equiv.swap_apply_left]; exact h')
  have hXMoff : X MX ∉ pathSet x₃ m₃ := by
    rintro ⟨t, ht, ht'⟩
    have := hX.inj (m₃ - t) (by omega) MX le_rfl (by
      rw [hXx (m₃ - t) (by omega), show m₃ - (m₃ - t) = t by omega]; exact ht')
    omega
  have hvend : Misses ends s μ₂ (X MX) γ ∨ Misses ends s μ₂ (X MX) γ' ∨
      Misses ends s μ₂ (X MX) (δ n) := by
    apply hendμ
    apply hmνσ3
    rcases hXM with h' | h'
    · rw [misses_kempeSwap_iff hKγ'] at h'
      by_cases hvL : X MX ∈ Lm
      · rw [if_neg (fun hh : X MX ∈ {u | u ∉ Lm} => hh hvL)] at h'
        have hxe : X MX = (ends e).1 := by
          by_contra hne
          exact helL _ hvL _ hxeL hne γ' h' hγ'e
        exact (hXout MX le_rfl (hxe ▸ hxeT)).elim
      · rw [if_pos (show X MX ∈ {u | u ∉ Lm} from hvL), Equiv.swap_apply_right] at h'
        have h1 : Misses ends s c₁ (X MX) γ := by
          show Misses ends s (kempeSwap ends c α γ {u | u ∉ Lm}) (X MX) γ
          rw [misses_kempeSwap_iff hK₁, if_pos (show X MX ∈ {u | u ∉ Lm} from hvL),
            Equiv.swap_apply_right]
          exact h'
        exact Or.inl ((hmσoff _ hXMoff γ).mpr h1)
    · have h1 : Misses ends s c (X MX) (δ n) :=
        (misses_kempeSwap_of_ne_iff hKγ' _ hαδn.symm hγ'δn.symm).mp h'
      have h2 : Misses ends s c₁ (X MX) (δ n) :=
        (misses_kempeSwap_of_ne_iff hK₁ _ hαδn.symm hγδn.symm).mpr h1
      exact Or.inr (Or.inr ((hmσoff _ hXMoff _).mpr h2))
  have hωδ : Misses ends s μ₂ (X m₃) (δ n) := by
    rw [hXm₃, hmμ₂δ, hmν _ _ hαδ.symm hα'δn.symm, hmσbj, Equiv.swap_apply_right]
    exact hγ₁
  -- Lemma 4.6 under `μ₂`
  refine lemma46S (c := μ₂) (N := j₁) (j := j₁) (α := α') (β := δ n) (τ := γ') (η := γ) (z := z')
    (π := π) (δ := δ) (α₀ := α₀) (E := y) (Eg := h) (ME := M') (D := D) (Dg := Dg) (MD := a₂)
    (l₂ := a₂) (P := X) (Pq := G) (MP := MX) (mω := m₃) (l₁ := a₁) (m₁ := b₁) (m₂ := b₂)
    (p₁ := p₁) (q₁ := q₁) (M₁ := M₁) (lw := lw) hloop hdeg hno he hNB
    (fun i hi => hEUall i (by omega)) le_rfl hj₁ hμ₂ hadmμ
    (by rw [hstμ j₁ hj₁]; exact hYμ.of_subset hsub (layer_Wset_subset_stage j₁ r₁ hr₁)) hα'μ
    (by rw [hstμ j₁ hj₁]; exact fun x hx h' =>
      hnoδT x (hsub hx) ((hmT x (hsub hx) _).mpr h'))
    (fun h1 => by rw [hstμ _ (by omega)]; exact hmin₁j h1)
    (by rw [hLμ j₁ hj₁]; exact hr₁) (fun m hm => by rw [hLμ j₁ hj₁]; exact hmin₁r m hm)
    (by rw [hLμ j₁ hj₁]; exact hz'S) ((hmT _ (hS₁T hz'S) π).mp hz'π) hπα' hπδ hπγ' hπγ hα'γ' hα'γ
    hγ'δn.symm hγδn.symm hγ'γ
    (by
      rw [hLμ j₁ hj₁]
      intro x hx hm
      have hxL := hT₀L (hS₁T hx)
      rw [hmμ₂, if_neg (hLC x hxL)] at hm
      exact hγν x hxL hm)
    (hDμ.mono ha₂) (by rw [hLμ j₁ hj₁, hD0]; exact hB) (by rw [hD0]; exact hv) le_rfl
    (by rw [hstμ j₁ hj₁]; exact fun l h1 h2 h' => hDout l h1 (by omega) (hsub h'))
    hX.isWalk hX.inj (by rw [hstμ j₁ hj₁]; exact fun t ht h' => hXout t ht (hsub h')) hPcolμ
    hE₃.one_le hmX hωδ hu hvend ha₁ hb12 hb₁ hb₂ hb₁eq.symm hb₂eq.symm
    (fun l hl t ht h' => ha₁min l hl ⟨by omega, ⟨t, ht, h'.symm⟩⟩)
    (fun l hl t ht h' => ha₂min l hl ⟨by omega, ⟨t, ht, h'.symm⟩⟩)
    hP₁μ hM₁ hend₁μ
    (by rw [hLμ j₁ hj₁, hp₁0]; exact hendsS (by simp [endsSet]))
    (by rw [hp₁0]; exact (hmT _ hxeT γ').mp hγ'e) hlwM (hpw.1.trans hXm₃.symm)
    (by
      rw [hstμ j₁ hj₁]
      intro l h1 h2 h'
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt
      · rw [← heq, hpw.1] at h'
        exact hx₃0T (hsub h')
      · exact hafter l hlt h2 (hT₀L (hsub h')))
    hηP

end GoldbergSeymour

-- Source module GoldbergSeymour.LevelExitUniq
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's Lemma 4.1 (A2) for levels, assuming claim (7)

Counterexamples are three `α`/`β`-exit paths with pairwise distinct ends (`CE3`) of a level
`L m` (`m ≤ M`) over stage `n`, with `α ≠ α₀` missing in `L m`. `Q0`: some vertex missing `δ n`
precedes two of the starts.

* `noCE_Q0`: no counterexample with `Q0` (Case I only, `level_caseI`, which keeps `Q0`);
* `noCE`: no counterexample at all (Case I, or Case II `level_caseII` producing a `Q0`
  counterexample), given `Claim7`;
* `levelExitUniq`: hence two exits of `L m` have the same end.

`Claim7` is Jing's claim (7) in the proof of Lemma 4.1 (the stage-`n` exit start survives the
swap on `P_j`), proved separately from Lemmas 4.4 and 4.6.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}

/-- Three exit paths with pairwise distinct ends. -/
structure CE3 (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (X : Finset V) (α β : Fin k)
    (x₁ x₂ x₃ : ℕ → V) (g₁ g₂ g₃ : ℕ → ι) (m₁ m₂ m₃ : ℕ) : Prop where
  e₁ : IsExit ends s c α β X x₁ g₁ m₁
  e₂ : IsExit ends s c α β X x₂ g₂ m₂
  e₃ : IsExit ends s c α β X x₃ g₃ m₃
  d₁₂ : x₁ m₁ ≠ x₂ m₂
  d₁₃ : x₁ m₁ ≠ x₃ m₃
  d₂₃ : x₂ m₂ ≠ x₃ m₃

variable {c : ι → Fin k} {X : Finset V} {α β : Fin k} {x₁ x₂ x₃ : ℕ → V} {g₁ g₂ g₃ : ℕ → ι}
  {m₁ m₂ m₃ : ℕ}

theorem CE3.swap₁₂ (h : CE3 ends s c X α β x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃) :
    CE3 ends s c X α β x₂ x₁ x₃ g₂ g₁ g₃ m₂ m₁ m₃ :=
  ⟨h.e₂, h.e₁, h.e₃, h.d₁₂.symm, h.d₂₃, h.d₁₃⟩

theorem CE3.swap₁₃ (h : CE3 ends s c X α β x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃) :
    CE3 ends s c X α β x₃ x₂ x₁ g₃ g₂ g₁ m₃ m₂ m₁ :=
  ⟨h.e₃, h.e₂, h.e₁, h.d₂₃.symm, h.d₁₃.symm, h.d₁₂.symm⟩

theorem CE3.swap₂₃ (h : CE3 ends s c X α β x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃) :
    CE3 ends s c X α β x₁ x₃ x₂ g₁ g₃ g₂ m₁ m₃ m₂ :=
  ⟨h.e₁, h.e₃, h.e₂, h.d₁₃, h.d₁₂, h.d₂₃.symm⟩

/-- **No ear step for `d = α₀`** when `α₀` is missing in the closed set `T`. -/
theorem EarStep.ne_alpha {α₀ : Fin k} {T Li : Finset V} {v : V} (hTL : T ⊆ Li)
    (hcl : Closed ends s c T) (hαT : ∃ z ∈ T, Misses ends s c z α₀)
    (h : EarStep ends s c α₀ α₀ T Li v) : False := by
  obtain ⟨x, g, M, hP, h0, hM, hint, l, hlM, -, hxv, hvL⟩ := h
  obtain ⟨z, hz, hzα⟩ := hαT
  rcases Nat.lt_or_ge M 2 with h1 | h2
  · obtain rfl : M = 1 := by omega
    obtain rfl : l = 0 := by omega
    exact hvL (hxv ▸ hTL hM)
  · have hJ := hP.joins 1 le_rfl (by omega)
    simp only [Nat.sub_self] at hJ
    have hb : IsBoundary ends T (g 1) := hJ.symm.isBoundary h0 (hint 1 (by omega) (by omega))
    have hcol : c (g 1) = α₀ := by rcases hP.col 1 le_rfl (by omega) with h' | h' <;> exact h'
    exact hcl _ (hP.mem 1 le_rfl (by omega)) hb z hz (hcol ▸ hzα)

/-- A total preorder on a set has a maximum among three of its elements. -/
theorem pick_max3 {R : V → V → Prop} {A : Finset V} (hrefl : ∀ v, R v v)
    (htrans : ∀ u v w, R u v → R v w → R u w)
    (htot : ∀ u ∈ A, ∀ v ∈ A, R u v ∨ R v u) {b₁ b₂ b₃ : V} (h₁ : b₁ ∈ A) (h₂ : b₂ ∈ A)
    (h₃ : b₃ ∈ A) :
    (R b₂ b₁ ∧ R b₃ b₁) ∨ (R b₁ b₂ ∧ R b₃ b₂) ∨ (R b₁ b₃ ∧ R b₂ b₃) := by
  rcases htot _ h₁ _ h₂ with a | a <;> rcases htot _ h₁ _ h₃ with b | b <;>
    rcases htot _ h₂ _ h₃ with c | c
  all_goals first
    | exact Or.inl ⟨by assumption, by assumption⟩
    | exact Or.inr (Or.inl ⟨by assumption, by assumption⟩)
    | exact Or.inr (Or.inr ⟨by assumption, by assumption⟩)
    | exact Or.inl ⟨by assumption, htrans _ _ _ (by assumption) (by assumption)⟩
    | exact Or.inr (Or.inl ⟨htrans _ _ _ (by assumption) (by assumption), by assumption⟩)
    | exact Or.inr (Or.inl ⟨by assumption, htrans _ _ _ (by assumption) (by assumption)⟩)
    | exact Or.inr (Or.inr ⟨htrans _ _ _ (by assumption) (by assumption), by assumption⟩)
    | exact Or.inr (Or.inr ⟨by assumption, htrans _ _ _ (by assumption) (by assumption)⟩)
    | exact Or.inl ⟨htrans _ _ _ (by assumption) (by assumption), by assumption⟩

variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}

/-- A vertex outside the layer `r₃` of the recomputed level comes after the vertices of that
layer (in the new level structure). -/
theorem LPre.of_not_mem_layer {σ : ι → Fin k} {i₃ r₃ : ℕ}
    (hL' : IsLevels ends s σ e α₀ δ n
      (fun j => if j ≤ i₃ then L j else clo ends s σ (insert (w i₃) (L i₃))) w (i₃ + 1))
    (hstL : stage ends s σ e α₀ δ n ⊆ layer ends s σ (insert (w i₃) (L i₃)) r₃)
    (hmono : ∀ t < i₃, L (t + 1) ⊆ layer ends s σ (insert (w i₃) (L i₃)) r₃)
    {v y : V} (hv : v ∈ layer ends s σ (insert (w i₃) (L i₃)) r₃)
    (hy : y ∉ layer ends s σ (insert (w i₃) (L i₃)) r₃) :
    LPre ends s σ e α₀ δ n (fun j => if j ≤ i₃ then L j else clo ends s σ (insert (w i₃) (L i₃)))
      w (i₃ + 1) v y := by
  refine ⟨fun hyst => absurd (hstL hyst) hy, fun t ht r hyr => ?_⟩
  dsimp only at hyr ⊢
  rw [if_pos (show t ≤ i₃ by omega)] at hyr ⊢
  rcases Nat.lt_or_ge t i₃ with hti | hti
  · exfalso
    have h1 := hL'.layer_subset_succ ht r
    try dsimp only at h1
    rw [if_pos (show t ≤ i₃ by omega), if_pos (show t + 1 ≤ i₃ by omega)] at h1
    exact hy (hmono t hti (h1 hyr))
  · obtain rfl : t = i₃ := by omega
    rcases Nat.lt_or_ge r₃ r with hr | hr
    · exact layer_mono _ hr.le hv
    · exact absurd (layer_mono _ hr hyr) hy

set_option maxHeartbeats 1600000 in
/-- **Case I for counterexamples**: the latest start `b₃` gives a counterexample on a
recomputed level with smaller total length, keeping every `δ n`-vertex preceding `b₃`. -/
theorem ce_caseI [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hEUn : ExitUniq ends s e k n) {M : ℕ}
    (helLev : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) → ∀ L' w' m',
      m' ≤ M → IsLevels ends s c' e α₀ δ n L' w' m' → Elementary ends s c' (L' m'))
    (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ (n + 1))
    (hαT : ∃ z₀ ∈ stage ends s c e α₀ δ n, Misses ends s c z₀ α₀)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hmM : m ≤ M) (hα₀α : α₀ ≠ α) {z : V}
    (hz : z ∈ L m) (hzα : Misses ends s c z α)
    (hCE : CE3 ends s c (L m) α β x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃) (hβδ : β ≠ δ n)
    (hl₁ : LPre ends s c e α₀ δ n L w m (x₁ 0) (x₃ 0))
    (hl₂ : LPre ends s c e α₀ δ n L w m (x₂ 0) (x₃ 0)) :
    ∃ (σ : ι → Fin k) (L' : ℕ → Finset V) (m' : ℕ) (γ : Fin k) (y₁ y₂ y₃ : ℕ → V)
      (h₁ h₂ h₃ : ℕ → ι) (M₁ M₂ M₃ : ℕ),
      ProperOn ends s σ ∧ Adm ends s e σ α₀ (n + 1) ∧
      (∃ z₀ ∈ stage ends s σ e α₀ δ n, Misses ends s σ z₀ α₀) ∧ m' ≤ m ∧
      IsLevels ends s σ e α₀ δ n L' w m' ∧ α₀ ≠ β ∧ (∃ z' ∈ L' m', Misses ends s σ z' β) ∧
      CE3 ends s σ (L' m') β γ y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ ∧ M₁ + M₂ + M₃ < m₁ + m₂ + m₃ ∧
      (∀ v ∈ L m, v ≠ x₃ 0 → LPre ends s c e α₀ δ n L w m v (x₃ 0) →
        Misses ends s c v (δ n) → v ∈ L' m' ∧ Misses ends s σ v (δ n) ∧
        LPre ends s σ e α₀ δ n L' w m' v (y₁ 0) ∧ LPre ends s σ e α₀ δ n L' w m' v (y₂ 0)) := by
  set T₀ := stage ends s c e α₀ δ n with hT₀def
  have hTL : T₀ ⊆ L m := hL.stage_subset m le_rfl
  obtain ⟨z₀, hz₀, hz₀α⟩ := hαT
  -- the latest start is not in the stage
  have hb₃T : x₃ 0 ∉ T₀ := by
    intro h
    exact level_exits_not_both_in_stage hc hloop hdeg hL hadm.lower hEU hEUn hz hzα hCE.e₁ hCE.e₃
      hCE.d₁₃ ((LPre.iff_stage hL h (x₁ 0)).mp hl₁) h
  obtain hb | ⟨i₃, hi₃, hb₃i, r₃, hb₃, hb₃min⟩ := hL.exists_pos hCE.e₃.start
  · exact absurd hb hb₃T
  have hb₁ := (LPre.iff_layer hL hi₃ hb₃i hb₃ hb₃min (x₁ 0)).mp hl₁
  have hb₂ := (LPre.iff_layer hL hi₃ hb₃i hb₃ hb₃min (x₂ 0)).mp hl₂
  have hαδ : α₀ ≠ δ n := by
    intro h
    have hs := (hL.2 0 (by omega)).1
    rw [← h] at hs
    exact hs.ne_alpha (fun x hx => by rw [hL.1]; exact hx) (stage_closed n) ⟨z₀, hz₀, hz₀α⟩
  have hel := helLev c hc hadm L w m hmM hL
  obtain ⟨γ, hγ⟩ := exists_misses hdeg s c (x₃ 0)
  have helLev' : ∀ σ' : ι → Fin k, ProperOn ends s σ' → Adm ends s e σ' α₀ (n + 1) → ∀ L' w',
      IsLevels ends s σ' e α₀ δ n L' w' (i₃ + 1) → Elementary ends s σ' (L' (i₃ + 1)) :=
    fun σ' h1 h2 L' w' h3 => helLev σ' h1 h2 L' w' (i₃ + 1) (by omega) h3
  obtain ⟨σ, hσ, hadmσ, hstσ, hL', hlay, hmissσ, hb₃T', hβσ, hβα₀, y₁, y₂, y₃, h₁, h₂, h₃,
    M₁, M₂, M₃, hF₁, hF₂, hF₃, e₁, e₂, e₃, hlt, hy₁, hy₂⟩ :=
    level_caseI hc hloop hL hadm hEU ⟨z₀, hz₀, hz₀α⟩ hαδ hel hα₀α hβδ hz hzα hCE.e₁ hCE.e₂
      hCE.e₃ hCE.d₁₂ hCE.d₁₃ hCE.d₂₃ hi₃ hb₃i hb₃ hb₃min hb₁ hb₂ helLev' hγ
  set W := insert (w i₃) (L i₃) with hWdef
  set T' := clo ends s σ W with hT'def
  have hL'm : (if i₃ + 1 ≤ i₃ then L (i₃ + 1) else T') = T' := if_neg (by omega)
  have hlayT' : layer ends s σ W r₃ ⊆ T' := layer_subset_clo W r₃
  have hstL : stage ends s σ e α₀ δ n ⊆ layer ends s σ W r₃ := by
    rw [hstσ, hlay]
    intro x hx
    exact hL.subset_layer (Nat.zero_le _) hi₃.le r₃ (by rw [hL.1]; exact hx)
  have hmono : ∀ t < i₃, L (t + 1) ⊆ layer ends s σ W r₃ := fun t ht => by
    rw [hlay]; exact hL.subset_layer (by omega) hi₃.le r₃
  refine ⟨σ, _, i₃ + 1, γ, y₁, y₂, y₃, h₁, h₂, h₃, M₁, M₂, M₃, hσ, hadmσ,
    ⟨z₀, by rw [hstσ]; exact hz₀, (hmissσ z₀ (hTL hz₀) (fun h => hb₃T (h ▸ hz₀)) α₀).mp hz₀α⟩,
    by omega, hL', hβα₀.symm, ⟨x₃ 0, by rw [hL'm]; exact hb₃T', hβσ⟩, ?_, hlt, ?_⟩
  · refine ⟨by rw [hL'm]; exact hF₁, by rw [hL'm]; exact hF₂, by rw [hL'm]; exact hF₃,
      by rw [e₁, e₂]; exact hCE.d₁₂, by rw [e₁, e₃]; exact hCE.d₁₃,
      by rw [e₂, e₃]; exact hCE.d₂₃⟩
  · intro v hv hvx hlv hvδ
    have hvlay : v ∈ layer ends s c W r₃ := (LPre.iff_layer hL hi₃ hb₃i hb₃ hb₃min v).mp hlv
    have hvlay' : v ∈ layer ends s σ W r₃ := by rw [hlay]; exact hvlay
    refine ⟨by rw [hL'm]; exact hlayT' hvlay', (hmissσ v hv hvx (δ n)).mp hvδ,
      LPre.of_not_mem_layer hL' hstL hmono hvlay' (by rw [hlay]; exact hy₁),
      LPre.of_not_mem_layer hL' hstL hmono hvlay' (by rw [hlay]; exact hy₂)⟩


/-- **Jing's claim (7)** in the proof of Lemma 4.1, for levels `L m` with `m ≤ M` over stage
`n`: with `P₃` an `α`/`δ n`-exit path of `L m` whose `γ'`/`δ n`-chain under
`c / (G − L m, α, γ')` avoids stage `n` (`γ'` missing at an end of `e`), the swap
`σ = (c / (G − L m, α, γ)) / P₃` (`γ` missing at the start of `P₃`) keeps the stage-`n` exit
start. -/
def Claim7 (ends : ι → V × V) (s : Finset ι) (e : ι) (k n M : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (α₀ : Fin k) (δ : ℕ → Fin k), ProperOn ends s c → Adm ends s e c α₀ (n + 1) →
    (∃ z₀ ∈ stage ends s c e α₀ δ n, Misses ends s c z₀ α₀) → α₀ ≠ δ n →
    ∀ (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ), m ≤ M → IsLevels ends s c e α₀ δ n L w m →
    ∀ α : Fin k, α₀ ≠ α → ∀ z ∈ L m, Misses ends s c z α →
    ∀ (x₁ x₃ : ℕ → V) (g₁ g₃ : ℕ → ι) (m₁ m₃ : ℕ),
      IsExit ends s c α (δ n) (L m) x₁ g₁ m₁ → IsExit ends s c α (δ n) (L m) x₃ g₃ m₃ →
      x₁ m₁ ≠ x₃ m₃ → ∀ i₃ r₃ : ℕ, i₃ < m → x₃ 0 ∉ L i₃ →
      x₃ 0 ∈ layer ends s c (insert (w i₃) (L i₃)) r₃ →
      (∀ r' < r₃, x₃ 0 ∉ layer ends s c (insert (w i₃) (L i₃)) r') →
      x₁ 0 ∈ layer ends s c (insert (w i₃) (L i₃)) r₃ →
      ∀ γ' : Fin k, Misses ends s c (ends e).1 γ' → γ' ≠ α₀ →
      (∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
        (kempeSwap ends c α γ' {u | u ∉ L m}) γ' (δ n)).Reachable (x₃ 0) t) →
      ∀ γ : Fin k, Misses ends s c (x₃ 0) γ →
      ∀ (y : ℕ → V) (h : ℕ → ι) (M' : ℕ),
        IsExit ends s (kempeSwap ends (kempeSwap ends c α γ {u | u ∉ L m}) γ (δ n)
          (pathSet x₃ m₃)) α₀ (δ n) (stage ends s c e α₀ δ n) y h M' →
        ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ),
          IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) y₁ h₁ M₁ ∧ y₁ 0 = y 0

set_option maxHeartbeats 1600000 in
/-- **Case II for counterexamples** (core): `P₁` from the earliest start, `P₃` an exit whose
`γ'`/`δ n`-chain avoids the stage; gives a counterexample with `Q0` on a recomputed level. -/
theorem ce_caseII_core [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hEU : ∀ i < n, ExitUniq ends s e k i) {M : ℕ}
    (helLev : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) → ∀ L' w' m',
      m' ≤ M → IsLevels ends s c' e α₀ δ n L' w' m' → Elementary ends s c' (L' m'))
    (H7 : Claim7 ends s e k n M)
    (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ (n + 1))
    (hαT : ∃ z₀ ∈ stage ends s c e α₀ δ n, Misses ends s c z₀ α₀)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hmM : m ≤ M) (hα₀α : α₀ ≠ α) {z : V}
    (hz : z ∈ L m) (hzα : Misses ends s c z α)
    (hE₁ : IsExit ends s c α (δ n) (L m) x₁ g₁ m₁) (hE₃ : IsExit ends s c α (δ n) (L m) x₃ g₃ m₃)
    (h13 : x₁ m₁ ≠ x₃ m₃) (hl : LPre ends s c e α₀ δ n L w m (x₁ 0) (x₃ 0))
    {γ' : Fin k} (hγ'e : Misses ends s c (ends e).1 γ') (hγ'α₀ : γ' ≠ α₀)
    (hav : ∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
        (kempeSwap ends c α γ' {u | u ∉ L m}) γ' (δ n)).Reachable (x₃ 0) t) :
    ∃ (σ : ι → Fin k) (L' : ℕ → Finset V) (m' : ℕ) (γ : Fin k) (y₁ y₂ y₃ : ℕ → V)
      (h₁ h₂ h₃ : ℕ → ι) (M₁ M₂ M₃ : ℕ),
      ProperOn ends s σ ∧ Adm ends s e σ α₀ (n + 1) ∧
      (∃ z₀ ∈ stage ends s σ e α₀ δ n, Misses ends s σ z₀ α₀) ∧ m' ≤ m ∧
      IsLevels ends s σ e α₀ δ n L' w m' ∧ α₀ ≠ δ n ∧
      (∃ z' ∈ L' m', Misses ends s σ z' (δ n)) ∧
      CE3 ends s σ (L' m') (δ n) γ y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ ∧
      ∃ v ∈ L' m', Misses ends s σ v (δ n) ∧ LPre ends s σ e α₀ δ n L' w m' v (y₁ 0) ∧
        LPre ends s σ e α₀ δ n L' w m' v (y₃ 0) := by
  set T₀ := stage ends s c e α₀ δ n with hT₀def
  have hTL : T₀ ⊆ L m := hL.stage_subset m le_rfl
  obtain ⟨z₀, hz₀, hz₀α⟩ := hαT
  have hb₃T : x₃ 0 ∉ T₀ := fun h => hav _ h (SimpleGraph.Reachable.refl _)
  obtain hb | ⟨i₃, hi₃, hb₃i, r₃, hb₃, hb₃min⟩ := hL.exists_pos hE₃.start
  · exact absurd hb hb₃T
  have hb₁ := (LPre.iff_layer hL hi₃ hb₃i hb₃ hb₃min (x₁ 0)).mp hl
  have hαδ : α₀ ≠ δ n := by
    intro h
    have hs := (hL.2 0 (by omega)).1
    rw [← h] at hs
    exact hs.ne_alpha (fun x hx => by rw [hL.1]; exact hx) (stage_closed n) ⟨z₀, hz₀, hz₀α⟩
  have hel := helLev c hc hadm L w m hmM hL
  obtain ⟨γ, hγ⟩ := exists_misses hdeg s c (x₃ 0)
  have helLev' : ∀ σ' : ι → Fin k, ProperOn ends s σ' → Adm ends s e σ' α₀ (n + 1) → ∀ L' w',
      IsLevels ends s σ' e α₀ δ n L' w' (i₃ + 1) → Elementary ends s σ' (L' (i₃ + 1)) :=
    fun σ' h1 h2 L' w' h3 => helLev σ' h1 h2 L' w' (i₃ + 1) (by omega) h3
  have hEx := H7 c α₀ δ hc hadm ⟨z₀, hz₀, hz₀α⟩ hαδ L w m hmM hL α hα₀α z hz hzα x₁ x₃ g₁ g₃
    m₁ m₃ hE₁ hE₃ h13 i₃ r₃ hi₃ hb₃i hb₃ hb₃min hb₁ γ' hγ'e hγ'α₀ hav γ hγ
  obtain ⟨σ, hσ, hadmσ, hstσ, hL', hlay, hmissσ, hb₃T', hβσ, y₁, y₃, h₁, h₃, M₁, M₃, hF₁, hF₃,
    e₁, e₃, hy₁, hy₃⟩ :=
    level_caseII hc hloop hL hadm hEU ⟨z₀, hz₀, hz₀α⟩ hαδ hel hα₀α hz hzα hE₁ hE₃ h13 hi₃ hb₃i
      hb₃ hb₃min hb₁ helLev' hγ hEx
  set W := insert (w i₃) (L i₃) with hWdef
  set T' := clo ends s σ W with hT'def
  have hL'm : (if i₃ + 1 ≤ i₃ then L (i₃ + 1) else T') = T' := if_neg (by omega)
  have helT' : Elementary ends s σ T' := by
    have := helLev' σ hσ hadmσ _ w hL'
    simpa using this
  have hne13 : y₁ M₁ ≠ y₃ M₃ := by rw [e₁, e₃]; exact h13
  obtain ⟨y₂, h₂, M₂, hF₂, hn21, hn23⟩ :=
    exists_third_exit hσ hloop (clo_closed W) helT' hb₃T' hβσ hF₁ hF₃ hne13
  have hstL : stage ends s σ e α₀ δ n ⊆ layer ends s σ W r₃ := by
    rw [hstσ, hlay]
    intro x hx
    exact hL.subset_layer (Nat.zero_le _) hi₃.le r₃ (by rw [hL.1]; exact hx)
  have hmono : ∀ t < i₃, L (t + 1) ⊆ layer ends s σ W r₃ := fun t ht => by
    rw [hlay]; exact hL.subset_layer (by omega) hi₃.le r₃
  have hb₃lay : x₃ 0 ∈ layer ends s σ W r₃ := by rw [hlay]; exact hb₃
  refine ⟨σ, _, i₃ + 1, γ, y₁, y₂, y₃, h₁, h₂, h₃, M₁, M₂, M₃, hσ, hadmσ,
    ⟨z₀, by rw [hstσ]; exact hz₀, (hmissσ z₀ (hTL hz₀) (fun h => hb₃T (h ▸ hz₀)) α₀).mp hz₀α⟩,
    by omega, hL', hαδ, ⟨x₃ 0, by rw [hL'm]; exact hb₃T', hβσ⟩, ?_,
    x₃ 0, by rw [hL'm]; exact hb₃T', hβσ, ?_, ?_⟩
  · exact ⟨by rw [hL'm]; exact hF₁, by rw [hL'm]; exact hF₂, by rw [hL'm]; exact hF₃,
      hn21.symm, hne13, hn23⟩
  · exact LPre.of_not_mem_layer hL' hstL hmono hb₃lay (by rw [hlay]; exact hy₁)
  · rcases hy₃ with h | h
    · rw [h]; exact LPre.refl _
    · exact LPre.of_not_mem_layer hL' hstL hmono hb₃lay (by rw [hlay]; exact h)


/-- The latest of three distinct elements can be chosen different from `v` when `v` precedes two
of them. -/
theorem pick_latest_ne {R : V → V → Prop} {A : Finset V} (hrefl : ∀ v, R v v)
    (htrans : ∀ u v w, R u v → R v w → R u w)
    (htot : ∀ u ∈ A, ∀ v ∈ A, R u v ∨ R v u) {b₁ b₂ b₃ : V} (h₁ : b₁ ∈ A) (h₂ : b₂ ∈ A)
    (h₃ : b₃ ∈ A) (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃) {v : V}
    (hQ : (R v b₁ ∧ R v b₂) ∨ (R v b₁ ∧ R v b₃) ∨ (R v b₂ ∧ R v b₃)) :
    (R b₂ b₁ ∧ R b₃ b₁ ∧ b₁ ≠ v ∧ R v b₁) ∨ (R b₁ b₂ ∧ R b₃ b₂ ∧ b₂ ≠ v ∧ R v b₂) ∨
      (R b₁ b₃ ∧ R b₂ b₃ ∧ b₃ ≠ v ∧ R v b₃) := by
  have hv : R v b₁ ∨ R v b₂ ∨ R v b₃ := by
    rcases hQ with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  rcases pick_max3 hrefl htrans htot h₁ h₂ h₃ with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
  · by_cases hb : b₁ = v
    · subst hb
      rcases hQ with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
      · exact Or.inr (Or.inl ⟨h, htrans _ _ _ a2 h, h12.symm, h⟩)
      · exact Or.inr (Or.inr ⟨h, htrans _ _ _ a1 h, h13.symm, h⟩)
      · exact Or.inr (Or.inl ⟨h, htrans _ _ _ a2 h, h12.symm, h⟩)
    · refine Or.inl ⟨a1, a2, hb, ?_⟩
      rcases hv with h | h | h
      · exact h
      · exact htrans _ _ _ h a1
      · exact htrans _ _ _ h a2
  · by_cases hb : b₂ = v
    · subst hb
      rcases hQ with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inl ⟨h, htrans _ _ _ a2 h, h12, h⟩
      · exact Or.inr (Or.inr ⟨htrans _ _ _ a1 h, h, h23.symm, h⟩)
      · exact Or.inr (Or.inr ⟨htrans _ _ _ a1 h, h, h23.symm, h⟩)
    · refine Or.inr (Or.inl ⟨a1, a2, hb, ?_⟩)
      rcases hv with h | h | h
      · exact htrans _ _ _ h a1
      · exact h
      · exact htrans _ _ _ h a2
  · by_cases hb : b₃ = v
    · subst hb
      rcases hQ with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl ⟨htrans _ _ _ a2 h, h, h13, h⟩
      · exact Or.inl ⟨htrans _ _ _ a2 h, h, h13, h⟩
      · exact Or.inr (Or.inl ⟨htrans _ _ _ a1 h, h, h23, h⟩)
    · refine Or.inr (Or.inr ⟨a1, a2, hb, ?_⟩)
      rcases hv with h | h | h
      · exact htrans _ _ _ h a1
      · exact htrans _ _ _ h a2
      · exact h

/-- The starts of the three exits of a counterexample are distinct. -/
theorem CE3.starts_ne (hc : ProperOn ends s c) {z : V} (hcl : Closed ends s c X) (hz : z ∈ X) (hzα : Misses ends s c z α)
    (h : CE3 ends s c X α β x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃) :
    x₁ 0 ≠ x₂ 0 ∧ x₁ 0 ≠ x₃ 0 ∧ x₂ 0 ≠ x₃ 0 :=
  ⟨fun h' => h.d₁₂ (h.e₁.eq_end_of_eq_start hc hcl ⟨z, hz, hzα⟩ h.e₂ h'),
    fun h' => h.d₁₃ (h.e₁.eq_end_of_eq_start hc hcl ⟨z, hz, hzα⟩ h.e₃ h'),
    fun h' => h.d₂₃ (h.e₂.eq_end_of_eq_start hc hcl ⟨z, hz, hzα⟩ h.e₃ h')⟩


/-- `v` misses `δ n` and precedes two of the three starts (Jing's `Q = 0`). -/
def Q0 (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (e : ι) (α₀ : Fin k) (δ : ℕ → Fin k)
    (n : ℕ) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ) (b₁ b₂ b₃ : V) : Prop :=
  ∃ v ∈ L m, Misses ends s c v (δ n) ∧
    ((LPre ends s c e α₀ δ n L w m v b₁ ∧ LPre ends s c e α₀ δ n L w m v b₂) ∨
      (LPre ends s c e α₀ δ n L w m v b₁ ∧ LPre ends s c e α₀ δ n L w m v b₃) ∨
      (LPre ends s c e α₀ δ n L w m v b₂ ∧ LPre ends s c e α₀ δ n L w m v b₃))

/-- **No counterexample with `Q = 0`** (Case I only). -/
theorem noCE_Q0 [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hEUn : ExitUniq ends s e k n) {M : ℕ}
    (helLev : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) → ∀ L' w' m',
      m' ≤ M → IsLevels ends s c' e α₀ δ n L' w' m' → Elementary ends s c' (L' m')) (N : ℕ) :
    ∀ (c : ι → Fin k), ProperOn ends s c → Adm ends s e c α₀ (n + 1) →
      (∃ z₀ ∈ stage ends s c e α₀ δ n, Misses ends s c z₀ α₀) →
      ∀ (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ), m ≤ M → IsLevels ends s c e α₀ δ n L w m →
      ∀ α β : Fin k, α₀ ≠ α → ∀ z ∈ L m, Misses ends s c z α →
      ∀ (x₁ x₂ x₃ : ℕ → V) (g₁ g₂ g₃ : ℕ → ι) (m₁ m₂ m₃ : ℕ),
        CE3 ends s c (L m) α β x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃ → m₁ + m₂ + m₃ ≤ N →
        Q0 ends s c e α₀ δ n L w m (x₁ 0) (x₂ 0) (x₃ 0) → False := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro c hc hadm hαT L w m hmM hL α β hα₀α z hz hzα x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃ hCE hN hQ
  obtain ⟨v, hv, hvδ, hQ⟩ := hQ
  have hcl := hL.closed le_rfl
  have hβ := hCE.e₁.notMissing_snd hcl ⟨z, hz, hzα⟩
  have hβδ : β ≠ δ n := fun h => hβ v hv (h ▸ hvδ)
  obtain ⟨n12, n13, n23⟩ := hCE.starts_ne hc hcl hz hzα
  have htot : ∀ u ∈ L m, ∀ u' ∈ L m, LPre ends s c e α₀ δ n L w m u u' ∨
      LPre ends s c e α₀ δ n L w m u' u := fun u hu u' hu' => LPre.total hL hu hu'
  -- apply Case I with the latest start in position 3 and recurse
  have step : ∀ {y₁ y₂ y₃ : ℕ → V} {h₁ h₂ h₃ : ℕ → ι} {M₁ M₂ M₃ : ℕ},
      CE3 ends s c (L m) α β y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ → M₁ + M₂ + M₃ ≤ N →
      LPre ends s c e α₀ δ n L w m (y₁ 0) (y₃ 0) → LPre ends s c e α₀ δ n L w m (y₂ 0) (y₃ 0) →
      y₃ 0 ≠ v → LPre ends s c e α₀ δ n L w m v (y₃ 0) → False := by
    intro y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ hC hM hl1 hl2 hne hv3
    obtain ⟨σ, L', m', γ, u₁, u₂, u₃, k₁, k₂, k₃, N₁, N₂, N₃, hσ, hadmσ, hαTσ, hm', hL',
      hα₀β, ⟨z', hz', hz'β⟩, hC', hlt, hQt⟩ :=
      ce_caseI hloop hdeg hEU hEUn helLev hc hadm hαT hL hmM hα₀α hz hzα hC hβδ hl1 hl2
    obtain ⟨hvL', hvδ', hp1, hp2⟩ := hQt v hv (Ne.symm hne) hv3 hvδ
    exact IH _ (by omega) σ hσ hadmσ hαTσ L' w m' (hm'.trans hmM) hL' β γ hα₀β z' hz' hz'β
      u₁ u₂ u₃ k₁ k₂ k₃ N₁ N₂ N₃ hC' le_rfl ⟨v, hvL', hvδ', Or.inl ⟨hp1, hp2⟩⟩
  rcases pick_latest_ne (R := LPre ends s c e α₀ δ n L w m) LPre.refl
      (fun _ _ _ h₁ h₂ => h₁.trans h₂) htot hCE.e₁.start hCE.e₂.start hCE.e₃.start n12 n13 n23
      hQ with ⟨a1, a2, hne, hvb⟩ | ⟨a1, a2, hne, hvb⟩ | ⟨a1, a2, hne, hvb⟩
  · exact step hCE.swap₁₃ (by omega) a2 a1 hne hvb
  · exact step hCE.swap₂₃ (by omega) a1 a2 hne hvb
  · exact step hCE (by omega) a1 a2 hne hvb


/-- Of two exits of `L m` with different ends, the `γ'`/`δ n`-chain (after `c / (G − L m, α, γ')`)
of one of the starts avoids stage `n` (exit uniqueness for stage `n`). -/
theorem chain_avoids_stage [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hEU : ∀ i < n, ExitUniq ends s e k i) (hEUn : ExitUniq ends s e k n)
    (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ (n + 1))
    (hL : IsLevels ends s c e α₀ δ n L w m) {z : V} (hz : z ∈ L m) (hzα : Misses ends s c z α)
    {γ' : Fin k} (hγ'e : Misses ends s c (ends e).1 γ')
    {y₁ y₂ : ℕ → V} {h₁ h₂ : ℕ → ι} {M₁ M₂ : ℕ} (hE₁ : IsExit ends s c α (δ n) (L m) y₁ h₁ M₁)
    (hE₂ : IsExit ends s c α (δ n) (L m) y₂ h₂ M₂) (hne : y₁ M₁ ≠ y₂ M₂) :
    (∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
        (kempeSwap ends c α γ' {u | u ∉ L m}) γ' (δ n)).Reachable (y₁ 0) t) ∨
      (∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
        (kempeSwap ends c α γ' {u | u ∉ L m}) γ' (δ n)).Reachable (y₂ 0) t) := by
  set T₀ := stage ends s c e α₀ δ n with hT₀def
  have hTL : T₀ ⊆ L m := hL.stage_subset m le_rfl
  have hcl := hL.closed le_rfl
  have hu : (ends e).1 ∈ T₀ := endsSet_subset_stage n (by simp [endsSet])
  have hβ := hE₁.notMissing_snd hcl ⟨z, hz, hzα⟩
  have hαβ : α ≠ δ n := fun h => hβ z hz (h ▸ hzα)
  have hγβ : γ' ≠ δ n := fun h => hβ _ (hTL hu) (h ▸ hγ'e)
  have hK : KempeClosed ends s c α γ' {u | u ∉ L m} := hcl.kempeClosed_compl hz (hTL hu) hzα hγ'e
  set c' := kempeSwap ends c α γ' {u | u ∉ L m} with hc'def
  have hc' : ProperOn ends s c' := hc.kempeSwap hK
  have hAg : AgreeAt ends s c c' (L m) := agreeAt_kempeSwap_of_disjoint hK fun v hv h => h hv
  have hst : stage ends s c' e α₀ δ n = T₀ :=
    stage_eq_of_agree_adm hc hloop hadm.lower hEU (hAg.mono hTL) n le_rfl
  have hadm' : Adm ends s e c' α₀ (n + 1) := hadm.of_agreeAt' (hAg.mono hTL)
  have hE₁' := hE₁.swap_out hcl hz hzα (hTL hu) hγ'e hαβ hγβ
  have hE₂' := hE₂.swap_out hcl hz hzα (hTL hu) hγ'e hαβ hγβ
  have hγ'c : Misses ends s c' (ends e).1 γ' := (hAg.misses_iff (hTL hu) γ').mp hγ'e
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨t₁, ht₁, hr₁⟩, ⟨t₂, ht₂, hr₂⟩⟩ := hcon
  have mk : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ} {t : V}, IsExit ends s c' γ' (δ n) (L m) y h M →
      t ∈ T₀ → (kempeGraph ends s c' γ' (δ n)).Reachable (y 0) t →
      ∃ (x : ℕ → V) (g : ℕ → ι) (Mx : ℕ),
        IsExit ends s c' γ' (δ n) (stage ends s c' e α₀ δ n) x g Mx ∧ x Mx = y M := by
    intro y h M t hE ht hr
    have hrM := hE.path.reachable M le_rfl
    obtain ⟨x, g, Mx, hF, hxM⟩ := exists_exit_of_reachable (hrM.symm.trans hr) ht
      (fun h' => hE.out M hE.one_le le_rfl (hTL h')) hE.last
    exact ⟨x, g, Mx, by rw [hst]; exact hF, hxM⟩
  obtain ⟨x₁', g₁', M₁', hF₁, e₁⟩ := mk hE₁' ht₁ hr₁
  obtain ⟨x₂', g₂', M₂', hF₂, e₂⟩ := mk hE₂' ht₂ hr₂
  exact hne (e₁.symm.trans ((hEUn c' α₀ δ hc' hadm'.lower γ' (δ n)
    ⟨(ends e).1, by rw [hst]; exact hu, hγ'c⟩ _ _ _ _ _ _ hF₁ hF₂).trans e₂))

/-- **No counterexample** (Jing's Lemma 4.1 for levels), given claim (7). -/
theorem noCE [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (he : e ∉ s) (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hEUn : ExitUniq ends s e k n) {M : ℕ}
    (helLev : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) → ∀ L' w' m',
      m' ≤ M → IsLevels ends s c' e α₀ δ n L' w' m' → Elementary ends s c' (L' m'))
    (H7 : Claim7 ends s e k n M) (N : ℕ) :
    ∀ (c : ι → Fin k), ProperOn ends s c → Adm ends s e c α₀ (n + 1) →
      (∃ z₀ ∈ stage ends s c e α₀ δ n, Misses ends s c z₀ α₀) →
      ∀ (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ), m ≤ M → IsLevels ends s c e α₀ δ n L w m →
      ∀ α β : Fin k, α₀ ≠ α → ∀ z ∈ L m, Misses ends s c z α →
      ∀ (x₁ x₂ x₃ : ℕ → V) (g₁ g₂ g₃ : ℕ → ι) (m₁ m₂ m₃ : ℕ),
        CE3 ends s c (L m) α β x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃ → m₁ + m₂ + m₃ ≤ N → False := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro c hc hadm hαT L w m hmM hL α β hα₀α z hz hzα x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃ hCE hN
  have htot : ∀ u ∈ L m, ∀ u' ∈ L m, LPre ends s c e α₀ δ n L w m u u' ∨
      LPre ends s c e α₀ δ n L w m u' u := fun u hu u' hu' => LPre.total hL hu hu'
  by_cases hβδ : β = δ n
  · subst hβδ
    -- Case II: the earliest start gives `P₁`, a later one with a free chain gives `P₃`
    obtain ⟨γ', hγ'e, hγ'ne⟩ := exists_misses_ne hdeg he c (x := (ends e).1) (Or.inl rfl) α₀
    have core : ∀ {y₁ y₂ y₃ : ℕ → V} {h₁ h₂ h₃ : ℕ → ι} {M₁ M₂ M₃ : ℕ},
        CE3 ends s c (L m) α (δ n) y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ →
        LPre ends s c e α₀ δ n L w m (y₁ 0) (y₂ 0) →
        LPre ends s c e α₀ δ n L w m (y₁ 0) (y₃ 0) → False := by
      intro y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ hC hl2 hl3
      have fin : ∀ {u : ℕ → V} {hu : ℕ → ι} {Mu : ℕ},
          IsExit ends s c α (δ n) (L m) u hu Mu → y₁ M₁ ≠ u Mu →
          LPre ends s c e α₀ δ n L w m (y₁ 0) (u 0) →
          (∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
            (kempeSwap ends c α γ' {u | u ∉ L m}) γ' (δ n)).Reachable (u 0) t) → False := by
        intro u hu Mu hEu hne hl hav
        obtain ⟨σ, L', m', γ, v₁, v₂, v₃, k₁, k₂, k₃, N₁, N₂, N₃, hσ, hadmσ, hαTσ, hm', hL',
          hαδ, ⟨z', hz', hz'δ⟩, hC', v, hv, hvδ, hp1, hp3⟩ :=
          ce_caseII_core hloop hdeg hEU helLev H7 hc hadm hαT hL hmM hα₀α hz hzα hC.e₁ hEu
            hne hl hγ'e hγ'ne hav
        exact noCE_Q0 hloop hdeg hEU hEUn helLev _ σ hσ hadmσ hαTσ L' w m' (hm'.trans hmM)
          hL' (δ n) γ hαδ z' hz' hz'δ v₁ v₂ v₃ k₁ k₂ k₃ N₁ N₂ N₃ hC' le_rfl
          ⟨v, hv, hvδ, Or.inr (Or.inl ⟨hp1, hp3⟩)⟩
      rcases chain_avoids_stage hloop hEU hEUn hc hadm hL hz hzα hγ'e hC.e₂ hC.e₃ hC.d₂₃ with
        hav | hav
      · exact fin hC.e₂ hC.d₁₂ hl2 hav
      · exact fin hC.e₃ hC.d₁₃ hl3 hav
    rcases pick_max3 (R := fun u u' => LPre ends s c e α₀ δ n L w m u' u)
        (fun _ => LPre.refl _) (fun _ _ _ h₁ h₂ => h₂.trans h₁)
        (fun u hu u' hu' => (htot u hu u' hu').symm) hCE.e₁.start hCE.e₂.start hCE.e₃.start with
      ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact core hCE a1 a2
    · exact core hCE.swap₁₂ a1 a2
    · exact core hCE.swap₁₃ a2 a1
  · -- Case I with the latest start in position 3
    have step : ∀ {y₁ y₂ y₃ : ℕ → V} {h₁ h₂ h₃ : ℕ → ι} {M₁ M₂ M₃ : ℕ},
        CE3 ends s c (L m) α β y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ → M₁ + M₂ + M₃ ≤ N →
        LPre ends s c e α₀ δ n L w m (y₁ 0) (y₃ 0) →
        LPre ends s c e α₀ δ n L w m (y₂ 0) (y₃ 0) → False := by
      intro y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ hC hM hl1 hl2
      obtain ⟨σ, L', m', γ, u₁, u₂, u₃, k₁, k₂, k₃, N₁, N₂, N₃, hσ, hadmσ, hαTσ, hm', hL',
        hα₀β, ⟨z', hz', hz'β⟩, hC', hlt, -⟩ :=
        ce_caseI hloop hdeg hEU hEUn helLev hc hadm hαT hL hmM hα₀α hz hzα hC hβδ hl1 hl2
      exact IH _ (by omega) σ hσ hadmσ hαTσ L' w m' (hm'.trans hmM) hL' β γ hα₀β z' hz' hz'β
        u₁ u₂ u₃ k₁ k₂ k₃ N₁ N₂ N₃ hC' le_rfl
    rcases pick_max3 (R := LPre ends s c e α₀ δ n L w m) LPre.refl
        (fun _ _ _ h₁ h₂ => h₁.trans h₂) htot hCE.e₁.start hCE.e₂.start hCE.e₃.start with
      ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact step hCE.swap₁₃ (by omega) a2 a1
    · exact step hCE.swap₂₃ (by omega) a1 a2
    · exact step hCE (by omega) a1 a2

/-- **Exit uniqueness for levels** (Jing's Lemma 4.1, interchangeability), given claim (7):
two `α`/`β`-exit paths of `L m` (`α ≠ α₀` missing in `L m`) have the same end. -/
theorem levelExitUniq [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (he : e ∉ s) (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hEUn : ExitUniq ends s e k n) {M : ℕ}
    (helLev : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) → ∀ L' w' m',
      m' ≤ M → IsLevels ends s c' e α₀ δ n L' w' m' → Elementary ends s c' (L' m'))
    (H7 : Claim7 ends s e k n M) (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ (n + 1))
    (hαT : ∃ z₀ ∈ stage ends s c e α₀ δ n, Misses ends s c z₀ α₀)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hmM : m ≤ M) (hα₀α : α₀ ≠ α) {z : V}
    (hz : z ∈ L m) (hzα : Misses ends s c z α)
    (hE₁ : IsExit ends s c α β (L m) x₁ g₁ m₁) (hE₂ : IsExit ends s c α β (L m) x₂ g₂ m₂) :
    x₁ m₁ = x₂ m₂ := by
  by_contra hne
  obtain ⟨x₃, g₃, m₃, hE₃, h31, h32⟩ := exists_third_exit hc hloop (hL.closed le_rfl)
    (helLev c hc hadm L w m hmM hL) hz hzα hE₁ hE₂ hne
  exact noCE hloop hdeg he hEU hEUn helLev H7 _ c hc hadm hαT L w m hmM hL α β hα₀α z hz hzα
    x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃ ⟨hE₁, hE₂, hE₃, hne, h31.symm, h32.symm⟩ le_rfl

end GoldbergSeymour

-- Source module GoldbergSeymour.Claim7
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's claim (7) in the proof of Lemma 4.1

`claim7`: with `φ_η = c₁` (interchange `α`/`γ` outside the level `L m`) and `σ = c₁ / P_j`
(`P_j = x₃`, a `γ`/`δ n` exit path of `L m`), the stage `T₀ = stage n` has the same
`α₀`/`δ n` exit vertex under `σ` as under `c`.

If the exit vertex changes from `v₂` to `v₁`, the old exit path and an ear at `v₁` meet `P_j`
(`a3_meets_core`), hence the `γ'`/`δ n` chain `P` through `P_j` under `c_γ'` (`chain_through`),
which avoids the stage. If `v₁` precedes `v₂` this contradicts Lemma 4.4 (`a3_tail`); if `v₂`
precedes `v₁` it contradicts Lemma 4.6 (`lemma46S`) after Jing's recolourings `μ`, `μ₁`, `μ₂`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι}

/-- A closed elementary set in which `a` is missing and `b` is not has an `a`/`b` exit path. -/
theorem exists_set_exit (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {T : Finset V} (hel : Elementary ends s c T) {a b : Fin k} {z₀ : V} (hz₀ : z₀ ∈ T)
    (hz₀a : Misses ends s c z₀ a) (hnob : ∀ x ∈ T, ¬ Misses ends s c x b) (hab : a ≠ b) :
    ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), IsExit ends s c a b T x g m := by
  have hnb := hnob z₀ hz₀
  unfold Misses at hnb
  push Not at hnb
  obtain ⟨i₀, hi₀, hinc, hcol⟩ := hnb
  obtain ⟨X, G, MX, hM1, hX, hX0, hG1, hmax⟩ :=
    exists_maxChainPath_from (c := c) (α := a) (β := b) hloop hi₀ hinc (Or.inr hcol)
  have hend : MissAB ends s c a b (X MX) := by
    apply hX.end_missAB_of hc hloop hab hM1 _ hmax
    intro i hi hcolI hJi hne
    rw [hX0] at hJi
    rw [hG1, hcol] at hne
    rcases hcolI with h' | h'
    · exact hz₀a _ hi hJi.incident_left h'
    · exact hne h'
  have hXT : X MX ∉ T := by
    intro hXT
    rcases hend with h' | h'
    · have hne : X MX ≠ z₀ := fun h'' => by
        have := hX.inj MX le_rfl 0 (Nat.zero_le _) (h''.trans hX0.symm)
        omega
      exact hel _ hXT z₀ hz₀ hne a h' hz₀a
    · exact hnob _ hXT h'
  obtain ⟨l, -, -, -, hex⟩ := exists_exit_suffix hX (hX0 ▸ hz₀) hXT hend
  exact ⟨_, _, _, hex⟩

set_option maxHeartbeats 4000000 in
/-- **Jing's claim (7) for a set closed for three colours**: `U ⊇ stage n` is elementary and
closed for `α`, `γ` (missing at the start of the exit path `P_j = x₃`) and `γ'` (missing at an
end of `e`); the `γ'`/`δ n`-chain of `P_j` under `c / (G − U, α, γ')` avoids the stage. Then
`σ = (c / (G − U, α, γ)) / P_j` creates no exit of stage `n` at a new start. -/
theorem claim7_set [Fintype ι] {α₀ : Fin k} {δ : ℕ → Fin k}
    (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEUall : ∀ i ≤ n, ExitUniq ends s e k i)
    (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ n)
    {z₀ : V} (hz₀ : z₀ ∈ stage ends s c e α₀ δ n) (hz₀α : Misses ends s c z₀ α₀)
    (hαδ : α₀ ≠ δ n) {U : Finset V} (helL : Elementary ends s c U)
    (hT₀L : stage ends s c e α₀ δ n ⊆ U)
    (hnoδT : ∀ x ∈ stage ends s c e α₀ δ n, ¬ Misses ends s c x (δ n)) {α : Fin k}
    (hα₀α : α₀ ≠ α) {x₃ : ℕ → V} {g₃ : ℕ → ι} {m₃ : ℕ}
    (hE₃ : IsExit ends s c α (δ n) U x₃ g₃ m₃) (hx₃0T : x₃ 0 ∉ stage ends s c e α₀ δ n)
    {γ' : Fin k} (hγ'e : Misses ends s c (ends e).1 γ') (hγ'α₀ : γ' ≠ α₀)
    (hav : ∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
      (kempeSwap ends c α γ' {u | u ∉ U}) γ' (δ n)).Reachable (x₃ 0) t)
    {γ : Fin k} (hγ : Misses ends s c (x₃ 0) γ)
    (hclα : ∀ g ∈ s, IsBoundary ends U g → c g ≠ α)
    (hclγ : ∀ g ∈ s, IsBoundary ends U g → c g ≠ γ)
    (hclγ' : ∀ g ∈ s, IsBoundary ends U g → c g ≠ γ')
    {y : ℕ → V} {h : ℕ → ι} {M' : ℕ}
    (hY : IsExit ends s (kempeSwap ends (kempeSwap ends c α γ {u | u ∉ U}) γ (δ n)
      (pathSet x₃ m₃)) α₀ (δ n) (stage ends s c e α₀ δ n) y h M') :
    ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ),
      IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) y₁ h₁ M₁ ∧ y₁ 0 = y 0 := by
  set T₀ := stage ends s c e α₀ δ n with hT₀def
  have hx₃0L : x₃ 0 ∈ U := hE₃.start
  have hxeT : (ends e).1 ∈ T₀ := endsSet_subset_stage n (by simp [endsSet])
  have hxeL : (ends e).1 ∈ U := hT₀L hxeT
  have hfirst₃ : c (g₃ 1) = δ n := hE₃.first_colour_of hclα
  have hb₃ : IsBoundary ends (U) (g₃ 1) := by
    have hJ := hE₃.path.joins 1 le_rfl hE₃.one_le
    simp only [Nat.sub_self] at hJ
    have h1 := hE₃.out 1 le_rfl hE₃.one_le
    unfold IsBoundary
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨h1, hx₃0L⟩
    · left; rw [e1, e2]; exact ⟨hx₃0L, h1⟩
  have hg₃1 : g₃ 1 ∈ s := hE₃.path.mem 1 le_rfl hE₃.one_le
  have hnoδx : ¬ Misses ends s c (x₃ 0) (δ n) := fun hm' => by
    have hJ := hE₃.path.joins 1 le_rfl hE₃.one_le
    simp only [Nat.sub_self] at hJ
    exact hm' _ hg₃1 hJ.incident_right hfirst₃
  have hαδn : α ≠ δ n := fun h' => hclα _ hg₃1 hb₃ (hfirst₃.trans h'.symm)
  have hγδn : γ ≠ δ n := fun h' => hnoδx (h' ▸ hγ)
  have hγ'δn : γ' ≠ δ n := fun h' => hnoδT _ hxeT (h' ▸ hγ'e)
  have hγα₀ : γ ≠ α₀ := fun h' =>
    helL _ hx₃0L z₀ (hT₀L hz₀) (fun h'' => hx₃0T (h'' ▸ hz₀)) γ hγ (h' ▸ hz₀α)
  -- `c₁ = φ_η` and `σ`
  have hK₁ : KempeClosed ends s c α γ {u | u ∉ U} := kempeClosed_compl_of_colClosed hclα hclγ
  set c₁ := kempeSwap ends c α γ {u | u ∉ U} with hc₁def
  have hc₁ : ProperOn ends s c₁ := hc.kempeSwap hK₁
  have hA₁ : AgreeAt ends s c c₁ (U) := agreeAt_kempeSwap_of_disjoint hK₁ (fun v hv h => h hv)
  have hS₁ : SameOn ends s c c₁ α₀ (δ n) :=
    sameOn_kempeSwap _ hα₀α hγα₀.symm hαδn.symm hγδn.symm
  have hE₃' : IsExit ends s c₁ γ (δ n) (U) x₃ g₃ m₃ :=
    hE₃.swap_compl hK₁ hclα hαδn hγδn
  have hγ₁ : Misses ends s c₁ (x₃ 0) γ := (hA₁.misses_iff hx₃0L γ).mp hγ
  have hK : KempeClosed ends s c₁ γ (δ n) (pathSet x₃ m₃) :=
    hE₃'.path.kempeClosed hc₁ hE₃'.one_le (Or.inl hγ₁) hE₃'.last
  set σ := kempeSwap ends c₁ γ (δ n) (pathSet x₃ m₃) with hσdef
  have hσ : ProperOn ends s σ := hc₁.kempeSwap hK
  have hx₃T : ∀ v ∈ T₀, v ∉ pathSet x₃ m₃ := by
    rintro v hv ⟨l, hl, rfl⟩
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · exact hx₃0T hv
    · exact hE₃.out l hpos hl (hT₀L hv)
  have hAσ : AgreeAt ends s c₁ σ T₀ := agreeAt_kempeSwap_of_disjoint hK hx₃T
  have hA₁T : AgreeAt ends s c c₁ T₀ := hA₁.mono hT₀L
  have hEU : ∀ i < n, ExitUniq ends s e k i := fun i hi => hEUall i hi.le
  have hst₁ : stage ends s c₁ e α₀ δ n = T₀ :=
    stage_eq_of_agree_adm hc hloop hadm hEU hA₁T n le_rfl
  have hadm₁ : Adm ends s e c₁ α₀ n := hadm.of_agreeAt hA₁T
  have hAσ' : AgreeAt ends s c₁ σ (stage ends s c₁ e α₀ δ n) := by rw [hst₁]; exact hAσ
  have hstσ : stage ends s σ e α₀ δ n = stage ends s c₁ e α₀ δ n :=
    stage_eq_of_agree_adm hc₁ hloop hadm₁ hEU hAσ' n le_rfl
  have hadmσ : Adm ends s e σ α₀ n := hadm₁.of_agreeAt hAσ'
  -- the exit under `c₁`
  have helT : Elementary ends s c₁ T₀ := by
    rw [← hst₁]; exact elementary_stage hloop hdeg hno he hNB hc₁ hadm₁ le_rfl
  have hz₀α₁ : Misses ends s c₁ z₀ α₀ := (hA₁T.misses_iff hz₀ α₀).mp hz₀α
  have hnoδ₁ : ∀ x ∈ T₀, ¬ Misses ends s c₁ x (δ n) := fun x hx h' =>
    hnoδT x hx ((hA₁T.misses_iff hx _).mpr h')
  obtain ⟨E, Eg, ME, hE⟩ := exists_set_exit hc₁ hloop helT hz₀ hz₀α₁ hnoδ₁ hαδ
  by_cases hv : E 0 = y 0
  · exact ⟨E, Eg, ME, hE.of_sameOn hS₁.symm, hv⟩
  exfalso
  -- the old exit path and an ear at the new exit vertex meet `P_j`
  have hdiff : ∀ i ∈ s, σ i ≠ c₁ i →
      (ends i).1 ∈ pathSet x₃ m₃ ∧ (ends i).2 ∈ pathSet x₃ m₃ := by
    intro i hi hne
    obtain ⟨hcol, -, h1⟩ := kempeSwap_ne_cases hne
    exact ⟨h1, (hK i hi hcol).mp h1⟩
  obtain ⟨⟨l₁, m₁', hl₁, hm₁', hEx₃⟩, ⟨D, Dg, l₂, m₂', hD, hD0, hDout, hm₂', hDx₃⟩⟩ :=
    a3_meets_core hc₁ hloop hσ (hEUall n le_rfl) hadm₁ hadmσ hstσ hAσ'
      ⟨z₀, by rw [hst₁]; exact hz₀, hz₀α₁⟩ (by rw [hst₁]; exact hnoδ₁) (P := x₃) (MP := m₃)
      (by rw [hst₁]; exact fun l hl h' => hx₃T _ h' ⟨l, hl, rfl⟩) hdiff (by rw [hst₁]; exact hE)
      (by rw [hst₁]; exact hY) hv
  rw [hst₁] at hDout
  -- Jing's chain `P` through `P_j` under `c_γ'`
  have hKγ' : KempeClosed ends s c α γ' {u | u ∉ U} :=
    kempeClosed_compl_of_colClosed hclα hclγ'
  set κ := kempeSwap ends c α γ' {u | u ∉ U} with hκdef
  have hκ : ProperOn ends s κ := hc.kempeSwap hKγ'
  have hAκ : AgreeAt ends s c κ (U) := agreeAt_kempeSwap_of_disjoint hKγ' (fun v hv h => h hv)
  have hSκ : SameOn ends s c κ α₀ (δ n) :=
    sameOn_kempeSwap _ hα₀α hγ'α₀.symm hαδn.symm hγ'δn.symm
  have hE₃κ : IsExit ends s κ γ' (δ n) (U) x₃ g₃ m₃ :=
    hE₃.swap_compl hKγ' hclα hαδn hγ'δn
  have hx₃e : x₃ 0 ≠ (ends e).1 := fun h' => hx₃0T (h' ▸ hxeT)
  have h0not : ¬ MissAB ends s κ γ' (δ n) (x₃ 0) := by
    rintro (h' | h')
    · exact helL _ hx₃0L _ hxeL hx₃e γ' ((hAκ.misses_iff hx₃0L γ').mpr h') hγ'e
    · exact hnoδx ((hAκ.misses_iff hx₃0L _).mpr h')
  obtain ⟨X, G, MX, hX, hmX, hXx, hX0, hXM⟩ :=
    chain_through hκ hloop hγ'δn hE₃κ.path hE₃κ.one_le hE₃κ.last h0not
  have hXout : ∀ l ≤ MX, X l ∉ T₀ := by
    intro l hl hXT
    have h1 := hX.reachable l hl
    have h2 := hE₃κ.path.reachable m₃ le_rfl
    have h3 : X 0 = x₃ m₃ := by
      have := hXx 0 (Nat.zero_le _)
      simpa using this
    rw [h3] at h1
    exact hav _ hXT (h2.trans h1)
  have hx₃X : ∀ t ≤ m₃, x₃ t ∈ pathSet X MX := fun t ht =>
    ⟨m₃ - t, by omega, by rw [hXx (m₃ - t) (by omega)]; congr 1; omega⟩
  -- positions of the two exit vertices
  obtain ⟨j₂, hj₂, r₂, hr₂, hmin₂j, hmin₂r⟩ := exists_pos (hE.start : E 0 ∈ T₀)
  obtain ⟨j₁, hj₁, r₁, hr₁, hmin₁j, hmin₁r⟩ := exists_pos (hY.start : y 0 ∈ T₀)
  have horder : y 0 ∈ layer ends s c (Wset ends s c e α₀ δ j₂) r₂ ∨
      E 0 ∈ layer ends s c (Wset ends s c e α₀ δ j₁) r₁ := by
    rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
    · left
      exact subset_layer _ r₂ (stage_pred_subset_Wset (by omega)
        (stage_mono (by omega) (layer_Wset_subset_stage j₁ r₁ hr₁)))
    · subst heq
      rcases le_total r₁ r₂ with h' | h'
      · exact Or.inl (layer_mono _ h' hr₁)
      · exact Or.inr (layer_mono _ h' hr₂)
    · right
      exact subset_layer _ r₁ (stage_pred_subset_Wset (by omega)
        (stage_mono (by omega) (layer_Wset_subset_stage j₂ r₂ hr₂)))
  -- first meetings with `P`
  have hmeetE : ∃ l, l ≤ ME ∧ E l ∈ pathSet X MX := ⟨l₁, hl₁, hEx₃ ▸ hx₃X m₁' hm₁'⟩
  have hmeetD : ∃ l, l ≤ l₂ ∧ D l ∈ pathSet X MX := ⟨l₂, le_rfl, hDx₃ ▸ hx₃X m₂' hm₂'⟩
  rcases horder with hA | hB
  · -- `v₁` precedes `v₂`: Lemma 4.4
    obtain ⟨a₁, ⟨ha₁, ha₁P⟩, ha₁min⟩ : ∃ l, (l ≤ ME ∧ E l ∈ pathSet X MX) ∧
        ∀ l' < l, ¬ (l' ≤ ME ∧ E l' ∈ pathSet X MX) :=
      ⟨Nat.find hmeetE, Nat.find_spec hmeetE, fun l' h => Nat.find_min hmeetE h⟩
    obtain ⟨b₁, hb₁, hb₁eq⟩ := mem_pathSet.mp ha₁P
    obtain ⟨a₂, ⟨ha₂, ha₂P⟩, ha₂min⟩ : ∃ l, (l ≤ l₂ ∧ D l ∈ pathSet X MX) ∧
        ∀ l' < l, ¬ (l' ≤ l₂ ∧ D l' ∈ pathSet X MX) :=
      ⟨Nat.find hmeetD, Nat.find_spec hmeetD, fun l' h => Nat.find_min hmeetD h⟩
    obtain ⟨b₂, hb₂, hb₂eq⟩ := mem_pathSet.mp ha₂P
    have hAκT : AgreeAt ends s c κ T₀ := hAκ.mono hT₀L
    have hstκ : ∀ i ≤ n, stage ends s κ e α₀ δ i = stage ends s c e α₀ δ i :=
      stage_eq_of_agree_adm hc hloop hadm hEU hAκT
    have hLκ : ∀ j ≤ n, ∀ r, layer ends s κ (Wset ends s κ e α₀ δ j) r =
        layer ends s c (Wset ends s c e α₀ δ j) r :=
      fun j hj r => layer_eq_of_agreeT hc hloop hκ hadm hEU hAκT hj r
    have hsub : stage ends s c e α₀ δ j₂ ⊆ T₀ := stage_mono hj₂
    have hadmκ : Adm ends s e κ α₀ j₂ := by
      rcases hadm.of_agreeAt hAκT with h0 | h'
      · exact Or.inl (by omega)
      · exact Or.inr h'
    have hE2 : E 0 ∈ stage ends s c e α₀ δ j₂ := layer_Wset_subset_stage j₂ r₂ hr₂
    have hα₀2 : ∃ z' ∈ stage ends s c e α₀ δ j₂, Misses ends s c z' α₀ := by
      rcases hadm with h0 | ⟨hME, -⟩
      · have : j₂ = n := by omega
        exact ⟨z₀, this ▸ hz₀, hz₀α⟩
      · exact hME.exists_mem j₂
    obtain ⟨z', hz', hz'α⟩ := hα₀2
    refine a3_tail (c := κ) (N := j₂) (γ := α₀) (δ' := δ n) (α := γ') (β := δ n) (δ := δ)
      (α₀ := α₀) hloop hdeg hno he hNB hj₂ (fun i hi => hEUall i (by omega)) hκ hadmκ
      ⟨z', by rw [hstκ j₂ hj₂]; exact hz', (hAκ.misses_iff (hT₀L (hsub hz')) α₀).mp hz'α⟩
      (by rw [hstκ j₂ hj₂]; exact fun w hw h' =>
        hnoδT w (hsub hw) ((hAκ.misses_iff (hT₀L (hsub hw)) _).mpr h'))
      ⟨(ends e).1, endsSet_subset_stage j₂ (by simp [endsSet]),
        (hAκ.misses_iff hxeL γ').mp hγ'e⟩ hγ'α₀ hX hX0 hXM
      (by rw [hstκ j₂ hj₂]; exact fun l hl h' => hXout l hl (hsub h')) (Or.inr rfl)
      (E := E) (Eg := Eg) (ME := ME)
      (by rw [hstκ j₂ hj₂]; exact ((hE.of_sameOn hS₁.symm).of_sameOn hSκ).of_subset hsub hE2)
      (y := y 0) hv le_rfl (fun h1 => by rw [hstκ _ (by omega)]; exact hmin₂j h1)
      (by rw [hLκ j₂ hj₂]; exact hr₂) (fun r' hr' => by rw [hLκ j₂ hj₂]; exact hmin₂r r' hr')
      (by rw [hLκ j₂ hj₂]; exact hA) ha₁ hb₁ hb₁eq.symm
      (fun l hl h' => ha₁min l hl ⟨by omega, h'⟩)
      (D := D) (Dg := Dg) (l₂ := a₂) (m₂ := b₂)
      (((hD.mono ha₂).of_sameOn hS₁.symm).of_sameOn hSκ) hD0
      (by rw [hstκ j₂ hj₂]; exact fun l h1 h2 h' => hDout l h1 (by omega) (hsub h'))
      hb₂ hb₂eq.symm (fun l hl h' => ha₂min l hl ⟨by omega, h'⟩)
  · -- `v₂` precedes `v₁`: Lemma 4.6
    exact claim7_subB hloop hdeg hno he hNB hEUall hc hadm hz₀ hz₀α hαδ helL hT₀L hnoδT hα₀α hE₃
      hx₃0T hγ'e hγ'α₀ hγ hclα hclγ hclγ' hX hmX hXx hXM hXout hE hY hv hj₁ hr₁ hmin₁j hmin₁r hB

/-- **Jing's claim (7)** for the levels over stage `n`. -/
theorem claim7 [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n M : ℕ}
    (hNB : NoBad ends s e k n) (hEUall : ∀ i ≤ n, ExitUniq ends s e k i)
    (helLev : ∀ (c' : ι → Fin k) (α₀ : Fin k) (δ : ℕ → Fin k), ProperOn ends s c' →
      Adm ends s e c' α₀ (n + 1) → ∀ L' w' m', m' ≤ M → IsLevels ends s c' e α₀ δ n L' w' m' →
      Elementary ends s c' (L' m')) :
    Claim7 ends s e k n M := by
  rintro c α₀ δ hc hadm ⟨z₀, hz₀, hz₀α⟩ hαδ L w m hmM hL α hα₀α z hz hzα x₁ x₃ g₁ g₃ m₁ m₃ hE₁ hE₃
    h13 i₃ r₃ hi₃ hx₃j hx₃r hx₃min hx₁r γ' hγ'e hγ'α₀ hav γ hγ y h M' hY
  have hclL : Closed ends s c (L m) := hL.closed le_rfl
  have hT₀L : stage ends s c e α₀ δ n ⊆ L m := hL.stage_subset m le_rfl
  have hfirst₃ : c (g₃ 1) = δ n := hE₃.first_colour hclL ⟨z, hz, hzα⟩
  have hb₃ : IsBoundary ends (L m) (g₃ 1) := by
    have hJ := hE₃.path.joins 1 le_rfl hE₃.one_le
    simp only [Nat.sub_self] at hJ
    exact hJ.symm.isBoundary hE₃.start (hE₃.out 1 le_rfl hE₃.one_le)
  exact claim7_set hloop hdeg hno he hNB hEUall hc hadm.lower hz₀ hz₀α hαδ
    (helLev c α₀ δ hc hadm L w m hmM hL) hT₀L
    (fun x hx hm' => hclL _ (hE₃.path.mem 1 le_rfl hE₃.one_le) hb₃ x (hT₀L hx)
      (by rw [hfirst₃]; exact hm'))
    hα₀α hE₃ (fun h' => hx₃j (hL.stage_subset i₃ hi₃.le h')) hγ'e hγ'α₀ hav hγ
    (fun g hg hb h' => hclL g hg hb z hz (h' ▸ hzα))
    (fun g hg hb h' => hclL g hg hb _ hE₃.start (h' ▸ hγ))
    (fun g hg hb h' => hclL g hg hb _
      (hT₀L (endsSet_subset_stage n (by simp [endsSet]))) (h' ▸ hγ'e)) hY

end GoldbergSeymour

-- Source module GoldbergSeymour.HierMod
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's Claims 5.1 and 5.4

* `IsLow.closed_of_min` (Claim 5.1): a colour is closed for the first level of the hierarchy in
  which it is missing.
* `exitCond_path` (Claim 5.4): let `α ≠ α₀` be missing in the level `U_j` and let `P` be an
  entire `α`/`β`-path disjoint from `U_j`. Then stage `n` has no `α₀`/`δ n`-exit under `c / P`
  at a new start, hence `c / P` is a base colouring (`Base.kempe_path`).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c c' : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {B : Finset V} {y : ℕ → V} {f : ℕ → ι}
  {Dn : Finset (Fin k)} {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q : ℕ}

/-- No `α₀`/`δ n`-exit path of stage `n` under `c'` starts at a vertex where `c` has none. -/
def ExitCond (ends : ι → V × V) (s : Finset ι) (c c' : ι → Fin k) (e : ι) (α₀ : Fin k)
    (δ : ℕ → Fin k) (n : ℕ) : Prop :=
  ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ),
    IsExit ends s c' α₀ (δ n) (stage ends s c e α₀ δ n) y h M →
    ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ),
      IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) y₁ h₁ M₁ ∧ y₁ 0 = y 0

omit [Fintype ι] in
/-- An exit path of `X ⊆ U` under `c'` is an exit path under `c` when the colourings agree at
`U` and `U` is closed for the two colours. -/
theorem IsExit.of_agreeAt_inside {a b : Fin k} {X U : Finset V} (hXU : X ⊆ U)
    (hAg : AgreeAt ends s c c' U) (ha : ∀ g ∈ s, IsBoundary ends U g → c' g ≠ a)
    (hb : ∀ g ∈ s, IsBoundary ends U g → c' g ≠ b) {x : ℕ → V} {g : ℕ → ι} {M : ℕ}
    (hE : IsExit ends s c' a b X x g M) : IsExit ends s c a b X x g M := by
  have hin : ∀ l ≤ M, x l ∈ U := by
    intro l
    induction l with
    | zero => intro _; exact hXU hE.start
    | succ l ih =>
      intro hl
      have hxl := ih (by omega)
      by_contra hout
      have hJ := hE.path.joins (l + 1) (by omega) hl
      rw [Nat.add_sub_cancel] at hJ
      have hbd : IsBoundary ends U (g (l + 1)) := hJ.symm.isBoundary hxl hout
      rcases hE.path.col (l + 1) (by omega) hl with h | h
      · exact ha _ (hE.path.mem (l + 1) (by omega) hl) hbd h
      · exact hb _ (hE.path.mem (l + 1) (by omega) hl) hbd h
  refine ⟨hE.one_le, hE.path.of_agreeAt hAg.symm hin, hE.start, hE.out, ?_⟩
  rcases hE.last with h | h
  · exact Or.inl ((hAg.misses_iff (hin M le_rfl) a).mpr h)
  · exact Or.inr ((hAg.misses_iff (hin M le_rfl) b).mpr h)

omit [Fintype ι] in
/-- **Jing's Claim 5.1**: a colour is closed for the first level in which it is missing. -/
theorem IsLow.closed_of_min (h : IsLow ends s c α₀ γ Dn B y f pb Γ q)
    (hB : Closed ends s c B) {r : ℕ} (hr : r ≤ q) {x : Fin k}
    (hx : ∃ v ∈ TV B y (pb r), Misses ends s c v x)
    (hmin : ∀ r' < r, ∀ v ∈ TV B y (pb r'), ¬ Misses ends s c v x) :
    ∀ g ∈ s, IsBoundary ends (TV B y (pb r)) g → c g ≠ x := by
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · rw [h.zero, TV_zero] at hx ⊢
    obtain ⟨v, hv, hm⟩ := hx
    intro g hg hb hcg
    exact hB g hg hb v hv (hcg ▸ hm)
  · obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    refine h.closed_of_not_gamOf (by omega) hx (fun hG => ?_)
    obtain ⟨-, -, v, hv, hm⟩ :=
      (h.lvl r (by omega)).gamOf (hG.mono (TV_mono (h.lt r (by omega)).le))
    exact hmin r (by omega) v hv hm

/-- **Jing's Claim 5.4.** -/
theorem exitCond_path (G : GSCtx ends s e k n) (hB : Base ends s c e α₀ γ δ n L w m)
    (hLow : IsLow ends s c α₀ γ Dn (L m) y f pb Γ q)
    {j : ℕ} (hj : j ≤ q) {α β : Fin k} (hαα₀ : α ≠ α₀) (hαβ : α ≠ β)
    (hαU : ∃ a ∈ TV (L m) y (pb j), Misses ends s c a α)
    {P : ℕ → V} {Q : ℕ → ι} {MP : ℕ} (hP : IsChainPath ends s c α β P Q MP) (hM1 : 1 ≤ MP)
    (hP0 : MissAB ends s c α β (P 0)) (hPM : MissAB ends s c α β (P MP))
    (hPout : ∀ l ≤ MP, P l ∉ TV (L m) y (pb j)) :
    ExitCond ends s c (kempeSwap ends c α β (pathSet P MP)) e α₀ δ n := by
  obtain ⟨z₀, hz₀, hz₀α⟩ := hB.exα
  have hsub := hB.stage_sub
  have hnoδT : ∀ x ∈ stage ends s c e α₀ δ n, ¬ Misses ends s c x (δ n) :=
    fun x hx => hB.delta_not_missing x (hsub hx)
  have hK : KempeClosed ends s c α β (pathSet P MP) := hP.kempeClosed hB.proper hM1 hP0 hPM
  have helT : Elementary ends s c (stage ends s c e α₀ δ n) :=
    elementary_stage G.hloop G.hdeg G.hno G.he G.hNB hB.proper hB.adm le_rfl
  obtain ⟨E, Eg, ME, hE⟩ := exists_set_exit hB.proper G.hloop helT hz₀ hz₀α hnoδT hB.ne
  have hUsub : ∀ i, stage ends s c e α₀ δ n ⊆ TV (L m) y i :=
    fun i => hsub.trans (base_subset_TV i)
  -- the first level in which `α` is missing
  have hex : ∃ r, ∃ a ∈ TV (L m) y (pb r), Misses ends s c a α := ⟨j, hαU⟩
  let r := Nat.find hex
  have hrj : r ≤ j := Nat.find_min' hex hαU
  have hrU : ∃ a ∈ TV (L m) y (pb r), Misses ends s c a α := Nat.find_spec hex
  have hmin : ∀ r' < r, ∀ v ∈ TV (L m) y (pb r'), ¬ Misses ends s c v α :=
    fun r' hr' v hv hm => Nat.find_min hex hr' ⟨v, hv, hm⟩
  have hαcl := hLow.closed_of_min hB.closed (hrj.trans hj) hrU hmin
  have hpbr : pb r ≤ pb j := hLow.pb_mono hrj hj
  have hPoutr : ∀ l ≤ MP, P l ∉ TV (L m) y (pb r) :=
    fun l hl h' => hPout l hl (TV_mono hpbr h')
  have hα₀cl := hLow.closed_α₀ hB.closed hB.exαL (hrj.trans hj)
  intro E' Eg' ME' hE'
  by_cases hαδ : α = δ n
  · -- `α = δ n`: all `α₀`/`δ n`-chains meeting the stage stay in `U_r`
    have hdisj : ∀ v ∈ TV (L m) y (pb r), v ∉ pathSet P MP := by
      rintro v hv ⟨l, hl, rfl⟩
      exact hPoutr l hl hv
    have hAg := agreeAt_kempeSwap_of_disjoint hK hdisj
    have hsame : ∀ g ∈ s, IsBoundary ends (TV (L m) y (pb r)) g →
        c g = kempeSwap ends c α β (pathSet P MP) g := by
      intro g hg hb
      unfold IsBoundary at hb
      rcases hb with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact hAg g hg _ h1 (Or.inl rfl)
      · exact hAg g hg _ h2 (Or.inr rfl)
    refine ⟨E', Eg', ME', hE'.of_agreeAt_inside (hUsub (pb r)) hAg ?_ ?_, rfl⟩
    · intro g hg hb hcg
      exact hα₀cl g hg hb ((hsame g hg hb).trans hcg)
    · intro g hg hb hcg
      exact hαcl g hg hb (((hsame g hg hb).trans hcg).trans hαδ.symm)
  · by_cases hβ : β = α₀ ∨ β = δ n
    · by_cases hαT : ∃ w ∈ stage ends s c e α₀ δ n, Misses ends s c w α
      · exact ⟨E, Eg, ME, hE, a3_stage G.hloop G.hdeg G.hno G.he G.hNB le_rfl hB.proper hB.adm
          ⟨z₀, hz₀, hz₀α⟩ hnoδT hαT hαα₀ hP hM1 hP0 hPM
          (fun l hl h' => hPout l hl (hUsub _ h')) hE hE'⟩
      · obtain ⟨wγ, hwγ, hmγ⟩ := hB.exγ
        have hγα₀ := hB.gne
        have hγα : γ ≠ α := fun h' => hαT ⟨wγ, hwγ, h' ▸ hmγ⟩
        have hγβ : γ ≠ β := by
          rcases hβ with h' | h'
          · rw [h']; exact hγα₀
          · rw [h']; exact fun h'' => hnoδT wγ hwγ (h'' ▸ hmγ)
        have hγcl := hLow.closed_γ hB.closed ⟨wγ, hsub hwγ, hmγ⟩ (hrj.trans hj)
        have hK₁ := kempeClosed_compl_of_colClosed hαcl hγcl
        exact ⟨E, Eg, ME, hE, a35_core G.hloop G.hdeg G.hno G.he G.hNB hB.proper hB.adm hz₀ hz₀α
          (hUsub (pb r)) hnoδT hK₁ hαα₀ hαβ hαδ hγβ hγα₀ hγα hwγ hmγ hP hM1 hP0 hPM hPoutr hE
          hE'⟩
    · push Not at hβ
      exact ⟨E', Eg', ME', hE'.of_sameOn (sameOn_kempeSwap _ (Ne.symm hαα₀) (Ne.symm hβ.1)
        (Ne.symm hαδ) (Ne.symm hβ.2)).symm, rfl⟩

/-- **Claim 5.4, as a base colouring**: the Kempe change on an entire `α`/`β`-path disjoint from
a level in which `α ≠ α₀` is missing gives a base colouring. -/
theorem Base.kempe_path (G : GSCtx ends s e k n) (hB : Base ends s c e α₀ γ δ n L w m)
    (hLow : IsLow ends s c α₀ γ Dn (L m) y f pb Γ q)
    {j : ℕ} (hj : j ≤ q) {α β : Fin k} (hαα₀ : α ≠ α₀) (hαβ : α ≠ β)
    (hαU : ∃ a ∈ TV (L m) y (pb j), Misses ends s c a α)
    {P : ℕ → V} {Q : ℕ → ι} {MP : ℕ} (hP : IsChainPath ends s c α β P Q MP) (hM1 : 1 ≤ MP)
    (hP0 : MissAB ends s c α β (P 0)) (hPM : MissAB ends s c α β (P MP))
    (hPout : ∀ l ≤ MP, P l ∉ TV (L m) y (pb j)) :
    Base ends s (kempeSwap ends c α β (pathSet P MP)) e α₀ γ δ n L w m :=
  hB.kempe_out G (hP.kempeClosed hB.proper hM1 hP0 hPM)
    (by rintro v hv ⟨l, hl, rfl⟩; exact hPout l hl (base_subset_TV _ hv))
    (exitCond_path G hB hLow hj hαα₀ hαβ hαU hP hM1 hP0 hPM hPout)

end GoldbergSeymour

-- Source module GoldbergSeymour.HierGrow
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Growing a level of a hierarchy

* `IsLvl.congr_seq`, `IsLvl.take`: a level only depends on the sequence up to its last index, and
  its initial segments are levels.
* `IsLvl.extend`: adding a boundary edge whose colour is missing and not reserved for a colour
  that is still dangerous.
* `IsLvl.exists_gclosed`: the greedy algorithm of Jing's Statement B: every level extends to one
  whose vertex set is closed up to the reserved colours (`GClosed`).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {B : Finset V} {y y' : ℕ → V} {f f' : ℕ → ι} {Dn : Finset (Fin k)}
  {G : Fin k → Finset (Fin k)} {α₀ γ : Fin k}

theorem TV_congr {i : ℕ} (h : ∀ j, 1 ≤ j → j ≤ i → y' j = y j) : TV B y' i = TV B y i := by
  ext v
  rw [mem_TV, mem_TV]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨j, h1, h2, h3⟩
    exact ⟨j, h1, h2, (h j h1 h2) ▸ h3⟩
  · rintro ⟨j, h1, h2, h3⟩
    exact ⟨j, h1, h2, (h j h1 h2).symm ▸ h3⟩

/-- A level only depends on the sequence up to its last index. -/
theorem IsLvl.congr_seq {a b : ℕ} (h : IsLvl ends s c α₀ γ Dn B y f a b G)
    (hy : ∀ j, 1 ≤ j → j ≤ b → y' j = y j) (hf : ∀ j, 1 ≤ j → j ≤ b → f' j = f j) :
    IsLvl ends s c α₀ γ Dn B y' f' a b G := by
  have hTV : ∀ i ≤ b, TV B y' i = TV B y i := fun i hi =>
    TV_congr fun j h1 h2 => hy j h1 (by omega)
  refine ⟨h.le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hTV a h.le]; exact h.gsub
  · rw [hTV a h.le]; exact h.gcard
  · rw [hTV a h.le]; exact h.gdisj
  · intro i hai hib
    rw [hf i (by omega) hib]; exact h.mem i hai hib
  · intro i hai hib
    rw [hTV (i - 1) (by omega), hy i (by omega) hib]; exact h.new i hai hib
  · intro i hai hib
    rw [hTV (i - 1) (by omega), hy i (by omega) hib, hf i (by omega) hib]
    exact h.joins i hai hib
  · intro i hai hib h2
    rw [hTV (i - 1) (by omega), hf i (by omega) hib]; exact h.taa i hai hib h2
  · intro i hai hib
    rw [hTV (i - 1) (by omega), hTV a h.le, hf i (by omega) hib]; exact h.use i hai hib

/-- An initial segment of a level is a level. -/
theorem IsLvl.take {a b b' : ℕ} (h : IsLvl ends s c α₀ γ Dn B y f a b G) (hab : a ≤ b')
    (hb : b' ≤ b) : IsLvl ends s c α₀ γ Dn B y f a b' G :=
  ⟨hab, h.gsub, h.gcard, h.gdisj, fun i h1 h2 => h.mem i h1 (by omega),
    fun i h1 h2 => h.new i h1 (by omega), fun i h1 h2 => h.joins i h1 (by omega),
    fun i h1 h2 => h.taa i h1 (by omega), fun i h1 h2 => h.use i h1 (by omega)⟩

/-- **Adding one edge to a level.** -/
theorem IsLvl.extend {a b : ℕ} (h : IsLvl ends s c α₀ γ Dn B y f a b G) {g : ι} (hg : g ∈ s)
    {v u : V} (hv : v ∉ TV B y b) (hu : u ∈ TV B y b) (hJ : Joins ends g v u)
    (hmiss : 1 ≤ b → ∃ z ∈ TV B y b, Misses ends s c z (c g))
    (huse : ∀ d, Dang ends s c Dn (TV B y a) d → c g ∈ G d →
      ∃ z ∈ TV B y b, Misses ends s c z d) :
    IsLvl ends s c α₀ γ Dn B (fun i => if i = b + 1 then v else y i)
      (fun i => if i = b + 1 then g else f i) a (b + 1) G := by
  set y₁ : ℕ → V := fun i => if i = b + 1 then v else y i with hy₁
  set f₁ : ℕ → ι := fun i => if i = b + 1 then g else f i with hf₁
  have hy : ∀ j, 1 ≤ j → j ≤ b → y₁ j = y j := fun j _ h2 => by
    simp only [hy₁]; rw [if_neg (by omega)]
  have hf : ∀ j, 1 ≤ j → j ≤ b → f₁ j = f j := fun j _ h2 => by
    simp only [hf₁]; rw [if_neg (by omega)]
  have hyb : y₁ (b + 1) = v := by simp [hy₁]
  have hfb : f₁ (b + 1) = g := by simp [hf₁]
  have hTV : ∀ i ≤ b, TV B y₁ i = TV B y i := fun i hi =>
    TV_congr fun j h1 h2 => hy j h1 (by omega)
  have h' := h.congr_seq hy hf
  refine ⟨by have := h.le; omega, h'.gsub, h'.gcard, h'.gdisj, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hai hib
    rcases Nat.eq_or_lt_of_le hib with rfl | hlt
    · rw [hfb]; exact hg
    · exact h'.mem i hai (by omega)
  · intro i hai hib
    rcases Nat.eq_or_lt_of_le hib with rfl | hlt
    · rw [hyb, Nat.add_sub_cancel, hTV b le_rfl]; exact hv
    · exact h'.new i hai (by omega)
  · intro i hai hib
    rcases Nat.eq_or_lt_of_le hib with rfl | hlt
    · rw [hyb, hfb, Nat.add_sub_cancel, hTV b le_rfl]; exact ⟨u, hu, hJ⟩
    · exact h'.joins i hai (by omega)
  · intro i hai hib h2
    rcases Nat.eq_or_lt_of_le hib with rfl | hlt
    · rw [hfb, Nat.add_sub_cancel, hTV b le_rfl]; exact hmiss (by omega)
    · exact h'.taa i hai (by omega) h2
  · intro i hai hib d hd hG
    rcases Nat.eq_or_lt_of_le hib with rfl | hlt
    · rw [hfb] at hG
      rw [Nat.add_sub_cancel, hTV b le_rfl]
      rw [hTV a h.le] at hd
      exact huse d hd hG
    · exact h'.use i hai (by omega) d hd hG

/-- **The greedy algorithm of Jing's Statement B**: a level with at least one tree vertex extends
to a level whose vertex set is closed up to the reserved colours. -/
theorem IsLvl.exists_gclosed {a : ℕ} :
    ∀ (N : ℕ) (y : ℕ → V) (f : ℕ → ι) (b : ℕ), 1 ≤ b →
      Fintype.card V - (TV B y b).card ≤ N → IsLvl ends s c α₀ γ Dn B y f a b G →
      ∃ (y' : ℕ → V) (f' : ℕ → ι) (b' : ℕ), b ≤ b' ∧ (∀ i ≤ b, y' i = y i ∧ f' i = f i) ∧
        IsLvl ends s c α₀ γ Dn B y' f' a b' G ∧ GClosed ends s c Dn G (TV B y' b') := by
  intro N
  induction N with
  | zero =>
    intro y f b hb1 hN h
    -- the tree covers all vertices: no boundary edges
    have hall : TV B y b = univ := by
      apply eq_univ_of_card
      have := card_le_univ (TV B y b)
      omega
    refine ⟨y, f, b, le_rfl, fun i _ => ⟨rfl, rfl⟩, h, ?_⟩
    intro g hg hb
    exfalso
    unfold IsBoundary at hb
    rw [hall] at hb
    rcases hb with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact h2 (mem_univ _)
    · exact h1 (mem_univ _)
  | succ N ih =>
    intro y f b hb1 hN h
    by_cases hcl : GClosed ends s c Dn G (TV B y b)
    · exact ⟨y, f, b, le_rfl, fun i _ => ⟨rfl, rfl⟩, h, hcl⟩
    unfold GClosed at hcl
    push Not at hcl
    obtain ⟨g, hg, hb, hmiss, hnotG⟩ := hcl
    -- the end of `g` outside the tree
    obtain ⟨v, u, hv, hu, hJ⟩ : ∃ v u, v ∉ TV B y b ∧ u ∈ TV B y b ∧ Joins ends g v u := by
      unfold IsBoundary at hb
      rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨_, _, h2, h1, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨_, _, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
    have hext := h.extend hg hv hu hJ (fun _ => hmiss) (fun d hd hG => by
      by_contra hno
      push Not at hno
      exact hnotG ⟨d, ⟨hd.1, hno⟩, hG⟩)
    set y₁ : ℕ → V := fun i => if i = b + 1 then v else y i with hy₁
    set f₁ : ℕ → ι := fun i => if i = b + 1 then g else f i with hf₁
    have hy : ∀ j, j ≤ b → y₁ j = y j := fun j h2 => by
      simp only [hy₁]; rw [if_neg (by omega)]
    have hf : ∀ j, j ≤ b → f₁ j = f j := fun j h2 => by
      simp only [hf₁]; rw [if_neg (by omega)]
    have hTVb : TV B y₁ b = TV B y b := TV_congr fun j _ h2 => hy j h2
    have hcard : (TV B y₁ (b + 1)).card = (TV B y b).card + 1 := by
      rw [TV_succ, hTVb]
      have : y₁ (b + 1) = v := by simp [hy₁]
      rw [this, card_insert_of_notMem hv]
    obtain ⟨y', f', b', hbb', hagree, hlvl, hclosed⟩ :=
      ih y₁ f₁ (b + 1) (by omega) (by rw [hcard]; omega) hext
    refine ⟨y', f', b', by omega, fun i hi => ?_, hlvl, hclosed⟩
    obtain ⟨h1, h2⟩ := hagree i (by omega)
    exact ⟨h1.trans (hy i hi), h2.trans (hf i hi)⟩

end GoldbergSeymour

-- Source module GoldbergSeymour.HierExitPre
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Exit paths of elementary sets that are not closed

Two lemmas on the ends of `α`/`β`-chains meeting an elementary set, used for the levels of a
hierarchy (Jing's Claim 5.3 (b), step (3)):

* `exists_third_exit_of`: `exists_third_exit` with closedness replaced by what its proof uses
  (`β` is missing nowhere in `T`).
* `no_exit_of_both_missing`: if `γ` and `β` are both missing in `W` (at different vertices) and
  any two `γ`/`β`-exit paths of `W` have the same end, then `W` has no `γ`/`β`-exit path at all:
  the other end of the chain of an exit end `a` is outside `W` (a second exit end), or it is one
  of the two vertices of `W` missing `γ` or `β`, and then the chain of the other one supplies a
  third chain end.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}

/-- **Two exits with different ends give a third**, for an elementary set in which `α` is
missing and `β` is missing nowhere. -/
theorem exists_third_exit_of [Fintype ι] (hc : ProperOn ends s c)
    (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {T : Finset V}
    (hel : Elementary ends s c T) {α β : Fin k} {z : V} (hz : z ∈ T) (hzα : Misses ends s c z α)
    (hβT : ∀ v ∈ T, ¬ Misses ends s c v β)
    {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ} (hE₁ : IsExit ends s c α β T x₁ g₁ m₁)
    (hE₂ : IsExit ends s c α β T x₂ g₂ m₂) (hne : x₁ m₁ ≠ x₂ m₂) :
    ∃ (x₃ : ℕ → V) (g₃ : ℕ → ι) (m₃ : ℕ), IsExit ends s c α β T x₃ g₃ m₃ ∧ x₃ m₃ ≠ x₁ m₁ ∧
      x₃ m₃ ≠ x₂ m₂ := by
  have hαβ : α ≠ β := fun h => hβT z hz (h ▸ hzα)
  -- a vertex of `T` missing `α` or `β` is `z`
  have inT : ∀ v ∈ T, MissAB ends s c α β v → v = z := by
    intro v hv hm
    rcases hm with hm | hm
    · by_contra hvz
      exact hel v hv z hz hvz α hm hzα
    · exact absurd hm (hβT v hv)
  have ha₁ : x₁ m₁ ∉ T := hE₁.out m₁ hE₁.one_le le_rfl
  have ha₂ : x₂ m₂ ∉ T := hE₂.out m₂ hE₂.one_le le_rfl
  have hr₁ : (kempeGraph ends s c α β).Reachable (x₁ 0) (x₁ m₁) := hE₁.path.reachable m₁ le_rfl
  have hr₂ : (kempeGraph ends s c α β).Reachable (x₂ 0) (x₂ m₂) := hE₂.path.reachable m₂ le_rfl
  have hzMiss : MissAB ends s c α β z := Or.inl hzα
  -- three ends in one chain are impossible
  have hza₁ : z ≠ x₁ m₁ := fun h => ha₁ (h ▸ hz)
  have hza₂ : z ≠ x₂ m₂ := fun h => ha₂ (h ▸ hz)
  have three : (kempeGraph ends s c α β).Reachable z (x₁ m₁) →
      (kempeGraph ends s c α β).Reachable z (x₂ m₂) → False := fun h1 h2 =>
    not_three_missing_in_chain hc hza₁ hza₂ hne hzMiss hE₁.last hE₂.last h1 h2
  -- an end outside `T` reachable from `T` ends an exit
  have mk : ∀ {w v : V}, (kempeGraph ends s c α β).Reachable w v → v ∈ T → w ∉ T →
      MissAB ends s c α β w → w ≠ x₁ m₁ → w ≠ x₂ m₂ →
      ∃ (x₃ : ℕ → V) (g₃ : ℕ → ι) (m₃ : ℕ), IsExit ends s c α β T x₃ g₃ m₃ ∧ x₃ m₃ ≠ x₁ m₁ ∧
        x₃ m₃ ≠ x₂ m₂ := by
    intro w v hr hv hw hwm h1 h2
    obtain ⟨x, g, m, hE, hxm⟩ := exists_exit_of_reachable hr hv hw hwm
    exact ⟨x, g, m, hE, hxm ▸ h1, hxm ▸ h2⟩
  obtain ⟨hi₂, hI₂, hc₂⟩ := hE₂.last_edge
  obtain ⟨w₂, hw₂a, hw₂m, hr₂w⟩ := exists_other_end hc hloop hαβ hE₂.last hi₂ hI₂ hc₂
  by_cases hw₂T : w₂ ∈ T
  · have hw₂z : w₂ = z := inT w₂ hw₂T hw₂m
    rw [hw₂z] at hr₂w
    obtain ⟨hi₁, hI₁, hc₁⟩ := hE₁.last_edge
    obtain ⟨w₁, hw₁a, hw₁m, hr₁w⟩ := exists_other_end hc hloop hαβ hE₁.last hi₁ hI₁ hc₁
    by_cases hw₁T : w₁ ∈ T
    · have hw₁z : w₁ = z := inT w₁ hw₁T hw₁m
      rw [hw₁z] at hr₁w
      exact (three hr₁w.symm hr₂w.symm).elim
    · refine mk (hr₁w.symm.trans hr₁.symm) hE₁.start hw₁T hw₁m hw₁a (fun h => ?_)
      rw [h] at hr₁w
      exact three (hr₂w.symm.trans hr₁w.symm) hr₂w.symm
  · by_cases hw₂a₁ : w₂ = x₁ m₁
    · rw [hw₂a₁] at hr₂w
      -- the chain of `z` has a second end
      have hzβ : ∃ i ∈ s, Incident ends i z ∧ c i = β := by
        have h := hβT z hz
        unfold Misses at h
        push Not at h
        exact h
      obtain ⟨i₀, hi₀, hI₀, hc₀⟩ := hzβ
      obtain ⟨w, hwz, hwm, hrz⟩ := exists_other_end hc hloop hαβ hzMiss hi₀ hI₀ (Or.inr hc₀)
      have hwT : w ∉ T := fun h => hwz (inT w h hwm)
      refine mk hrz.symm hz hwT hwm (fun h => ?_) (fun h => ?_)
      · rw [h] at hrz
        exact three hrz (hrz.trans hr₂w.symm)
      · rw [h] at hrz
        exact three (hrz.trans hr₂w) hrz
    · exact mk (hr₂w.symm.trans hr₂.symm) hE₂.start hw₂T hw₂m hw₂a₁ hw₂a

/-- **No exits when both colours are missing**: `γ` is missing at `zγ ∈ W`, `β` at `vβ ∈ W`,
`zγ` does not miss `β`, and any two `γ`/`β`-exit paths of the elementary set `W` have the same
end. Then `W` has no `γ`/`β`-exit path. -/
theorem no_exit_of_both_missing [Fintype ι] (hc : ProperOn ends s c)
    (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {W : Finset V}
    (hel : Elementary ends s c W) {γ β : Fin k} (hγβ : γ ≠ β) {zγ vβ : V} (hzW : zγ ∈ W)
    (hvW : vβ ∈ W) (hzγ : Misses ends s c zγ γ) (hvβ : Misses ends s c vβ β)
    (hzβ : ¬ Misses ends s c zγ β)
    (hI : ∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ), IsExit ends s c γ β W x₁ g₁ m₁ →
      IsExit ends s c γ β W x₂ g₂ m₂ → x₁ m₁ = x₂ m₂)
    {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hE : IsExit ends s c γ β W x g m) : False := by
  have hne : zγ ≠ vβ := fun h => hzβ (h ▸ hvβ)
  have hvγ : ¬ Misses ends s c vβ γ := fun h => hel vβ hvW zγ hzW hne.symm γ h hzγ
  -- the vertices of `W` missing `γ` or `β`
  have inW : ∀ v ∈ W, MissAB ends s c γ β v → v = zγ ∨ v = vβ := by
    intro v hv hm
    rcases hm with hm | hm
    · left
      by_contra hvz
      exact hel v hv zγ hzW hvz γ hm hzγ
    · right
      by_contra hvz
      exact hel v hv vβ hvW hvz β hm hvβ
  set a := x m with ha
  have haW : a ∉ W := hE.out m hE.one_le le_rfl
  have hra : (kempeGraph ends s c γ β).Reachable (x 0) a := hE.path.reachable m le_rfl
  -- an end outside `W` reachable from `W` is `a`
  have uniq : ∀ {w v : V}, (kempeGraph ends s c γ β).Reachable w v → v ∈ W → w ∉ W →
      MissAB ends s c γ β w → w = a := by
    intro w v hr hv hw hwm
    obtain ⟨x', g', m', hE', hxm⟩ := exists_exit_of_reachable hr hv hw hwm
    rw [← hxm]
    exact hI _ _ _ _ _ _ hE' hE
  obtain ⟨hi, hI', hcol⟩ := hE.last_edge
  obtain ⟨z₂, hz₂a, hz₂m, hrz₂⟩ := exists_other_end hc hloop hγβ hE.last hi hI' hcol
  by_cases hz₂W : z₂ ∈ W
  · -- the other vertex of `W` missing `γ` or `β` gives a third end of the chain of `a`
    have core : ∀ u ∈ W, u ≠ z₂ → MissAB ends s c γ β u →
        (∃ i ∈ s, Incident ends i u ∧ (c i = γ ∨ c i = β)) → False := by
      rintro u hu huz hum ⟨i, hi', hIu, hcu⟩
      have hua : a ≠ u := fun h => haW (h ▸ hu)
      obtain ⟨wu, hwu, hwum, hru⟩ := exists_other_end hc hloop hγβ hum hi' hIu hcu
      have hrau : (kempeGraph ends s c γ β).Reachable a u := by
        by_cases hwuW : wu ∈ W
        · have : wu = z₂ := by
            rcases inW wu hwuW hwum with h | h <;> rcases inW u hu hum with h' | h' <;>
              rcases inW z₂ hz₂W hz₂m with h'' | h'' <;>
              first
                | exact absurd (h.trans h'.symm) hwu
                | exact absurd (h'.trans h''.symm) huz
                | exact h.trans h''.symm
          rw [this] at hru
          exact hrz₂.trans hru.symm
        · have : wu = a := uniq hru.symm hu hwuW hwum
          rw [this] at hru
          exact hru.symm
      exact not_three_missing_in_chain hc hz₂a.symm hua huz.symm hE.last hz₂m hum hrz₂ hrau
    rcases inW z₂ hz₂W hz₂m with h | h
    · -- `z₂ = zγ`, use `vβ`
      have hγedge : ∃ i ∈ s, Incident ends i vβ ∧ c i = γ := by
        have h' := hvγ
        unfold Misses at h'
        push Not at h'
        exact h'
      obtain ⟨i, hi', hIu, hcu⟩ := hγedge
      exact core vβ hvW (fun h' => hne (h.symm.trans h'.symm)) (Or.inr hvβ)
        ⟨i, hi', hIu, Or.inl hcu⟩
    · -- `z₂ = vβ`, use `zγ`
      have hβedge : ∃ i ∈ s, Incident ends i zγ ∧ c i = β := by
        have h' := hzβ
        unfold Misses at h'
        push Not at h'
        exact h'
      obtain ⟨i, hi', hIu, hcu⟩ := hβedge
      exact core zγ hzW (fun h' => hne (h'.trans h)) (Or.inl hzγ) ⟨i, hi', hIu, Or.inr hcu⟩
  · -- the other end is outside `W`: a second exit end
    exact hz₂a (uniq (hrz₂.symm.trans hra.symm) hE.start hz₂W hz₂m)

end GoldbergSeymour

-- Source module GoldbergSeymour.HierAux
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Statements A and I for hierarchies, and auxiliary lemmas

* `FirstE`: the first tree edge is the connecting edge (coloured `δ n`, into `w m`).
* `StmtA … q`: every hierarchy with `q` levels over a base colouring is elementary (Jing's
  Statement A).
* `StmtI … j`: exit uniqueness for the level `U_j` of a hierarchy, for a colour `α ≠ α₀` missing
  in and closed for `U_j` (Jing's Claim 5.3 (b)).
* Auxiliary lemmas: tree edges lie inside the levels, `IsLow.congr_seq`, `IsHier.isLow_update`,
  `kempeClosed_of_colClosed`, `IsExit.symm`, `IsExit.disjoint_of_ne_end`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {B : Finset V} {y y' : ℕ → V} {f f' : ℕ → ι} {Dn : Finset (Fin k)}
  {G : Fin k → Finset (Fin k)} {α₀ γ : Fin k} {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)}
  {q P : ℕ}

/-- The first tree edge is the connecting edge: coloured `δn`, into the vertex `wm`. -/
def FirstE (c : ι → Fin k) (δn : Fin k) (wm : V) (y : ℕ → V) (f : ℕ → ι) (P : ℕ) : Prop :=
  1 ≤ P → y 1 = wm ∧ c (f 1) = δn

/-- **Statement A** for hierarchies with `q` levels over levels `L m`, `m ≤ M`, of stage `n`. -/
def StmtA [Fintype ι] (ends : ι → V × V) (s : Finset ι) (e : ι) (k n M q : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (α₀ γ : Fin k) (δ : ℕ → Fin k) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ)
    (y : ℕ → V) (f : ℕ → ι) (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k)) (P : ℕ), m ≤ M →
    Base ends s c e α₀ γ δ n L w m →
    IsHier ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q P →
    FirstE c (δ n) (w m) y f P → Elementary ends s c (TV (L m) y P)

/-- **Exit uniqueness for the level `U_j`** of a hierarchy (Jing's Claim 5.3 (b)). -/
def StmtI [Fintype ι] (ends : ι → V × V) (s : Finset ι) (e : ι) (k n M j : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (α₀ γ : Fin k) (δ : ℕ → Fin k) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ)
    (y : ℕ → V) (f : ℕ → ι) (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k)), m ≤ M →
    Base ends s c e α₀ γ δ n L w m →
    IsLow ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ j →
    FirstE c (δ n) (w m) y f (pb j) → ∀ α β : Fin k, α ≠ α₀ →
    (∃ v ∈ TV (L m) y (pb j), Misses ends s c v α) →
    (∀ g ∈ s, IsBoundary ends (TV (L m) y (pb j)) g → c g ≠ α) →
    ∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ),
      IsExit ends s c α β (TV (L m) y (pb j)) x₁ g₁ m₁ →
      IsExit ends s c α β (TV (L m) y (pb j)) x₂ g₂ m₂ → x₁ m₁ = x₂ m₂

/-! ### Tree edges lie inside the levels -/

theorem IsLvl.ends_mem {a b : ℕ} (h : IsLvl ends s c α₀ γ Dn B y f a b G) {i : ℕ} (hai : a < i)
    (hib : i ≤ b) : (ends (f i)).1 ∈ TV B y b ∧ (ends (f i)).2 ∈ TV B y b := by
  obtain ⟨u, hu, hJ⟩ := h.joins i hai hib
  have hy : y i ∈ TV B y b := mem_TV_self (by omega) hib
  have hu' : u ∈ TV B y b := TV_mono (by omega) hu
  rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨e1 ▸ hy, e2 ▸ hu'⟩
  · exact ⟨e1 ▸ hu', e2 ▸ hy⟩

/-- Every index below `pb q` lies in one of the levels. -/
theorem IsLow.exists_lvl {i : ℕ} (h1 : 1 ≤ i) :
    ∀ q, IsLow ends s c α₀ γ Dn B y f pb Γ q → i ≤ pb q →
      ∃ j < q, pb j < i ∧ i ≤ pb (j + 1) := by
  intro q
  induction q with
  | zero =>
    intro h hi
    rw [h.zero] at hi
    omega
  | succ q ih =>
    intro h hi
    by_cases hq : i ≤ pb q
    · obtain ⟨j, hj, h2, h3⟩ := ih (h.mono (Nat.le_succ q)) hq
      exact ⟨j, by omega, h2, h3⟩
    · exact ⟨q, Nat.lt_succ_self q, by omega, hi⟩

theorem IsLow.edge_mem (h : IsLow ends s c α₀ γ Dn B y f pb Γ q) {i : ℕ} (h1 : 1 ≤ i)
    (hi : i ≤ pb q) : f i ∈ s := by
  obtain ⟨j, hj, h2, h3⟩ := IsLow.exists_lvl h1 q h hi
  exact (h.lvl j hj).mem i h2 h3

theorem IsLow.ends_mem (h : IsLow ends s c α₀ γ Dn B y f pb Γ q) {i : ℕ} (h1 : 1 ≤ i)
    (hi : i ≤ pb q) : (ends (f i)).1 ∈ TV B y (pb q) ∧ (ends (f i)).2 ∈ TV B y (pb q) := by
  obtain ⟨j, hj, h2, h3⟩ := IsLow.exists_lvl h1 q h hi
  obtain ⟨e1, e2⟩ := (h.lvl j hj).ends_mem h2 h3
  have hsub : TV B y (pb (j + 1)) ⊆ TV B y (pb q) :=
    TV_mono (h.pb_mono (i := j + 1) (j := q) (by omega) le_rfl)
  exact ⟨hsub e1, hsub e2⟩

/-! ### Changing the sequence beyond the levels -/

theorem IsLow.congr_seq (h : IsLow ends s c α₀ γ Dn B y f pb Γ q)
    (hy : ∀ j, 1 ≤ j → j ≤ pb q → y' j = y j) (hf : ∀ j, 1 ≤ j → j ≤ pb q → f' j = f j) :
    IsLow ends s c α₀ γ Dn B y' f' pb Γ q := by
  have hTV : ∀ i ≤ pb q, TV B y' i = TV B y i := fun i hi =>
    TV_congr fun j h1 h2 => hy j h1 (by omega)
  have hpb : ∀ j ≤ q, pb j ≤ pb q := fun j hj => h.pb_mono hj le_rfl
  refine ⟨h.zero, h.lt, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · exact (h.lvl j hj).congr_seq (fun i h1 h2 => hy i h1 (h2.trans (hpb (j + 1) (by omega))))
      (fun i h1 h2 => hf i h1 (h2.trans (hpb (j + 1) (by omega))))
  · rw [hTV _ (hpb (j + 1) (by omega))]; exact h.closed j hj
  · rw [hTV _ (hpb j (by omega)), hTV _ (hpb (j + 1) (by omega))]; exact h.fresh j hj

/-- A hierarchy whose top set is closed up to the reserved colours is the next `IsLow`, for any
breakpoints agreeing with `pb` up to `q` and with value `P` at `q + 1`. -/
theorem IsHier.isLow_of (h : IsHier ends s c α₀ γ Dn B y f pb Γ q P) {pb' : ℕ → ℕ}
    (h1 : ∀ i ≤ q, pb' i = pb i) (h2 : pb' (q + 1) = P) (hlt : pb q < P)
    (hcl : GClosed ends s c Dn (Γ q) (TV B y P)) :
    IsLow ends s c α₀ γ Dn B y f pb' Γ (q + 1) := by
  refine ⟨by rw [h1 0 (Nat.zero_le _)]; exact h.low.zero, fun j hj => ?_, fun j hj => ?_,
    fun j hj => ?_, fun j hj => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
    · rw [h1 j (by omega), h1 (j + 1) (by omega)]; exact h.low.lt j hj'
    · rw [hj', h1 q le_rfl, h2]; exact hlt
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
    · rw [h1 j (by omega), h1 (j + 1) (by omega)]; exact h.low.lvl j hj'
    · rw [hj', h1 q le_rfl, h2]; exact h.top
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
    · rw [h1 (j + 1) (by omega)]; exact h.low.closed j hj'
    · rw [hj', h2]; exact hcl
  · rw [h1 j (by omega), h1 (j + 1) (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
    · exact h.low.fresh j hj'
    · exact h.fresh j hj'

/-- `IsHier.isLow_of` for the breakpoints with `pb (q + 1)` set to the top. -/
theorem IsHier.isLow_update (h : IsHier ends s c α₀ γ Dn B y f pb Γ q P) (hlt : pb q < P)
    (hcl : GClosed ends s c Dn (Γ q) (TV B y P)) :
    IsLow ends s c α₀ γ Dn B y f (fun i => if i = q + 1 then P else pb i) Γ (q + 1) :=
  h.isLow_of (fun i hi => if_neg (by omega)) (if_pos rfl) hlt hcl

/-! ### Chains and exits -/

omit [Fintype V] in
/-- A set closed for the colours `p` and `q` is a union of `p`/`q`-chains. -/
theorem kempeClosed_of_colClosed {T : Finset V} {p q : Fin k}
    (hp : ∀ g ∈ s, IsBoundary ends T g → c g ≠ p)
    (hq : ∀ g ∈ s, IsBoundary ends T g → c g ≠ q) :
    KempeClosed ends s c p q {v | v ∈ T} := by
  intro i hi hcol
  have h := kempeClosed_compl_of_colClosed hp hq i hi hcol
  exact not_iff_not.mp h

omit [Fintype V] in
theorem IsExit.symm {α β : Fin k} {X : Finset V} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hE : IsExit ends s c α β X x g m) : IsExit ends s c β α X x g m :=
  ⟨hE.one_le, hE.path.symm, hE.start, hE.out, hE.last.symm⟩

omit [Fintype V] in
/-- An exit path with a different end is disjoint from an exit path that is an entire chain. -/
theorem IsExit.disjoint_of_ne_end (hc : ProperOn ends s c) {α β : Fin k} {X : Finset V}
    {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ} (hE₁ : IsExit ends s c α β X x₁ g₁ m₁)
    (hE₂ : IsExit ends s c α β X x₂ g₂ m₂) (h0 : MissAB ends s c α β (x₂ 0))
    (hne : x₁ m₁ ≠ x₂ m₂) : ∀ l ≤ m₁, x₁ l ∉ pathSet x₂ m₂ := by
  have hK := hE₂.path.kempeClosed hc hE₂.one_le h0 hE₂.last
  intro l hl hmem
  have h1 : x₁ m₁ ∈ pathSet x₂ m₂ :=
    (hE₁.path.mem_iff_of_closed hK m₁ le_rfl).mpr ((hE₁.path.mem_iff_of_closed hK l hl).mp hmem)
  obtain ⟨l', hl', heq⟩ := mem_pathSet.mp h1
  rcases Nat.eq_zero_or_pos l' with rfl | hpos
  · exact hE₁.out m₁ hE₁.one_le le_rfl (heq ▸ hE₂.start)
  · rcases Nat.eq_or_lt_of_le hl' with rfl | hlt
    · exact hne heq.symm
    · exact hE₂.path.not_missAB hc hpos (by omega) (heq ▸ hE₁.last)

end GoldbergSeymour

-- Source module GoldbergSeymour.HierSwap
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Kempe changes on the top level of a hierarchy (towards Jing's Claims 5.6 and 5.7)

* `exists_path_from`: the entire `α`/`β`-chain of a chain end, as a chain path.
* `chain_avoids_of_uniq`: if `α` is missing at `u ∈ W`, the `α`/`β`-exit paths of the elementary
  set `W` have at most one end, and the chain end `a ∉ W` is not on the chain of `u`, then the
  chain of `a` avoids `W` (Jing: "`P_u(α, β)` is the only `(α, β)`-path intersecting `W`").
* `IsHier.kempe_top`: a hierarchy survives a Kempe change on `α`, `β`, given the levels below
  under the new colouring, if the chain contains no vertex of the tree (before the last one)
  missing `α` or `β`, the tree edges of the top level up to `i₀` keep their colours,
  and (if `i₀ < P`) both colours are missing in `TV i₀`, as are the dangerous colours for which
  `α` or `β` are reserved.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {B : Finset V} {y : ℕ → V} {f : ℕ → ι} {Dn : Finset (Fin k)}
  {α₀ γ : Fin k} {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

/-- The entire chain of a chain end `z` with an incident `α`/`β`-edge, as a chain path. -/
theorem exists_path_from (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {α β : Fin k} (hαβ : α ≠ β) {z : V} (hz : MissAB ends s c α β z) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hiz : Incident ends i₀ z) (hcol₀ : c i₀ = α ∨ c i₀ = β) :
    ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), 1 ≤ m ∧ IsChainPath ends s c α β x g m ∧ x 0 = z ∧
      MissAB ends s c α β (x m) := by
  obtain ⟨x, g, m, hm1, hP, hx0, hmax⟩ := exists_maxChainPath hloop hi₀ hiz hcol₀
  exact ⟨x, g, m, hm1, hP, hx0, hP.end_missAB hc hloop hαβ hm1 (hx0 ▸ hz) hmax⟩

/-- **The chain of a foreign chain end avoids `W`**, when the exit paths of `W` have at most
one end and the chain does not contain the vertex of `W` missing `α`. -/
theorem chain_avoids_of_uniq [Fintype ι] (hc : ProperOn ends s c)
    (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {W : Finset V} (hel : Elementary ends s c W)
    {α β : Fin k} (hαβ : α ≠ β) {u : V} (huW : u ∈ W) (huα : Misses ends s c u α)
    (hI : ∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ), IsExit ends s c α β W x₁ g₁ m₁ →
      IsExit ends s c α β W x₂ g₂ m₂ → x₁ m₁ = x₂ m₂)
    {a : V} (haW : a ∉ W) (ham : MissAB ends s c α β a)
    (hua : ¬ (kempeGraph ends s c α β).Reachable a u) :
    ∀ t ∈ W, ¬ (kempeGraph ends s c α β).Reachable a t := by
  intro t ht hr
  obtain ⟨x, g, m, hE, hxm⟩ := exists_exit_of_reachable hr ht haW ham
  -- an end outside `W` reachable from `W` is `a`
  have uniq : ∀ {w v : V}, (kempeGraph ends s c α β).Reachable w v → v ∈ W → w ∉ W →
      MissAB ends s c α β w → w = a := by
    intro w v hr' hv hw hwm
    obtain ⟨x', g', m', hE', hxm'⟩ := exists_exit_of_reachable hr' hv hw hwm
    rw [← hxm', ← hxm]
    exact hI _ _ _ _ _ _ hE' hE
  obtain ⟨hi, hI', hcol⟩ := hE.last_edge
  rw [hxm] at hI'
  obtain ⟨z₂, hz₂a, hz₂m, hrz₂⟩ := exists_other_end hc hloop hαβ ham hi hI' hcol
  by_cases hz₂W : z₂ ∈ W
  · rcases hz₂m with hz₂α | hz₂β
    · -- `z₂` misses `α`: it is `u`
      have : z₂ = u := by
        by_contra hne
        exact hel z₂ hz₂W u huW hne α hz₂α huα
      exact hua (this ▸ hrz₂)
    · have hz₂u : z₂ ≠ u := fun h => hua (h ▸ hrz₂)
      -- `u` has a `β`-edge
      have huβ : ¬ Misses ends s c u β := fun h => hel z₂ hz₂W u huW hz₂u β hz₂β h
      have hβedge : ∃ i ∈ s, Incident ends i u ∧ c i = β := by
        unfold Misses at huβ
        push Not at huβ
        exact huβ
      obtain ⟨i, hi', hIu, hcu⟩ := hβedge
      obtain ⟨wu, hwu, hwum, hru⟩ :=
        exists_other_end hc hloop hαβ (Or.inl huα) hi' hIu (Or.inr hcu)
      by_cases hwuW : wu ∈ W
      · rcases hwum with h | h
        · exact hwu (by
            by_contra hne
            exact hel wu hwuW u huW hne α h huα)
        · have : wu = z₂ := by
            by_contra hne
            exact hel wu hwuW z₂ hz₂W hne β h hz₂β
          rw [this] at hru
          exact hua (hrz₂.trans hru.symm)
      · have : wu = a := uniq hru.symm huW hwuW hwum
        rw [this] at hru
        exact hua hru.symm
  · exact hz₂a (uniq (hrz₂.symm.trans hr) ht hz₂W hz₂m)

/-- **The top level under a Kempe change** (the "routine" part of Jing's Claim 5.7). -/
theorem IsHier.kempe_top {α β : Fin k} {C : Set V}
    (H : IsHier ends s c α₀ γ Dn B y f pb Γ q P) (hK : KempeClosed ends s c α β C)
    (hqP : pb q < P)
    (hLow : IsLow ends s (kempeSwap ends c α β C) α₀ γ Dn B y f pb Γ q)
    (hm : ∀ v ∈ TV B y (P - 1), v ∈ C → ¬ Misses ends s c v α ∧ ¬ Misses ends s c v β)
    {i₀ : ℕ} (hi₀ : pb q ≤ i₀)
    (hu : i₀ < P → ∃ u ∈ TV B y i₀, Misses ends s c u α)
    (hw : i₀ < P → ∃ w ∈ TV B y i₀, Misses ends s c w β)
    (hun : ∀ i, pb q < i → i ≤ i₀ → kempeSwap ends c α β C (f i) = c (f i))
    (hΓ : i₀ < P → ∀ x, (x = α ∨ x = β) → ∀ d, Dang ends s c Dn (TV B y (pb q)) d →
      x ∈ Γ q d → ∃ v ∈ TV B y i₀, Misses ends s c v d) :
    IsHier ends s (kempeSwap ends c α β C) α₀ γ Dn B y f pb Γ q P := by
  have hm' : ∀ v ∈ TV B y (P - 1), ∀ d,
      Misses ends s (kempeSwap ends c α β C) v d ↔ Misses ends s c v d :=
    fun v hv d => misses_kempeSwap_of_clean hK (hm v hv) d
  have hTVq : TV B y (pb q) ⊆ TV B y (P - 1) := TV_mono (by omega)
  have hmq : ∀ v ∈ TV B y (pb q), ∀ d,
      Misses ends s (kempeSwap ends c α β C) v d ↔ Misses ends s c v d :=
    fun v hv d => hm' v (hTVq hv) d
  have hD : ∀ d, Dang ends s (kempeSwap ends c α β C) Dn (TV B y (pb q)) d ↔
      Dang ends s c Dn (TV B y (pb q)) d := fun d => dang_congr hmq
  have htop := H.top
  -- a tree edge of the top level whose colour changes has index beyond `i₀`
  have hchg : ∀ i, pb q < i → i ≤ P → kempeSwap ends c α β C (f i) ≠ c (f i) →
      i₀ < i ∧ (kempeSwap ends c α β C (f i) = α ∨ kempeSwap ends c α β C (f i) = β) := by
    intro i hai hib hne
    obtain ⟨-, hcol', -⟩ := kempeSwap_ne_cases hne
    refine ⟨?_, hcol'⟩
    by_contra hle
    push Not at hle
    exact hne (hun i hai hle)
  refine ⟨hLow, ⟨htop.le, ?_, ?_, ?_, htop.mem, htop.new, htop.joins, ?_, ?_⟩, ?_⟩
  · intro d hd x hx
    obtain ⟨h1, h2, v, hv, hmv⟩ := htop.gsub d ((hD d).mp hd) x hx
    exact ⟨h1, h2, v, hv, (hmq v hv x).mpr hmv⟩
  · exact fun d hd => htop.gcard d ((hD d).mp hd)
  · exact fun d d' hd hd' => htop.gdisj d d' ((hD d).mp hd) ((hD d').mp hd')
  · intro i hai hib h2
    by_cases hch : kempeSwap ends c α β C (f i) = c (f i)
    · obtain ⟨v, hv, hmv⟩ := htop.taa i hai hib h2
      rw [hch]
      exact ⟨v, hv, (hm' v (TV_mono (by omega) hv) _).mpr hmv⟩
    · obtain ⟨hi, hcol⟩ := hchg i hai hib hch
      rcases hcol with h | h
      · obtain ⟨u, huT, huα⟩ := hu (by omega)
        rw [h]
        exact ⟨u, TV_mono (by omega) huT, (hm' u (TV_mono (by omega) huT) α).mpr huα⟩
      · obtain ⟨w, hwT, hwβ⟩ := hw (by omega)
        rw [h]
        exact ⟨w, TV_mono (by omega) hwT, (hm' w (TV_mono (by omega) hwT) β).mpr hwβ⟩
  · intro i hai hib d hd hG
    have hd' := (hD d).mp hd
    by_cases hch : kempeSwap ends c α β C (f i) = c (f i)
    · rw [hch] at hG
      obtain ⟨v, hv, hmv⟩ := htop.use i hai hib d hd' hG
      exact ⟨v, hv, (hm' v (TV_mono (by omega) hv) _).mpr hmv⟩
    · obtain ⟨hi, hcol⟩ := hchg i hai hib hch
      have hx : kempeSwap ends c α β C (f i) = α ∨ kempeSwap ends c α β C (f i) = β := hcol
      obtain ⟨v, hv, hmv⟩ := hΓ (by omega) _ hx d hd' hG
      exact ⟨v, TV_mono (by omega) hv, (hm' v (TV_mono (by omega) hv) d).mpr hmv⟩
  · intro j hj
    have hpb : pb j ≤ pb q := hLow.pb_mono (i := j) (j := q) (by omega) le_rfl
    have h1 : pb (j + 1) = pb q := by rw [hj]
    exact (H.fresh j hj).congr (TV_mono (by rw [h1]; exact hpb))
      (fun v hv d => hmq v (h1 ▸ hv) d)

end GoldbergSeymour

-- Source module GoldbergSeymour.HierCount
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Free colours in a hierarchy (Jing's Claim 5.5)

`exists_free_colour_hier`: if the tree up to `y t` (`t` in the top level) is elementary, there
is a colour `β ≠ α₀` missing in it, outside any given set `F` of at most five colours, not used
on the top tree edges up to `y t`, not dangerous, and reserved only for dangerous colours that
are already missing in the tree up to `y t`.

The count: an elementary set containing the ends of `e` misses at least `|X| + 2` colours, a
nondegenerate tower has `|stage n| ≥ 7 + 2 n`, the top edges up to `y t` use at most `t - pb q`
colours, and each of the at most `n + 1` dangerous colours spoils at most two missing colours
(itself if it is missing in the tree, its two reserved colours otherwise).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

omit [Fintype ι] in
theorem card_TV_of_new {B : Finset V} :
    ∀ t, (∀ i, 1 ≤ i → i ≤ t → y i ∉ TV B y (i - 1)) → (TV B y t).card = B.card + t := by
  intro t
  induction t with
  | zero => intro _; rw [TV_zero]; rfl
  | succ t ih =>
    intro hnew
    have h1 := hnew (t + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at h1
    rw [TV_succ, card_insert_of_notMem h1, ih (fun i h1 h2 => hnew i h1 (by omega))]
    omega

omit [Fintype ι] in
/-- Every tree vertex of a hierarchy is new. -/
theorem IsHier.new_all {Dn : Finset (Fin k)} {B : Finset V}
    (H : IsHier ends s c α₀ γ Dn B y f pb Γ q P) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ P) :
    y i ∉ TV B y (i - 1) := by
  by_cases hq : i ≤ pb q
  · obtain ⟨j, hj, h2, h3⟩ := IsLow.exists_lvl h1 q H.low hq
    exact (H.low.lvl j hj).new i h2 h3
  · exact H.top.new i (by omega) hi

set_option maxHeartbeats 1000000 in
/-- **Free colours** (Jing's Claim 5.5). -/
theorem exists_free_colour_hier (G : GSCtx ends s e k n)
    (hB : Base ends s c e α₀ γ δ n L w m)
    (H : IsHier ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q P) {t : ℕ}
    (ht : pb q ≤ t) (htP : t ≤ P) (hel : Elementary ends s c (TV (L m) y t))
    (F : Finset (Fin k)) (hF : F.card ≤ 5) :
    ∃ β, (∃ v ∈ TV (L m) y t, Misses ends s c v β) ∧ β ≠ α₀ ∧ β ∉ F ∧
      (∀ i, pb q < i → i ≤ t → c (f i) ≠ β) ∧
      ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) β ∧
      ∀ d, Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → β ∈ Γ q d →
        ∃ v ∈ TV (L m) y t, Misses ends s c v d := by
  set Dn := (range (n + 1)).image δ with hDn
  have hcardTV : (TV (L m) y t).card = (L m).card + t :=
    card_TV_of_new t fun i h1 h2 => H.new_all h1 (h2.trans htP)
  have hst := card_stage_nondeg G.hloop G.hdeg G.hno G.he G.hNB hB.proper hB.miss hB.seven
    hB.nd n le_rfl
  have hLcard : 7 + 2 * n ≤ (L m).card := hst.trans (card_le_card hB.stage_sub)
  have hends : endsSet ends e ⊆ TV (L m) y t :=
    (endsSet_subset_stage (ends := ends) (s := s) (c := c) (e := e) (α₀ := α₀) (δ := δ) n).trans
      (hB.stage_sub.trans (base_subset_TV _))
  have hA : 9 + 2 * n + t ≤ (missSet ends s c (TV (L m) y t)).card := by
    have := card_missSet_ge G.hloop G.hdeg G.he hel hends
    omega
  -- the colours to avoid
  set used : Finset (Fin k) := (Icc (pb q + 1) t).image fun i => c (f i) with hused_def
  have hused : used.card ≤ t - pb q := by
    refine card_image_le.trans ?_
    rw [Nat.card_Icc]; omega
  set bad : Fin k → Finset (Fin k) :=
    fun d => if (∃ v ∈ TV (L m) y t, Misses ends s c v d) then {d} else Γ q d with hbad_def
  set DD := Dn.filter fun d => Dang ends s c Dn (TV (L m) y (pb q)) d with hDD
  have hbad : ∀ d ∈ DD, (bad d).card ≤ 2 := by
    intro d hd
    by_cases hmiss : ∃ v ∈ TV (L m) y t, Misses ends s c v d
    · have : bad d = {d} := if_pos hmiss
      rw [this, card_singleton]; omega
    · have : bad d = Γ q d := if_neg hmiss
      rw [this]
      exact (H.top.gcard d (mem_filter.mp hd).2).le
  have hDcard : Dn.card ≤ n + 1 := by
    have := card_image_le (s := range (n + 1)) (f := δ)
    rwa [card_range] at this
  have hBadD : (DD.biUnion bad).card ≤ 2 * (n + 1) := by
    refine card_biUnion_le.trans ?_
    have h1 : ∑ d ∈ DD, (bad d).card ≤ ∑ _d ∈ DD, 2 := Finset.sum_le_sum hbad
    have h2 : ∑ _d ∈ DD, 2 = DD.card * 2 := by rw [sum_const, smul_eq_mul]
    have h3 : DD.card ≤ Dn.card := card_filter_le _ _
    omega
  have hR : (insert α₀ (F ∪ used ∪ DD.biUnion bad)).card <
      (missSet ends s c (TV (L m) y t)).card := by
    have h1 := card_insert_le α₀ (F ∪ used ∪ DD.biUnion bad)
    have h2 := card_union_le (F ∪ used) (DD.biUnion bad)
    have h3 := card_union_le F used
    omega
  obtain ⟨β, hβA, hβR⟩ := exists_mem_notMem_of_card_lt_card hR
  have hβmiss := mem_missSet.mp hβA
  refine ⟨β, hβmiss, fun h => hβR (h ▸ mem_insert_self _ _),
    fun h => hβR (mem_insert_of_mem (mem_union_left _ (mem_union_left _ h))),
    fun i h1 h2 hc => hβR (mem_insert_of_mem (mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨i, mem_Icc.mpr ⟨by omega, h2⟩, hc⟩)))), fun hD => ?_, fun d hd hβΓ => ?_⟩
  · refine hβR (mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
      ⟨β, mem_filter.mpr ⟨hD.1, hD⟩, ?_⟩)))
    have : bad β = {β} := if_pos hβmiss
    rw [this]; exact mem_singleton_self _
  · by_contra hno
    refine hβR (mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
      ⟨d, mem_filter.mpr ⟨hd.1, hd⟩, ?_⟩)))
    have : bad d = Γ q d := if_neg hno
    rw [this]; exact hβΓ

end GoldbergSeymour

-- Source module GoldbergSeymour.HierSwap2
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# States of the proof of Statement A and the two modes of Kempe change (Jing's Claim 5.7)

`AState`: a hierarchy with a nonempty top level over a base colouring, whose tree before the
last vertex `y P` is elementary (Jing's (5.0)).

Both swap lemmas concern `π = c / X`, `X` an entire `a`/`b`-chain path with no vertex of the
tree before `y P` missing `a` or `b`, under the conditions of `IsHier.kempe_top` for the top
level:

* `AState.swap_out` (Claim 5.7 (i)): some `x ∈ {a, b}`, `x ≠ α₀`, is missing in a level `U_r`
  avoided by `X`; above `U_r` the tree edges keep their colours and the two colours are reserved
  (or not missing) in every level.
* `AState.swap_through` (Claim 5.7 (ii)): `a`, `b` are neither missing in `U_q` nor connecting
  colours (then `X` may pass through the base).

In both cases `π` gives again a state, with the same missing colours before `y P`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

omit [DecidableEq V] [Fintype V] [Fintype ι] in
theorem kempeSwap_comm (c : ι → Fin k) (a b : Fin k) (C : Set V) :
    kempeSwap ends c b a C = kempeSwap ends c a b C := by
  funext i
  by_cases h : c i = a ∨ c i = b
  · rw [kempeSwap_mem_or (Or.symm h), kempeSwap_mem_or h, Equiv.swap_comm]
  · rw [kempeSwap_of_not h, kempeSwap_of_not (fun h' => h (Or.symm h'))]

omit [Fintype ι] in
/-- Every tree edge of a hierarchy joins its vertex to an earlier one. -/
theorem IsHier.joins_all {Dn : Finset (Fin k)} {B : Finset V}
    (H : IsHier ends s c α₀ γ Dn B y f pb Γ q P) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ P) :
    f i ∈ s ∧ ∃ u ∈ TV B y (i - 1), Joins ends (f i) (y i) u := by
  by_cases hq : i ≤ pb q
  · obtain ⟨j, hj, h2, h3⟩ := IsLow.exists_lvl h1 q H.low hq
    exact ⟨(H.low.lvl j hj).mem i h2 h3, (H.low.lvl j hj).joins i h2 h3⟩
  · exact ⟨H.top.mem i (by omega) hi, H.top.joins i (by omega) hi⟩

omit [Fintype ι] in
/-- Every tree edge of a hierarchy after the first has a colour missing before it. -/
theorem IsHier.taa_all {Dn : Finset (Fin k)} {B : Finset V}
    (H : IsHier ends s c α₀ γ Dn B y f pb Γ q P) {i : ℕ} (h2 : 2 ≤ i) (hi : i ≤ P) :
    ∃ v ∈ TV B y (i - 1), Misses ends s c v (c (f i)) := by
  by_cases hq : i ≤ pb q
  · obtain ⟨j, hj, h2', h3⟩ := IsLow.exists_lvl (by omega : 1 ≤ i) q H.low hq
    exact (H.low.lvl j hj).taa i h2' h3 h2
  · exact H.top.taa i (by omega) hi h2

/-- A state of the proof of Statement A (Jing's (5.0)). -/
structure AState (ends : ι → V × V) (s : Finset ι) (e : ι) (n : ℕ) (c : ι → Fin k)
    (α₀ γ : Fin k) (δ : ℕ → Fin k) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ) (y : ℕ → V)
    (f : ℕ → ι) (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k)) (q P : ℕ) : Prop where
  base : Base ends s c e α₀ γ δ n L w m
  hier : IsHier ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q P
  first : FirstE c (δ n) (w m) y f P
  lt : pb q < P
  el : Elementary ends s c (TV (L m) y (P - 1))

set_option maxHeartbeats 2000000 in
/-- **Kempe change avoiding a level** (Jing's Claim 5.7 (i)). -/
theorem AState.swap_out (G : GSCtx ends s e k n)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {a b : Fin k} (hab : a ≠ b)
    {X : ℕ → V} {Xg : ℕ → ι} {MX : ℕ} (hX : IsChainPath ends s c a b X Xg MX)
    (hM1 : 1 ≤ MX) (hX0 : MissAB ends s c a b (X 0)) (hXM : MissAB ends s c a b (X MX))
    (hm : ∀ v ∈ TV (L m) y (P - 1), v ∈ pathSet X MX →
      ¬ Misses ends s c v a ∧ ¬ Misses ends s c v b)
    {i₀ : ℕ} (hi₀ : pb q ≤ i₀)
    (hu : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u a)
    (hw : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u b)
    (hun : ∀ i, pb q < i → i ≤ i₀ → kempeSwap ends c a b (pathSet X MX) (f i) = c (f i))
    (hΓ : i₀ < P → ∀ x, (x = a ∨ x = b) → ∀ d,
      Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → x ∈ Γ q d →
      ∃ v ∈ TV (L m) y i₀, Misses ends s c v d)
    {r : ℕ} (hr : r ≤ q) {x : Fin k} (hx : x = a ∨ x = b) (hxα₀ : x ≠ α₀)
    (hxU : ∃ v ∈ TV (L m) y (pb r), Misses ends s c v x)
    (hdisj : ∀ l ≤ MX, X l ∉ TV (L m) y (pb r))
    (hres : ∀ j, r ≤ j → j < q → ∀ z, (z = a ∨ z = b) →
      (∃ v ∈ TV (L m) y (pb (j + 1)), Misses ends s c v z) →
      GamOf ends s c ((range (n + 1)).image δ) (Γ j) (TV (L m) y (pb (j + 1))) z)
    (hunlow : ∀ i, pb r < i → i ≤ pb q →
      kempeSwap ends c a b (pathSet X MX) (f i) = c (f i)) :
    AState ends s e n (kempeSwap ends c a b (pathSet X MX)) α₀ γ δ L w m y f pb Γ q P ∧
      ∀ v ∈ TV (L m) y (P - 1), ∀ d,
        Misses ends s (kempeSwap ends c a b (pathSet X MX)) v d ↔ Misses ends s c v d := by
  have hK : KempeClosed ends s c a b (pathSet X MX) :=
    hX.kempeClosed S.base.proper hM1 hX0 hXM
  have hLow := S.hier.low
  have hpbr : pb r ≤ pb q := hLow.pb_mono hr le_rfl
  have hUr : TV (L m) y (pb r) ⊆ TV (L m) y (pb q) := TV_mono hpbr
  have hUq : TV (L m) y (pb q) ⊆ TV (L m) y (P - 1) := TV_mono (by have := S.lt; omega)
  have hdisj' : ∀ v ∈ TV (L m) y (pb r), v ∉ pathSet X MX := by
    rintro v hv ⟨l, hl, rfl⟩
    exact hdisj l hl hv
  -- the base
  have hBπ : Base ends s (kempeSwap ends c a b (pathSet X MX)) e α₀ γ δ n L w m := by
    rcases hx with rfl | rfl
    · exact S.base.kempe_path G hLow hr hxα₀ hab hxU hX hM1 hX0 hXM hdisj
    · have h1 := S.base.kempe_path G hLow hr hxα₀ hab.symm hxU hX.symm hM1 hX0.symm hXM.symm
        hdisj
      rwa [kempeSwap_comm] at h1
  -- tree edges below `U_q`
  have he : ∀ i, 1 ≤ i → i ≤ pb q → kempeSwap ends c a b (pathSet X MX) (f i) = c (f i) := by
    intro i h1 hi
    by_cases hir : i ≤ pb r
    · exact kempeSwap_of_first_notMem (hdisj' _ ((hLow.mono hr).ends_mem h1 hir).1)
    · exact hunlow i (by omega) hi
  have hLowπ : IsLow ends s (kempeSwap ends c a b (pathSet X MX)) α₀ γ
      ((range (n + 1)).image δ) (L m) y f pb Γ q := by
    refine hLow.kempe hK (fun v hv hC => hm v (hUq hv) hC) he (fun j hj => ?_)
    by_cases hjr : j + 1 ≤ r
    · exact Or.inl fun v hv hC =>
        hdisj' v (TV_mono (hLow.pb_mono (i := j + 1) (j := r) hjr hr) hv) hC
    · exact Or.inr (hres j (by omega) hj)
  have hHπ := S.hier.kempe_top hK S.lt hLowπ hm hi₀ hu hw hun hΓ
  have hm' : ∀ v ∈ TV (L m) y (P - 1), ∀ d,
      Misses ends s (kempeSwap ends c a b (pathSet X MX)) v d ↔ Misses ends s c v d :=
    fun v hv d => misses_kempeSwap_of_clean hK (hm v hv) d
  refine ⟨⟨hBπ, hHπ, fun h1 => ?_, S.lt, fun u hu' v hv huv d h1 h2 =>
    S.el u hu' v hv huv d ((hm' u hu' d).mp h1) ((hm' v hv d).mp h2)⟩, hm'⟩
  -- the first edge
  obtain ⟨hy1, hf1⟩ := S.first h1
  refine ⟨hy1, ?_⟩
  obtain ⟨hmem, u, hu', hJ⟩ := S.hier.joins_all le_rfl h1
  rw [Nat.sub_self, TV_zero] at hu'
  have huP : u ∉ pathSet X MX := hdisj' u (base_subset_TV _ hu')
  have : kempeSwap ends c a b (pathSet X MX) (f 1) = c (f 1) := by
    by_contra hne
    obtain ⟨hcol, -, hC1⟩ := kempeSwap_ne_cases hne
    exact huP ((hK.mem_of_incident hmem hcol hJ.incident_right).mpr hC1)
  rw [this]; exact hf1

set_option maxHeartbeats 2000000 in
/-- **Kempe change on two colours foreign to the base level** (Jing's Claim 5.7 (ii)). -/
theorem AState.swap_through (G : GSCtx ends s e k n)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {a b : Fin k}
    {X : ℕ → V} {Xg : ℕ → ι} {MX : ℕ} (hX : IsChainPath ends s c a b X Xg MX)
    (hM1 : 1 ≤ MX) (hX0 : MissAB ends s c a b (X 0)) (hXM : MissAB ends s c a b (X MX))
    (hm : ∀ v ∈ TV (L m) y (P - 1), v ∈ pathSet X MX →
      ¬ Misses ends s c v a ∧ ¬ Misses ends s c v b)
    {i₀ : ℕ} (hi₀ : pb q ≤ i₀)
    (hu : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u a)
    (hw : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u b)
    (hun : ∀ i, pb q < i → i ≤ i₀ → kempeSwap ends c a b (pathSet X MX) (f i) = c (f i))
    (hΓ : i₀ < P → ∀ x, (x = a ∨ x = b) → ∀ d,
      Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → x ∈ Γ q d →
      ∃ v ∈ TV (L m) y i₀, Misses ends s c v d)
    (ha : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v a)
    (hb : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v b)
    (haD : ∀ i ≤ n, δ i ≠ a) (hbD : ∀ i ≤ n, δ i ≠ b) :
    AState ends s e n (kempeSwap ends c a b (pathSet X MX)) α₀ γ δ L w m y f pb Γ q P ∧
      ∀ v ∈ TV (L m) y (P - 1), ∀ d,
        Misses ends s (kempeSwap ends c a b (pathSet X MX)) v d ↔ Misses ends s c v d := by
  have hK : KempeClosed ends s c a b (pathSet X MX) :=
    hX.kempeClosed S.base.proper hM1 hX0 hXM
  have hLow := S.hier.low
  have hUq : TV (L m) y (pb q) ⊆ TV (L m) y (P - 1) := TV_mono (by have := S.lt; omega)
  have hBU : L m ⊆ TV (L m) y (pb q) := base_subset_TV _
  have hBπ : Base ends s (kempeSwap ends c a b (pathSet X MX)) e α₀ γ δ n L w m :=
    S.base.kempe_same G hK (fun v hv => ha v (hBU hv)) (fun v hv => hb v (hBU hv)) haD hbD
  -- no tree edge at all is coloured `a` or `b` up to `U_q`
  have hcol : ∀ i, 1 ≤ i → i ≤ pb q → c (f i) ≠ a ∧ c (f i) ≠ b := by
    intro i h1 hi
    rcases Nat.eq_or_lt_of_le h1 with rfl | h2
    · obtain ⟨-, hf1⟩ := S.first (by have := S.lt; omega)
      rw [hf1]; exact ⟨haD n le_rfl, hbD n le_rfl⟩
    · obtain ⟨v, hv, hmv⟩ := S.hier.taa_all (by omega : 2 ≤ i) (by have := S.lt; omega)
      have hvU : v ∈ TV (L m) y (pb q) := TV_mono (by omega) hv
      exact ⟨fun h => ha v hvU (h ▸ hmv), fun h => hb v hvU (h ▸ hmv)⟩
  have he : ∀ i, 1 ≤ i → i ≤ pb q → kempeSwap ends c a b (pathSet X MX) (f i) = c (f i) :=
    fun i h1 hi => kempeSwap_eq_of_ne (hcol i h1 hi).1 (hcol i h1 hi).2
  have hLowπ : IsLow ends s (kempeSwap ends c a b (pathSet X MX)) α₀ γ
      ((range (n + 1)).image δ) (L m) y f pb Γ q := by
    refine hLow.kempe hK (fun v hv hC => hm v (hUq hv) hC) he (fun j hj => Or.inr ?_)
    rintro z (rfl | rfl) ⟨v, hv, hmv⟩
    · exact absurd hmv (ha v (TV_mono (hLow.pb_mono (i := j + 1) (j := q) (by omega) le_rfl) hv))
    · exact absurd hmv (hb v (TV_mono (hLow.pb_mono (i := j + 1) (j := q) (by omega) le_rfl) hv))
  have hHπ := S.hier.kempe_top hK S.lt hLowπ hm hi₀ hu hw hun hΓ
  have hm' : ∀ v ∈ TV (L m) y (P - 1), ∀ d,
      Misses ends s (kempeSwap ends c a b (pathSet X MX)) v d ↔ Misses ends s c v d :=
    fun v hv d => misses_kempeSwap_of_clean hK (hm v hv) d
  refine ⟨⟨hBπ, hHπ, fun h1 => ?_, S.lt, fun u hu' v hv huv d h1 h2 =>
    S.el u hu' v hv huv d ((hm' u hu' d).mp h1) ((hm' v hv d).mp h2)⟩, hm'⟩
  obtain ⟨hy1, hf1⟩ := S.first h1
  refine ⟨hy1, ?_⟩
  have : kempeSwap ends c a b (pathSet X MX) (f 1) = c (f 1) :=
    kempeSwap_eq_of_ne (by rw [hf1]; exact haD n le_rfl) (by rw [hf1]; exact hbD n le_rfl)
  rw [this]; exact hf1

end GoldbergSeymour

-- Source module GoldbergSeymour.HierStep
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The descent step in Jing's Claim 5.3 (b)

`hier_step`: let `U = U_{j+1}` be a level of a hierarchy, `α` closed for `U`, and `P₁`, `P₂` two
`α`/`β`-exit paths of `U` with different ends, `P₂` starting at the tree vertex `b₂ = y t₂` of
the last level and `P₁` at a vertex before `b₂`. Let `η` be missing at `b₂`,
`φ_η = c / (G − U, α, η)` and `σ = φ_η / P₂`. If `σ` is a base colouring, then

* `β` is missing nowhere before `b₂` (the tree up to `b₂` is elementary under `σ`, Statement A);
* the tree up to `b₂`, extended by the first edge of `P₁` and closed greedily, is a level `U'` of
  a hierarchy under `σ`, with two `β`/`η`-exit paths (subpaths of `P₁`, `P₂`) with different ends
  and smaller total length; `β` is missing at `b₂` and closed for `U'`, and the new exit paths
  start after `b₂` (the first one strictly).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)}

set_option maxHeartbeats 4000000 in
/-- **The descent step of Claim 5.3 (b).** -/
theorem hier_step (G : GSCtx ends s e k n) {M j : ℕ} (hA : StmtA ends s e k n M j)
    (hmM : m ≤ M) (hB : Base ends s c e α₀ γ δ n L w m)
    (hLow : IsLow ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ (j + 1))
    (hF : FirstE c (δ n) (w m) y f (pb (j + 1))) {α β η : Fin k}
    (hclα : ∀ g ∈ s, IsBoundary ends (TV (L m) y (pb (j + 1))) g → c g ≠ α)
    {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ}
    (hE₁ : IsExit ends s c α β (TV (L m) y (pb (j + 1))) x₁ g₁ m₁)
    (hE₂ : IsExit ends s c α β (TV (L m) y (pb (j + 1))) x₂ g₂ m₂) (hne : x₁ m₁ ≠ x₂ m₂)
    {t₂ : ℕ} (ht₂ : pb j < t₂) (ht₂' : t₂ ≤ pb (j + 1)) (hx₂ : x₂ 0 = y t₂)
    (hx₁ : x₁ 0 ∈ TV (L m) y (t₂ - 1)) (hη : Misses ends s c (y t₂) η)
    {σ : ι → Fin k}
    (hσeq : σ = kempeSwap ends (kempeSwap ends c α η {u | u ∉ TV (L m) y (pb (j + 1))}) η β
      (pathSet x₂ m₂))
    (hσ : Base ends s σ e α₀ γ δ n L w m) :
    (∀ v ∈ TV (L m) y (t₂ - 1), ¬ Misses ends s c v β) ∧
    ∃ (y' : ℕ → V) (f' : ℕ → ι) (P' : ℕ) (y₁ y₂ : ℕ → V) (h₁ h₂ : ℕ → ι) (M₁ M₂ : ℕ),
      (∀ i ≤ t₂, y' i = y i) ∧ t₂ < P' ∧
      IsLow ends s σ α₀ γ ((range (n + 1)).image δ) (L m) y' f'
        (fun i => if i = j + 1 then P' else pb i) Γ (j + 1) ∧
      FirstE σ (δ n) (w m) y' f' P' ∧
      (∀ v ∈ TV (L m) y (t₂ - 1), ∀ d, Misses ends s σ v d ↔ Misses ends s c v d) ∧
      Misses ends s σ (y t₂) β ∧ β ≠ α₀ ∧
      (∀ g ∈ s, IsBoundary ends (TV (L m) y' P') g → σ g ≠ β) ∧
      IsExit ends s σ β η (TV (L m) y' P') y₁ h₁ M₁ ∧
      IsExit ends s σ β η (TV (L m) y' P') y₂ h₂ M₂ ∧ y₁ M₁ ≠ y₂ M₂ ∧
      M₁ + M₂ < m₁ + m₂ ∧ (∃ t, t₂ < t ∧ t ≤ P' ∧ y₁ 0 = y' t) ∧
      y₂ 0 ∉ TV (L m) y (t₂ - 1) := by
  set Dn := (range (n + 1)).image δ with hDn
  set U := TV (L m) y (pb (j + 1)) with hU
  set W := TV (L m) y (pb j) with hW
  have hlvl := hLow.lvl j (Nat.lt_succ_self j)
  have hlt := hLow.lt j (Nat.lt_succ_self j)
  have hWU : W ⊆ U := TV_mono hlt.le
  have helU : Elementary ends s c U :=
    hA c α₀ γ δ L w m y f pb Γ (pb (j + 1)) hmM hB hLow.isHier hF
  have hb2U : y t₂ ∈ U := mem_TV_self (by omega) ht₂'
  have hb2new : y t₂ ∉ TV (L m) y (t₂ - 1) := hlvl.new t₂ ht₂ ht₂'
  have hT2U : TV (L m) y (t₂ - 1) ⊆ U := TV_mono (by omega)
  have hWT2 : W ⊆ TV (L m) y (t₂ - 1) := TV_mono (by omega)
  have hb2W : y t₂ ∉ W := fun h => hb2new (hWT2 h)
  have hBW : L m ⊆ W := base_subset_TV _
  -- colours
  obtain ⟨z₀, hz₀, hz₀α⟩ := hB.exαL
  have hηnotW : ∀ v ∈ W, ¬ Misses ends s c v η := fun v hv hm =>
    helU v (hWU hv) (y t₂) hb2U (fun h' => hb2W (h' ▸ hv)) η hm hη
  have hclη : ∀ g ∈ s, IsBoundary ends U g → c g ≠ η := by
    refine hLow.closed_of_not_gamOf (Nat.lt_succ_self j) ⟨y t₂, hb2U, hη⟩ (fun hG => ?_)
    obtain ⟨-, -, v, hv, hm⟩ := hlvl.gamOf (hG.mono hWU)
    exact hηnotW v hv hm
  have hclα₀ := hLow.closed_α₀ hB.closed hB.exαL (le_refl (j + 1))
  have hfirst₁ : c (g₁ 1) = β := hE₁.first_colour_of hclα
  have hfirst₂ : c (g₂ 1) = β := hE₂.first_colour_of hclα
  have hJ₂ := hE₂.path.joins 1 le_rfl hE₂.one_le
  simp only [Nat.sub_self] at hJ₂
  have hbd₂ : IsBoundary ends U (g₂ 1) :=
    hJ₂.symm.isBoundary hE₂.start (hE₂.out 1 le_rfl hE₂.one_le)
  have hg₂1 := hE₂.path.mem 1 le_rfl hE₂.one_le
  have hαβ : α ≠ β := fun h => hclα _ hg₂1 hbd₂ (hfirst₂.trans h.symm)
  have hηβ : η ≠ β := fun h => hclη _ hg₂1 hbd₂ (hfirst₂.trans h.symm)
  have hβα₀ : β ≠ α₀ := fun h => hclα₀ _ hg₂1 hbd₂ (hfirst₂.trans h)
  -- `φ = c / (G − U, α, η)` and `σ = φ / P₂`
  have hK₁ : KempeClosed ends s c α η {u | u ∉ U} := kempeClosed_compl_of_colClosed hclα hclη
  set φ := kempeSwap ends c α η {u | u ∉ U} with hφdef
  have hφ : ProperOn ends s φ := hB.proper.kempeSwap hK₁
  have hAφ : AgreeAt ends s c φ U := agreeAt_kempeSwap_of_disjoint hK₁ (fun v hv h => h hv)
  have hE₁φ : IsExit ends s φ η β U x₁ g₁ m₁ := hE₁.swap_compl hK₁ hclα hαβ hηβ
  have hE₂φ : IsExit ends s φ η β U x₂ g₂ m₂ := hE₂.swap_compl hK₁ hclα hαβ hηβ
  have hηφ : Misses ends s φ (x₂ 0) η := by
    rw [hx₂]; exact (hAφ.misses_iff hb2U η).mp hη
  have hK₂ : KempeClosed ends s φ η β (pathSet x₂ m₂) :=
    hE₂φ.path.kempeClosed hφ hE₂φ.one_le (Or.inl hηφ) hE₂φ.last
  subst hσeq
  set σ := kempeSwap ends φ η β (pathSet x₂ m₂) with hσdef
  -- vertices of `U` on `P₂`
  have hP2U : ∀ v ∈ U, v ∈ pathSet x₂ m₂ → v = y t₂ := by
    rintro v hv ⟨l, hl, rfl⟩
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · exact hx₂
    · exact absurd hv (hE₂.out l hpos hl)
  have hb2P : y t₂ ∈ pathSet x₂ m₂ := mem_pathSet.mpr ⟨0, Nat.zero_le _, hx₂⟩
  have hmissσout : ∀ v, v ∉ pathSet x₂ m₂ → ∀ d,
      Misses ends s σ v d ↔ Misses ends s φ v d :=
    fun v hv d => misses_kempeSwap_of_notMem_iff hK₂ hv d
  have hmissσ : ∀ v ∈ U, v ≠ y t₂ → ∀ d, Misses ends s σ v d ↔ Misses ends s c v d :=
    fun v hv hne' d => (hmissσout v (fun h => hne' (hP2U v hv h)) d).trans
      (hAφ.misses_iff hv d).symm
  have hσb2β : Misses ends s σ (y t₂) β := by
    have h1 : Misses ends s σ (y t₂) β ↔ Misses ends s φ (y t₂) (Equiv.swap η β β) :=
      misses_kempeSwap_of_mem_iff hK₂ hb2P β
    rw [Equiv.swap_apply_right] at h1
    exact h1.mpr ((hAφ.misses_iff hb2U η).mp hη)
  -- edges inside `U`
  have hedgeφ : ∀ i, (ends i).1 ∈ U → φ i = c i := fun i h1 =>
    kempeSwap_of_first_notMem (fun h => h h1)
  have hedgeσφ : ∀ i ∈ s, (ends i).1 ∈ U → (ends i).2 ∈ U → σ i = φ i := by
    intro i hi h1 h2
    by_contra hne'
    obtain ⟨hcol, -, hC1⟩ := kempeSwap_ne_cases hne'
    have hC2 := (hK₂ i hi hcol).mp hC1
    exact G.hloop i ((hP2U _ h1 hC1).trans (hP2U _ h2 hC2).symm)
  have htree : ∀ i, 1 ≤ i → i ≤ pb (j + 1) → σ (f i) = c (f i) := by
    intro i h1 hi
    obtain ⟨e1, e2⟩ := hLow.ends_mem h1 hi
    exact (hedgeσφ _ (hLow.edge_mem h1 hi) e1 e2).trans (hedgeφ _ e1)
  -- the levels below `W` under `σ`
  have hLowj := hLow.mono (Nat.le_succ j)
  have hLowφ : IsLow ends s φ α₀ γ Dn (L m) y f pb Γ j :=
    hLowj.kempe hK₁ (fun v hv hC => absurd (hWU hv) hC)
      (fun i h1 hi => hedgeφ _ (hLow.ends_mem h1 (hi.trans hlt.le)).1)
      (fun j' hj' => Or.inl fun v hv hC =>
        hC (TV_mono (hLow.pb_mono (i := j' + 1) (j := j + 1) (by omega) le_rfl) hv))
  have hLowσ : IsLow ends s σ α₀ γ Dn (L m) y f pb Γ j :=
    hLowφ.kempe hK₂ (fun v hv hC => absurd ((hP2U v (hWU hv) hC) ▸ hv) hb2W)
      (fun i h1 hi => by
        obtain ⟨e1, e2⟩ := hLow.ends_mem h1 (hi.trans hlt.le)
        exact hedgeσφ _ (hLow.edge_mem h1 (hi.trans hlt.le)) e1 e2)
      (fun j' hj' => Or.inl fun v hv hC => by
        have hvW : v ∈ W :=
          TV_mono (hLowj.pb_mono (i := j' + 1) (j := j) (by omega) le_rfl) hv
        exact hb2W ((hP2U v (hWU hvW) hC) ▸ hvW))
  -- the tree up to `b₂` under `σ`
  have hmissT : ∀ v ∈ TV (L m) y (t₂ - 1), ∀ d,
      Misses ends s σ v d ↔ Misses ends s c v d :=
    fun v hv d => hmissσ v (hT2U hv) (fun h => hb2new (h ▸ hv)) d
  have htopσ : IsLvl ends s σ α₀ γ Dn (L m) y f (pb j) t₂ (Γ j) :=
    (hlvl.take (by omega) ht₂').congr (t := t₂ - 1) (by omega) (by omega) hmissT
      (fun i hai hib => htree i (by omega) (by omega))
  have hfreshσ : ∀ j', j' + 1 = j → Fresh ends s σ Dn (Γ j') (Γ (j' + 1))
      (TV (L m) y (pb j')) (TV (L m) y (pb (j' + 1))) := by
    intro j' hj'
    refine (hLow.fresh j' (by omega)).congr (TV_mono (hLow.lt j' (by omega)).le)
      (fun v hv d => hmissT v (TV_mono ?_ hv) d)
    rw [hj']; omega
  have hFσ : FirstE σ (δ n) (w m) y f t₂ := fun _ => by
    obtain ⟨hy1, hf1⟩ := hF (by omega)
    exact ⟨hy1, (htree 1 le_rfl (by omega)).trans hf1⟩
  have hel₂ : Elementary ends s σ (TV (L m) y t₂) :=
    hA σ α₀ γ δ L w m y f pb Γ t₂ hmM hσ ⟨hLowσ, htopσ, hfreshσ⟩ hFσ
  have hβT : ∀ v ∈ TV (L m) y (t₂ - 1), ¬ Misses ends s c v β := fun v hv hm =>
    hel₂ v (TV_mono (by omega) hv) (y t₂) (mem_TV_self (by omega) le_rfl)
      (fun h => hb2new (h ▸ hv)) β ((hmissT v hv β).mpr hm) hσb2β
  refine ⟨hβT, ?_⟩
  have hβnotW : ∀ v ∈ W, ¬ Misses ends s c v β := fun v hv => hβT v (hWT2 hv)
  -- the first edge of `P₁`
  have hJ₁ := hE₁.path.joins 1 le_rfl hE₁.one_le
  simp only [Nat.sub_self] at hJ₁
  have hg₁1 := hE₁.path.mem 1 le_rfl hE₁.one_le
  have hx₁1U : x₁ 1 ∉ U := hE₁.out 1 le_rfl hE₁.one_le
  have hφg₁ : φ (g₁ 1) = β := by
    have h1 : φ (g₁ 1) = Equiv.swap α η (c (g₁ 1)) :=
      kempeSwap_compl_apply hK₁ hg₁1 (hE₁.path.out_of_tail hE₁.out 1 le_rfl hE₁.one_le)
    rw [hfirst₁, Equiv.swap_apply_of_ne_of_ne hαβ.symm hηβ.symm] at h1
    exact h1
  have hdisj := hE₁φ.disjoint_of_ne_end hφ hE₂φ (Or.inl hηφ) hne
  have hσx₁ : ∀ l, 1 ≤ l → l ≤ m₁ → σ (g₁ l) = φ (g₁ l) := by
    intro l h1 h2
    by_contra hne'
    obtain ⟨hcol, -, hC1⟩ := kempeSwap_ne_cases hne'
    exact hdisj l h2 ((hK₂.mem_of_incident (hE₁.path.mem l h1 h2) hcol
      (hE₁.path.joins l h1 h2).incident_left).mpr hC1)
  have hσg₁ : σ (g₁ 1) = β := (hσx₁ 1 le_rfl hE₁.one_le).trans hφg₁
  have hext := htopσ.extend hg₁1 (v := x₁ 1) (u := x₁ 0)
    (fun h => hx₁1U (TV_mono ht₂' h)) (TV_mono (by omega) hx₁) hJ₁
    (fun _ => ⟨y t₂, mem_TV_self (by omega) le_rfl, by rw [hσg₁]; exact hσb2β⟩)
    (fun d hd hG => by
      exfalso
      rw [hσg₁] at hG
      obtain ⟨-, -, v, hv, hm⟩ := htopσ.gsub d hd β hG
      exact hβnotW v hv ((hmissT v (hWT2 hv) β).mp hm))
  obtain ⟨y', f', P', hP', hagree, hlvl', hcl'⟩ :=
    IsLvl.exists_gclosed (Fintype.card V) _ _ (t₂ + 1) (by omega) (Nat.sub_le _ _) hext
  have hy'y : ∀ i ≤ t₂, y' i = y i := fun i hi =>
    (hagree i (by omega)).1.trans (if_neg (by omega))
  have hf'f : ∀ i ≤ t₂, f' i = f i := fun i hi =>
    (hagree i (by omega)).2.trans (if_neg (by omega))
  have hy'new : y' (t₂ + 1) = x₁ 1 := (hagree (t₂ + 1) le_rfl).1.trans (if_pos rfl)
  have hTV' : ∀ i ≤ t₂, TV (L m) y' i = TV (L m) y i := fun i hi =>
    TV_congr fun j _ h2 => hy'y j (by omega)
  set U' := TV (L m) y' P' with hU'
  have hT2U' : TV (L m) y t₂ ⊆ U' := by
    rw [← hTV' t₂ le_rfl]; exact TV_mono (by omega)
  -- the new hierarchy
  have hLowσ' : IsLow ends s σ α₀ γ Dn (L m) y' f' pb Γ j :=
    hLowσ.congr_seq (fun i _ h2 => hy'y i (by omega)) (fun i _ h2 => hf'f i (by omega))
  have hfreshσ' : ∀ j', j' + 1 = j → Fresh ends s σ Dn (Γ j') (Γ (j' + 1))
      (TV (L m) y' (pb j')) (TV (L m) y' (pb (j' + 1))) := by
    intro j' hj'
    have h1 := hLow.lt j' (by omega)
    rw [hj'] at h1
    rw [hTV' (pb j') (by omega), hTV' (pb (j' + 1)) (by rw [hj']; omega)]
    exact hfreshσ j' hj'
  have hHier' : IsHier ends s σ α₀ γ Dn (L m) y' f' pb Γ j P' := ⟨hLowσ', hlvl', hfreshσ'⟩
  have hLow' := hHier'.isLow_update (by omega) hcl'
  have hFσ' : FirstE σ (δ n) (w m) y' f' P' := fun _ => by
    obtain ⟨h1, h2⟩ := hFσ (by omega)
    exact ⟨(hy'y 1 (by omega)).trans h1, by rw [hf'f 1 (by omega)]; exact h2⟩
  have helU' : Elementary ends s σ U' :=
    hA σ α₀ γ δ L w m y' f' pb Γ P' hmM hσ hHier' hFσ'
  have hb2U' : y t₂ ∈ U' := hT2U' (mem_TV_self (by omega) le_rfl)
  -- colours not missing in `W` are not reserved at `U'`
  have hnotG : ∀ x, (∀ v ∈ W, ¬ Misses ends s c v x) → ¬ GamOf ends s σ Dn (Γ j) U' x := by
    intro x hx hG
    have hG' := hG.mono (show TV (L m) y' (pb j) ⊆ U' from TV_mono (by omega))
    obtain ⟨-, -, v, hv, hm⟩ := hlvl'.gamOf hG'
    rw [hTV' (pb j) (by omega)] at hv
    exact hx v hv ((hmissT v (hWT2 hv) x).mp hm)
  have hclβ' : ∀ g ∈ s, IsBoundary ends U' g → σ g ≠ β := by
    intro g hg hb hcg
    have h1 := hcl' g hg hb ⟨y t₂, hb2U', by rw [hcg]; exact hσb2β⟩
    rw [hcg] at h1
    exact hnotG β hβnotW h1
  -- the two paths under `σ`
  have hP₁σ : IsChainPath ends s σ η β x₁ g₁ m₁ :=
    hE₁φ.path.of_eq (fun l h1 h2 => (hσx₁ l h1 h2).symm)
  have hP₂σ : IsChainPath ends s σ η β x₂ g₂ m₂ := hE₂φ.path.kempeSwap_same _
  have ha₁σ : MissAB ends s σ η β (x₁ m₁) :=
    hE₁φ.last.imp (hmissσout _ (hdisj m₁ le_rfl) η).mpr (hmissσout _ (hdisj m₁ le_rfl) β).mpr
  have ha₂σ : MissAB ends s σ η β (x₂ m₂) := hE₂φ.last.kempeSwap hK₂
  have hb1U' : x₁ 0 ∈ U' := hT2U' (TV_mono (by omega) hx₁)
  have key : ∀ a, a ∈ U' → a ∉ U → MissAB ends s σ η β a → Misses ends s σ a η := by
    intro a haU' haU hm
    rcases hm with h | h
    · exact h
    · exact absurd hσb2β (helU' a haU' (y t₂) hb2U' (fun h' => haU (h' ▸ hb2U)) β h)
  have ha₁U : x₁ m₁ ∉ U := hE₁.out m₁ hE₁.one_le le_rfl
  have ha₂U : x₂ m₂ ∉ U := hE₂.out m₂ hE₂.one_le le_rfl
  have hout : x₁ m₁ ∉ U' ∧ x₂ m₂ ∉ U' := by
    by_contra hcon
    have hηU' : ∃ v ∈ U', Misses ends s σ v η := by
      by_cases h1 : x₁ m₁ ∈ U'
      · exact ⟨_, h1, key _ h1 ha₁U ha₁σ⟩
      · have h2 : x₂ m₂ ∈ U' := by
          by_contra h2
          exact hcon ⟨h1, h2⟩
        exact ⟨_, h2, key _ h2 ha₂U ha₂σ⟩
    have hclη' : ∀ g ∈ s, IsBoundary ends U' g → σ g ≠ η := by
      intro g hg hb hcg
      have h1 := hcl' g hg hb (by rw [hcg]; exact hηU')
      rw [hcg] at h1
      exact hnotG η hηnotW h1
    have hKU' : KempeClosed ends s σ η β {v | v ∈ U'} := kempeClosed_of_colClosed hclη' hclβ'
    have h1 : x₁ m₁ ∈ U' := (hP₁σ.mem_iff_of_closed hKU' m₁ le_rfl).mpr hb1U'
    have h2 : x₂ m₂ ∈ U' :=
      (hP₂σ.mem_iff_of_closed hKU' m₂ le_rfl).mpr (by rw [hx₂]; exact hb2U')
    exact helU' _ h1 _ h2 hne η (key _ h1 ha₁U ha₁σ) (key _ h2 ha₂U ha₂σ)
  -- the exit paths of `U'`
  obtain ⟨l₁, hl₁, hl₁U, hl₁last, hL₁⟩ := exists_exit_suffix hP₁σ hb1U' hout.1 ha₁σ
  obtain ⟨l₂, hl₂, hl₂U, hl₂last, hL₂⟩ :=
    exists_exit_suffix hP₂σ (by rw [hx₂]; exact hb2U') hout.2 ha₂σ
  have hx₁1U' : x₁ 1 ∈ U' := by
    rw [← hy'new]; exact mem_TV_self (by omega) hP'
  have hl₁pos : 1 ≤ l₁ := by
    by_contra h0
    obtain rfl : l₁ = 0 := by omega
    exact hl₁last 1 (by omega) hE₁.one_le hx₁1U'
  refine ⟨y', f', P', fun n => x₁ (l₁ + n), fun n => x₂ (l₂ + n), fun n => g₁ (l₁ + n),
    fun n => g₂ (l₂ + n), m₁ - l₁, m₂ - l₂, hy'y, by omega, hLow', hFσ', hmissT, hσb2β, hβα₀,
    hclβ', hL₁.symm, hL₂.symm, ?_, by omega, ?_, ?_⟩
  · show x₁ (l₁ + (m₁ - l₁)) ≠ x₂ (l₂ + (m₂ - l₂))
    rw [show l₁ + (m₁ - l₁) = m₁ by omega, show l₂ + (m₂ - l₂) = m₂ by omega]
    exact hne
  · show ∃ t, t₂ < t ∧ t ≤ P' ∧ x₁ (l₁ + 0) = y' t
    rw [Nat.add_zero]
    have hxl₁U : x₁ l₁ ∉ U := hE₁.out l₁ hl₁pos hl₁.le
    rcases mem_TV.mp hl₁U with h | ⟨t, ht1, htP, hyt⟩
    · exact absurd (base_subset_TV _ h) hxl₁U
    · refine ⟨t, ?_, htP, hyt.symm⟩
      by_contra hle
      push Not at hle
      have : y' t ∈ U := by
        rw [hy'y t hle]; exact mem_TV_self ht1 (hle.trans ht₂')
      exact hxl₁U (hyt ▸ this)
  · show x₂ (l₂ + 0) ∉ TV (L m) y (t₂ - 1)
    rw [Nat.add_zero]
    rcases Nat.eq_zero_or_pos l₂ with rfl | hpos
    · rw [hx₂]; exact hb2new
    · exact fun h => hE₂.out l₂ hpos hl₂.le (hT2U h)

end GoldbergSeymour

-- Source module GoldbergSeymour.HierExitA
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Counterexamples to exit uniqueness for a level of a hierarchy (Jing's Claim 5.3 (b))

* `Base.swap_level`, `IsLow.swap_level`: the interchange of two closed colours outside a level
  keeps base colourings and hierarchies (Jing's (2)).
* `CEH`: a counterexample at level `j + 1`: two `α`/`β`-exit paths of `U_{j+1}` with different
  ends, the second starting at the tree vertex `y t₂` of the last level and the first before it.
* `base_caseI`, `base_caseII`: the colouring `σ = (c / (G − U, α, η)) / P₂` of the descent step
  is a base colouring, in Case I (`β ≠ δ n`) and in Case II (`β = δ n`, by claim (7)).
* `ceh_step`: the descent step produces a new counterexample with smaller total length.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)}

/-- **Jing's (2)**: interchanging outside `U ⊇ L m` two colours different from `α₀` for which
`U` is closed (as it is for `α₀`) gives a base colouring. -/
theorem Base.swap_level (G : GSCtx ends s e k n) (hB : Base ends s c e α₀ γ δ n L w m)
    {U : Finset V} (hLU : L m ⊆ U) {α p : Fin k} (hαα₀ : α ≠ α₀) (hpα₀ : p ≠ α₀)
    (hclα : ∀ g ∈ s, IsBoundary ends U g → c g ≠ α)
    (hclp : ∀ g ∈ s, IsBoundary ends U g → c g ≠ p)
    (hclα₀ : ∀ g ∈ s, IsBoundary ends U g → c g ≠ α₀) :
    Base ends s (kempeSwap ends c α p {u | u ∉ U}) e α₀ γ δ n L w m := by
  have hK := kempeClosed_compl_of_colClosed hclα hclp
  refine hB.kempe_out G hK (fun v hv hC => hC (hLU hv)) ?_
  intro y h M hE
  by_cases hδ : α = δ n ∨ p = δ n
  · have hclδ : ∀ g ∈ s, IsBoundary ends U g → c g ≠ δ n := by
      rcases hδ with h' | h'
      · rw [← h']; exact hclα
      · rw [← h']; exact hclp
    have hAg : AgreeAt ends s c (kempeSwap ends c α p {u | u ∉ U}) U :=
      agreeAt_kempeSwap_of_disjoint hK (fun v hv hC => hC hv)
    have hsame : ∀ g ∈ s, IsBoundary ends U g →
        kempeSwap ends c α p {u | u ∉ U} g = c g :=
      fun g hg hb => kempeSwap_eq_of_ne (hclα g hg hb) (hclp g hg hb)
    exact ⟨y, h, M, hE.of_agreeAt_inside (hB.stage_sub.trans hLU) hAg
      (fun g hg hb hcg => hclα₀ g hg hb ((hsame g hg hb).symm.trans hcg))
      (fun g hg hb hcg => hclδ g hg hb ((hsame g hg hb).symm.trans hcg)), rfl⟩
  · push Not at hδ
    exact ⟨y, h, M, hE.of_sameOn (sameOn_kempeSwap _ (Ne.symm hαα₀) (Ne.symm hpα₀)
      (Ne.symm hδ.1) (Ne.symm hδ.2)).symm, rfl⟩

omit [Fintype ι] in
/-- The interchange of two closed colours outside the top level keeps the hierarchy. -/
theorem IsLow.swap_level {Dn : Finset (Fin k)} {B : Finset V} {q : ℕ}
    (hLow : IsLow ends s c α₀ γ Dn B y f pb Γ q) {α p : Fin k}
    (hclα : ∀ g ∈ s, IsBoundary ends (TV B y (pb q)) g → c g ≠ α)
    (hclp : ∀ g ∈ s, IsBoundary ends (TV B y (pb q)) g → c g ≠ p) :
    IsLow ends s (kempeSwap ends c α p {u | u ∉ TV B y (pb q)}) α₀ γ Dn B y f pb Γ q :=
  hLow.kempe (kempeClosed_compl_of_colClosed hclα hclp) (fun v hv hC => absurd hv hC)
    (fun i h1 hi => kempeSwap_of_first_notMem (fun h => h (hLow.ends_mem h1 hi).1))
    (fun j hj => Or.inl fun v hv hC =>
      hC (TV_mono (hLow.pb_mono (i := j + 1) (j := q) (by omega) le_rfl) hv))

omit [Fintype V] [Fintype ι] in
/-- Two exit paths of a set closed for `α` that start at the same vertex have the same end. -/
theorem IsExit.end_eq_of_start_eq (hc : ProperOn ends s c) {α β : Fin k} {X : Finset V}
    (hclα : ∀ g ∈ s, IsBoundary ends X g → c g ≠ α) {x x' : ℕ → V} {g g' : ℕ → ι} {M M' : ℕ}
    (hE : IsExit ends s c α β X x g M) (hE' : IsExit ends s c α β X x' g' M')
    (h0 : x 0 = x' 0) : x M = x' M' := by
  have hg : g 1 = g' 1 := by
    by_contra hne
    have hJ := hE.path.joins 1 le_rfl hE.one_le
    simp only [Nat.sub_self] at hJ
    have hJ' := hE'.path.joins 1 le_rfl hE'.one_le
    simp only [Nat.sub_self] at hJ'
    exact hc _ (hE.path.mem 1 le_rfl hE.one_le) _ (hE'.path.mem 1 le_rfl hE'.one_le) hne
      ⟨x 0, hJ.incident_right, by rw [h0]; exact hJ'.incident_right⟩
      ((hE.first_colour_of hclα).trans (hE'.first_colour_of hclα).symm)
  have agree := hE.path.agree_of_first hc hE'.path h0 (fun _ _ => hg)
  rcases lt_trichotomy M M' with hlt | heq | hgt
  · exfalso
    have h1 := (agree M le_rfl hlt.le).1
    exact hE'.path.not_missAB hc hE.one_le (by omega) (h1 ▸ hE.last)
  · subst heq
    exact (agree M le_rfl le_rfl).1
  · exfalso
    have h1 := (agree M' hgt.le le_rfl).1
    exact hE.path.not_missAB hc hE'.one_le (by omega) (h1.symm ▸ hE'.last)

/-- The colouring of the descent step: interchange `α` and `η` outside `U`, then swap `η` and
`β` on the path `x₂`. -/
noncomputable def stepCol (ends : ι → V × V) (c : ι → Fin k) (U : Finset V) (α β η : Fin k)
    (x₂ : ℕ → V) (m₂ : ℕ) : ι → Fin k :=
  kempeSwap ends (kempeSwap ends c α η {u | u ∉ U}) η β (pathSet x₂ m₂)

/-- A counterexample to exit uniqueness at the level `U_{j+1}` of a hierarchy. -/
structure CEH (ends : ι → V × V) (s : Finset ι) (e : ι) (n : ℕ) (c : ι → Fin k)
    (α₀ γ : Fin k) (δ : ℕ → Fin k) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ) (y : ℕ → V)
    (f : ℕ → ι) (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k)) (j : ℕ) (α β : Fin k)
    (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ t₂ : ℕ) : Prop where
  base : Base ends s c e α₀ γ δ n L w m
  low : IsLow ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ (j + 1)
  first : FirstE c (δ n) (w m) y f (pb (j + 1))
  hα : α ≠ α₀
  mα : ∃ z ∈ TV (L m) y (pb (j + 1)), Misses ends s c z α
  clα : ∀ g ∈ s, IsBoundary ends (TV (L m) y (pb (j + 1))) g → c g ≠ α
  e₁ : IsExit ends s c α β (TV (L m) y (pb (j + 1))) x₁ g₁ m₁
  e₂ : IsExit ends s c α β (TV (L m) y (pb (j + 1))) x₂ g₂ m₂
  ne : x₁ m₁ ≠ x₂ m₂
  t₂lo : pb j < t₂
  t₂hi : t₂ ≤ pb (j + 1)
  x₂0 : x₂ 0 = y t₂
  x₁0 : x₁ 0 ∈ TV (L m) y (t₂ - 1)

variable {j : ℕ} {α β η : Fin k} {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ t₂ : ℕ}

/-- Basic facts on a counterexample and a colour `η` missing at the later start. -/
theorem CEH.pre (G : GSCtx ends s e k n) {M : ℕ} (hA : StmtA ends s e k n M j) (hmM : m ≤ M)
    (H : CEH ends s e n c α₀ γ δ L w m y f pb Γ j α β x₁ x₂ g₁ g₂ m₁ m₂ t₂)
    (hη : Misses ends s c (y t₂) η) :
    Elementary ends s c (TV (L m) y (pb (j + 1))) ∧ η ≠ α₀ ∧
      (∀ g ∈ s, IsBoundary ends (TV (L m) y (pb (j + 1))) g → c g ≠ η) ∧ α ≠ β ∧ η ≠ β ∧
      β ≠ α₀ ∧ y t₂ ∉ TV (L m) y (t₂ - 1) := by
  have hLow := H.low
  have hlvl := hLow.lvl j (Nat.lt_succ_self j)
  have hlt := hLow.lt j (Nat.lt_succ_self j)
  have ht₂ := H.t₂lo
  have ht₂' := H.t₂hi
  have hWU : TV (L m) y (pb j) ⊆ TV (L m) y (pb (j + 1)) := TV_mono hlt.le
  have helU : Elementary ends s c (TV (L m) y (pb (j + 1))) :=
    hA c α₀ γ δ L w m y f pb Γ (pb (j + 1)) hmM H.base hLow.isHier H.first
  have hb2U : y t₂ ∈ TV (L m) y (pb (j + 1)) := mem_TV_self (by omega) ht₂'
  have hb2new : y t₂ ∉ TV (L m) y (t₂ - 1) := hlvl.new t₂ ht₂ ht₂'
  have hWT2 : TV (L m) y (pb j) ⊆ TV (L m) y (t₂ - 1) := TV_mono (by omega)
  have hb2W : y t₂ ∉ TV (L m) y (pb j) := fun h => hb2new (hWT2 h)
  obtain ⟨z₀, hz₀, hz₀α⟩ := H.base.exαL
  have hz₀W : z₀ ∈ TV (L m) y (pb j) := base_subset_TV _ hz₀
  have hηα₀ : η ≠ α₀ := fun h =>
    helU (y t₂) hb2U z₀ (hWU hz₀W) (fun h' => hb2W (h' ▸ hz₀W)) η hη (h ▸ hz₀α)
  have hclη : ∀ g ∈ s, IsBoundary ends (TV (L m) y (pb (j + 1))) g → c g ≠ η := by
    refine hLow.closed_of_not_gamOf (Nat.lt_succ_self j) ⟨y t₂, hb2U, hη⟩ (fun hG => ?_)
    obtain ⟨-, -, v, hv, hm⟩ := hlvl.gamOf (hG.mono hWU)
    exact helU v (hWU hv) (y t₂) hb2U (fun h' => hb2W (h' ▸ hv)) η hm hη
  have hclα₀ := hLow.closed_α₀ H.base.closed H.base.exαL (le_refl (j + 1))
  have hfirst₂ : c (g₂ 1) = β := H.e₂.first_colour_of H.clα
  have hJ₂ := H.e₂.path.joins 1 le_rfl H.e₂.one_le
  simp only [Nat.sub_self] at hJ₂
  have hbd₂ : IsBoundary ends (TV (L m) y (pb (j + 1))) (g₂ 1) :=
    hJ₂.symm.isBoundary H.e₂.start (H.e₂.out 1 le_rfl H.e₂.one_le)
  have hg₂1 := H.e₂.path.mem 1 le_rfl H.e₂.one_le
  exact ⟨helU, hηα₀, hclη, fun h => H.clα _ hg₂1 hbd₂ (hfirst₂.trans h.symm),
    fun h => hclη _ hg₂1 hbd₂ (hfirst₂.trans h.symm),
    fun h => hclα₀ _ hg₂1 hbd₂ (hfirst₂.trans h), hb2new⟩

set_option maxHeartbeats 1000000 in
/-- **Case I** (`β ≠ δ n`): the colouring of the descent step is a base colouring. -/
theorem base_caseI (G : GSCtx ends s e k n) {M : ℕ} (hA : StmtA ends s e k n M j)
    (hmM : m ≤ M)
    (H : CEH ends s e n c α₀ γ δ L w m y f pb Γ j α β x₁ x₂ g₁ g₂ m₁ m₂ t₂)
    (hη : Misses ends s c (y t₂) η) (hβδ : β ≠ δ n) :
    Base ends s (stepCol ends c (TV (L m) y (pb (j + 1))) α β η x₂ m₂) e α₀ γ δ n L w m := by
  obtain ⟨helU, hηα₀, hclη, hαβ, hηβ, hβα₀, hb2new⟩ := H.pre G hA hmM hη
  have hclα₀ := H.low.closed_α₀ H.base.closed H.base.exαL (le_refl (j + 1))
  have hBφ := H.base.swap_level G (base_subset_TV (pb (j + 1))) H.hα hηα₀ H.clα hclη hclα₀
  have hK₁ := kempeClosed_compl_of_colClosed H.clα hclη
  unfold stepCol
  set U := TV (L m) y (pb (j + 1)) with hU
  set φ := kempeSwap ends c α η {u | u ∉ U} with hφdef
  have hAφ : AgreeAt ends s c φ U := agreeAt_kempeSwap_of_disjoint hK₁ (fun v hv h => h hv)
  have hb2U : y t₂ ∈ U := mem_TV_self (by have := H.t₂lo; omega) H.t₂hi
  have hE₂φ : IsExit ends s φ η β U x₂ g₂ m₂ := H.e₂.swap_compl hK₁ H.clα hαβ hηβ
  have hηφ : Misses ends s φ (x₂ 0) η := by
    rw [H.x₂0]; exact (hAφ.misses_iff hb2U η).mp hη
  have hK₂ := hE₂φ.path.kempeClosed hBφ.proper hE₂φ.one_le (Or.inl hηφ) hE₂φ.last
  have hP2U : ∀ v ∈ U, v ∈ pathSet x₂ m₂ → v = y t₂ := by
    rintro v hv ⟨l, hl, rfl⟩
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · exact H.x₂0
    · exact absurd hv (H.e₂.out l hpos hl)
  have hLU : L m ⊆ U := base_subset_TV _
  have hb2L : y t₂ ∉ L m := fun h => hb2new (base_subset_TV _ h)
  refine hBφ.kempe_out G hK₂ (fun v hv hC => hb2L ((hP2U v (hLU hv) hC) ▸ hv)) ?_
  intro y' h M' hE
  by_cases hηδ : η = δ n
  · -- the ears of the stage stay in `U`, where `φ` and `σ` agree
    have hsame : ∀ g ∈ s, IsBoundary ends U g → φ g = c g :=
      fun g hg hb => kempeSwap_eq_of_ne (H.clα g hg hb) (hclη g hg hb)
    have hclφα₀ : ∀ g ∈ s, IsBoundary ends U g → φ g ≠ α₀ :=
      fun g hg hb hcg => hclα₀ g hg hb ((hsame g hg hb).symm.trans hcg)
    have hclφδ : ∀ g ∈ s, IsBoundary ends U g → φ g ≠ δ n :=
      fun g hg hb hcg => hclη g hg hb (((hsame g hg hb).symm.trans hcg).trans hηδ.symm)
    have hKU : KempeClosed ends s φ α₀ (δ n) {v | v ∈ U} :=
      kempeClosed_of_colClosed hclφα₀ hclφδ
    have hstU : stage ends s φ e α₀ δ n ⊆ U := hBφ.stage_sub.trans hLU
    have hears : EarsIn ends s φ α₀ (δ n) (stage ends s φ e α₀ δ n) U := by
      intro x g M'' hP _ h0 _ _ l hl
      exact (hP.mem_iff_of_closed hKU l hl).mpr (hstU h0)
    have hAgT : AgreeAt ends s φ (kempeSwap ends φ η β (pathSet x₂ m₂))
        (stage ends s φ e α₀ δ n) :=
      agreeAt_kempeSwap_of_disjoint hK₂
        (fun v hv hC => hb2L ((hP2U v (hstU hv) hC) ▸ hBφ.stage_sub hv))
    have hAgZ : AgreeCols ends s φ (kempeSwap ends φ η β (pathSet x₂ m₂)) U α₀ (δ n) := by
      intro i hi h1 h2 _
      by_contra hne'
      obtain ⟨hcol, -, hC1⟩ := kempeSwap_ne_cases (fun h => hne' h.symm)
      have hC2 := (hK₂ i hi hcol).mp hC1
      exact G.hloop i ((hP2U _ h1 hC1).trans (hP2U _ h2 hC2).symm)
    have hclT : Closed ends s φ (stage ends s φ e α₀ δ n) := stage_closed n
    exact exitStart_of_earsIn hBφ.proper G.hloop (hBφ.proper.kempeSwap hK₂) hclT
      (hAgT.closed_iff.mp hclT) hBφ.exα hBφ.ne hAgT hAgZ hears y' h M' hE
  · exact ⟨y', h, M', hE.of_sameOn (sameOn_kempeSwap _ (Ne.symm hηα₀) (Ne.symm hβα₀)
      (Ne.symm hηδ) (Ne.symm hβδ)).symm, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **Case II** (`β = δ n`): if the `γ`/`δ n`-chain of the later start under
`c / (G − U, α, γ)` avoids the stage, the colouring of the descent step is a base colouring
(Jing's (9), by claim (7)). -/
theorem base_caseII (G : GSCtx ends s e k n) {M : ℕ} (hA : StmtA ends s e k n M j)
    (hmM : m ≤ M)
    (H : CEH ends s e n c α₀ γ δ L w m y f pb Γ j α (δ n) x₁ x₂ g₁ g₂ m₁ m₂ t₂)
    (hη : Misses ends s c (y t₂) η)
    (hav : ∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
      (kempeSwap ends c α γ {u | u ∉ TV (L m) y (pb (j + 1))}) γ (δ n)).Reachable (x₂ 0) t) :
    Base ends s (stepCol ends c (TV (L m) y (pb (j + 1))) α (δ n) η x₂ m₂) e α₀ γ δ n L w m := by
  obtain ⟨helU, hηα₀, hclη, hαβ, hηβ, hβα₀, hb2new⟩ := H.pre G hA hmM hη
  have hclγ := H.low.closed_γ H.base.closed H.base.exγL (le_refl (j + 1))
  have hK₁ := kempeClosed_compl_of_colClosed H.clα hclη
  obtain ⟨z₀, hz₀, hz₀α⟩ := H.base.exα
  have hLU : L m ⊆ TV (L m) y (pb (j + 1)) := base_subset_TV _
  have hb2L : y t₂ ∉ L m := fun h => hb2new (base_subset_TV _ h)
  have hx₂0T : x₂ 0 ∉ stage ends s c e α₀ δ n := by
    rw [H.x₂0]; exact fun h => hb2L (H.base.stage_sub h)
  have hEx := fun (y' : ℕ → V) (h : ℕ → ι) (M' : ℕ) hY =>
    claim7_set G.hloop G.hdeg G.hno G.he G.hNB (fun i hi => G.exitUniq hi) H.base.proper
      H.base.adm hz₀ hz₀α H.base.ne helU (H.base.stage_sub.trans hLU)
      (fun x hx => H.base.delta_not_missing x (H.base.stage_sub hx)) (Ne.symm H.hα) H.e₂ hx₂0T
      H.base.gmiss H.base.gne hav (by rw [H.x₂0]; exact hη) H.clα hclη hclγ
      (y := y') (h := h) (M' := M') hY
  unfold stepCol
  set U := TV (L m) y (pb (j + 1)) with hU
  set φ := kempeSwap ends c α η {u | u ∉ U} with hφdef
  have hφ : ProperOn ends s φ := H.base.proper.kempeSwap hK₁
  have hAφ : AgreeAt ends s c φ U := agreeAt_kempeSwap_of_disjoint hK₁ (fun v hv h => h hv)
  have hb2U : y t₂ ∈ U := mem_TV_self (by have := H.t₂lo; omega) H.t₂hi
  have hE₂φ : IsExit ends s φ η (δ n) U x₂ g₂ m₂ := H.e₂.swap_compl hK₁ H.clα hαβ hηβ
  have hηφ : Misses ends s φ (x₂ 0) η := by
    rw [H.x₂0]; exact (hAφ.misses_iff hb2U η).mp hη
  have hK₂ := hE₂φ.path.kempeClosed hφ hE₂φ.one_le (Or.inl hηφ) hE₂φ.last
  have hP2U : ∀ v ∈ U, v ∈ pathSet x₂ m₂ → v = y t₂ := by
    rintro v hv ⟨l, hl, rfl⟩
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · exact H.x₂0
    · exact absurd hv (H.e₂.out l hpos hl)
  have hAσ : AgreeAt ends s φ (kempeSwap ends φ η (δ n) (pathSet x₂ m₂)) (L m) :=
    agreeAt_kempeSwap_of_disjoint hK₂ (fun v hv hC => hb2L ((hP2U v (hLU hv) hC) ▸ hv))
  have hAg : AgreeAt ends s c (kempeSwap ends φ η (δ n) (pathSet x₂ m₂)) (L m) :=
    hAφ.trans hAσ (L m) hLU subset_rfl
  exact H.base.of_wAgree G (hφ.kempeSwap hK₂) (hAg.wAgree Set.univ)
    (fun _ _ _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _) hEx

set_option maxHeartbeats 2000000 in
/-- **The descent step on counterexamples**: if the colouring `σ` of the step is a base
colouring, there is a counterexample under `σ` for the colours `β`, `η` with smaller total
length; a vertex missing `δ n` before the later start is kept, and so is the later start itself
when `β = δ n`. -/
theorem ceh_step (G : GSCtx ends s e k n) {M : ℕ} (hA : StmtA ends s e k n M j) (hmM : m ≤ M)
    (H : CEH ends s e n c α₀ γ δ L w m y f pb Γ j α β x₁ x₂ g₁ g₂ m₁ m₂ t₂)
    (hη : Misses ends s c (y t₂) η)
    (hσ : Base ends s (stepCol ends c (TV (L m) y (pb (j + 1))) α β η x₂ m₂) e α₀ γ δ n L w
      m) :
    ∃ (y' : ℕ → V) (f' : ℕ → ι) (pb' : ℕ → ℕ) (x₁' x₂' : ℕ → V) (g₁' g₂' : ℕ → ι)
      (M₁ M₂ t' : ℕ),
      CEH ends s e n (stepCol ends c (TV (L m) y (pb (j + 1))) α β η x₂ m₂) α₀ γ δ L w m y' f'
        pb' Γ j β η x₁' x₂' g₁' g₂' M₁ M₂ t' ∧ M₁ + M₂ < m₁ + m₂ ∧
      (((∃ v ∈ TV (L m) y (t₂ - 1), Misses ends s c v (δ n)) ∨ β = δ n) →
        ∃ v ∈ TV (L m) y' (t' - 1),
          Misses ends s (stepCol ends c (TV (L m) y (pb (j + 1))) α β η x₂ m₂) v (δ n)) := by
  obtain ⟨-, y', f', P', y₁, y₂, h₁, h₂, M₁, M₂, hy'y, hP', hLow', hF', hmissT, hσβ, hβα₀,
    hclβ', hL₁, hL₂, hne', hlen, ⟨t, htt, htP, hy₁t⟩, hy₂⟩ :=
    hier_step G hA hmM H.base H.low H.first H.clα H.e₁ H.e₂ H.ne H.t₂lo H.t₂hi H.x₂0 H.x₁0 hη
      (σ := stepCol ends c (TV (L m) y (pb (j + 1))) α β η x₂ m₂) rfl hσ
  have ht₂ := H.t₂lo
  set σ := stepCol ends c (TV (L m) y (pb (j + 1))) α β η x₂ m₂ with hσdef
  have hpj : (fun i => if i = j + 1 then P' else pb i) j = pb j := if_neg (by omega)
  have hpj1 : (fun i => if i = j + 1 then P' else pb i) (j + 1) = P' := if_pos rfl
  generalize (fun i => if i = j + 1 then P' else pb i) = pb' at hLow' hpj hpj1
  have hTV' : ∀ i ≤ t₂, TV (L m) y' i = TV (L m) y i := fun i hi =>
    TV_congr fun l _ h2 => hy'y l (by omega)
  -- the position of the start of the second new exit
  obtain ⟨t', ht't, ht'P, hy₂t⟩ : ∃ t', t₂ ≤ t' ∧ t' ≤ P' ∧ y₂ 0 = y' t' := by
    rcases mem_TV.mp hL₂.start with h | ⟨t', h1, h2, h3⟩
    · exact absurd (base_subset_TV _ h) hy₂
    · refine ⟨t', ?_, h2, h3.symm⟩
      by_contra hlt
      push Not at hlt
      apply hy₂
      rw [← h3, hy'y t' (by omega)]
      exact mem_TV_self h1 (by omega)
  have htt' : t ≠ t' := by
    intro heq
    exact hne' (hL₁.end_eq_of_start_eq hσ.proper hclβ' hL₂ (by rw [hy₁t, hy₂t, heq]))
  have hb2' : y t₂ ∈ TV (L m) y' P' := by
    rw [← hy'y t₂ le_rfl]; exact mem_TV_self (by omega) (by omega)
  have hQ : ((∃ v ∈ TV (L m) y (t₂ - 1), Misses ends s c v (δ n)) ∨ β = δ n) → ∀ t'',
      t₂ < t'' → ∃ v ∈ TV (L m) y' (t'' - 1), Misses ends s σ v (δ n) := by
    rintro (⟨v, hv, hm⟩ | hβ) t'' ht''
    · refine ⟨v, TV_mono (show t₂ - 1 ≤ t'' - 1 by omega) ?_, (hmissT v hv _).mpr hm⟩
      rw [hTV' (t₂ - 1) (by omega)]; exact hv
    · refine ⟨y t₂, ?_, hβ ▸ hσβ⟩
      rw [← hy'y t₂ le_rfl]; exact mem_TV_self (by omega) (by omega)
  rcases lt_or_gt_of_ne htt' with hlt | hgt
  · -- the second new exit starts later
    refine ⟨y', f', pb', y₁, y₂, h₁, h₂, M₁, M₂, t', ⟨hσ, hLow', by rw [hpj1]; exact hF',
      hβα₀, ⟨y t₂, by rw [hpj1]; exact hb2', hσβ⟩, by rw [hpj1]; exact hclβ',
      by rw [hpj1]; exact hL₁, by rw [hpj1]; exact hL₂, hne', by rw [hpj]; omega,
      by rw [hpj1]; exact ht'P, hy₂t, ?_⟩, hlen, fun h => hQ h t' (by omega)⟩
    rw [hy₁t]; exact mem_TV_self (by omega) (by omega)
  · -- the first new exit starts later
    refine ⟨y', f', pb', y₂, y₁, h₂, h₁, M₂, M₁, t, ⟨hσ, hLow', by rw [hpj1]; exact hF',
      hβα₀, ⟨y t₂, by rw [hpj1]; exact hb2', hσβ⟩, by rw [hpj1]; exact hclβ',
      by rw [hpj1]; exact hL₂, by rw [hpj1]; exact hL₁, hne'.symm, by rw [hpj]; omega,
      by rw [hpj1]; exact htP, hy₁t, ?_⟩, by omega, fun h => hQ h t (by omega)⟩
    rw [hy₂t]; exact mem_TV_self (by omega) (by omega)

end GoldbergSeymour

-- Source module GoldbergSeymour.HierExitB
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Exit uniqueness for the levels of a hierarchy (Jing's Claim 5.3 (b))

`stmtI_succ`: Statement A for hierarchies with `j` levels and exit uniqueness for `U_j` give exit
uniqueness for `U_{j+1}`. `stmtI_zero`: exit uniqueness for `U_0 = L m` is Lemma 4.1 for levels
(`levelExitUniq`).

The proof follows Jing. Under `κ = c / (G − U, α, γ)` (`γ` the reserved colour) the exits of
`U = U_{j+1}` are `γ`/`β`-exits, and `W = U_j` has at most one `γ`/`β`-exit end (`CEH.kappa`):
hence two exits of `U` do not both start in `W`, which orders the starts (`ceh_of_exits`), and
at most one exit of `U` lies on a chain meeting `W` (a "bad" exit). `noCEH_Q0`: no counterexample
with a vertex missing `δ n` before the later start (Case I descends; in Case II `δ n` is missing
in `W`, so `W` has no exits at all, claim (7) applies and the tree up to the later start is not
elementary). `noCE_hier`: no counterexample (Case I descends; Case II reaches `noCEH_Q0`, after
replacing a bad later exit by a third exit).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {j : ℕ} {α β : Fin k}

set_option maxHeartbeats 1000000 in
/-- **The interchange `κ = c / (G − U, α, γ)`**: the previous level `W` has at most one
`γ`/`β`-exit end under `κ`; an exit of `U` whose chain under `κ` meets `W` gives an exit of `W`
with the same end; and `W` has no exit at all if `β` is missing in `U` (and not at the first end
of `e`), provided `U` has an `α`/`β`-exit. -/
theorem kappa_facts (G : GSCtx ends s e k n) {M : ℕ} (hI : StmtI ends s e k n M j)
    (hA : StmtA ends s e k n M j) (hmM : m ≤ M) (hB : Base ends s c e α₀ γ δ n L w m)
    (hLow : IsLow ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ (j + 1))
    (hF : FirstE c (δ n) (w m) y f (pb (j + 1))) (hαα₀ : α ≠ α₀)
    (hclα : ∀ g ∈ s, IsBoundary ends (TV (L m) y (pb (j + 1))) g → c g ≠ α)
    {x₀ : ℕ → V} {g₀ : ℕ → ι} {M₀ : ℕ}
    (hE₀ : IsExit ends s c α β (TV (L m) y (pb (j + 1))) x₀ g₀ M₀) :
    (∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ),
      IsExit ends s (kempeSwap ends c α γ {u | u ∉ TV (L m) y (pb (j + 1))}) γ β
        (TV (L m) y (pb j)) x₁ g₁ m₁ →
      IsExit ends s (kempeSwap ends c α γ {u | u ∉ TV (L m) y (pb (j + 1))}) γ β
        (TV (L m) y (pb j)) x₂ g₂ m₂ → x₁ m₁ = x₂ m₂) ∧
    (∀ (x : ℕ → V) (g : ℕ → ι) (M' : ℕ),
      IsExit ends s c α β (TV (L m) y (pb (j + 1))) x g M' →
      (∃ t ∈ TV (L m) y (pb j), (kempeGraph ends s
        (kempeSwap ends c α γ {u | u ∉ TV (L m) y (pb (j + 1))}) γ β).Reachable (x 0) t) →
      ∃ (x' : ℕ → V) (g' : ℕ → ι) (m' : ℕ),
        IsExit ends s (kempeSwap ends c α γ {u | u ∉ TV (L m) y (pb (j + 1))}) γ β
          (TV (L m) y (pb j)) x' g' m' ∧ x' m' = x M') ∧
    ((∃ v ∈ TV (L m) y (pb (j + 1)), Misses ends s c v β) →
      ¬ Misses ends s c (ends e).1 β → ∀ (x' : ℕ → V) (g' : ℕ → ι) (m' : ℕ),
        ¬ IsExit ends s (kempeSwap ends c α γ {u | u ∉ TV (L m) y (pb (j + 1))}) γ β
          (TV (L m) y (pb j)) x' g' m') := by
  have hlvl := hLow.lvl j (Nat.lt_succ_self j)
  have hlt := hLow.lt j (Nat.lt_succ_self j)
  have hWU : TV (L m) y (pb j) ⊆ TV (L m) y (pb (j + 1)) := TV_mono hlt.le
  have hclγ := hLow.closed_γ hB.closed hB.exγL (le_refl (j + 1))
  have hclα₀ := hLow.closed_α₀ hB.closed hB.exαL (le_refl (j + 1))
  have hK := kempeClosed_compl_of_colClosed hclα hclγ
  have hBκ := hB.swap_level G (base_subset_TV (pb (j + 1))) hαα₀ hB.gne hclα hclγ hclα₀
  have hLowκ := (hLow.swap_level hclα hclγ).mono (Nat.le_succ j)
  have helU : Elementary ends s c (TV (L m) y (pb (j + 1))) :=
    hA c α₀ γ δ L w m y f pb Γ (pb (j + 1)) hmM hB hLow.isHier hF
  -- colours
  have hfirst₀ : c (g₀ 1) = β := hE₀.first_colour_of hclα
  have hJ₀ := hE₀.path.joins 1 le_rfl hE₀.one_le
  simp only [Nat.sub_self] at hJ₀
  have hbd₀ : IsBoundary ends (TV (L m) y (pb (j + 1))) (g₀ 1) :=
    hJ₀.symm.isBoundary hE₀.start (hE₀.out 1 le_rfl hE₀.one_le)
  have hg₀1 := hE₀.path.mem 1 le_rfl hE₀.one_le
  have hαβ : α ≠ β := fun h => hclα _ hg₀1 hbd₀ (hfirst₀.trans h.symm)
  have hγβ : γ ≠ β := fun h => hclγ _ hg₀1 hbd₀ (hfirst₀.trans h.symm)
  set U := TV (L m) y (pb (j + 1)) with hU
  set W := TV (L m) y (pb j) with hW
  set κ := kempeSwap ends c α γ {u | u ∉ U} with hκdef
  have hAκ : AgreeAt ends s c κ U := agreeAt_kempeSwap_of_disjoint hK (fun v hv h => h hv)
  have hFκ : FirstE κ (δ n) (w m) y f (pb j) := fun h1 => by
    obtain ⟨a, b⟩ := hF (by omega)
    have h2 : κ (f 1) = c (f 1) :=
      kempeSwap_of_first_notMem (fun h => h (hLow.ends_mem le_rfl (by omega)).1)
    exact ⟨a, h2.trans b⟩
  have hxeW : (ends e).1 ∈ W :=
    base_subset_TV _ (hB.stage_sub (endsSet_subset_stage n (by simp [endsSet])))
  have huniq : ∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ),
      IsExit ends s κ γ β W x₁ g₁ m₁ → IsExit ends s κ γ β W x₂ g₂ m₂ → x₁ m₁ = x₂ m₂ :=
    hI κ α₀ γ δ L w m y f pb Γ hmM hBκ hLowκ hFκ γ β hB.gne ⟨_, hxeW, hBκ.gmiss⟩
      (hLowκ.closed_γ hBκ.closed hBκ.exγL le_rfl)
  refine ⟨huniq, ?_, ?_⟩
  · rintro x g M' hE ⟨t, ht, hr⟩
    have hEκ : IsExit ends s κ γ β U x g M' := hE.swap_compl hK hclα hαβ hγβ
    exact exists_exit_of_reachable ((hEκ.path.reachable M' le_rfl).symm.trans hr) ht
      (fun h => hEκ.out M' hEκ.one_le le_rfl (hWU h)) hEκ.last
  · rintro ⟨v, hv, hvβ⟩ hxeβ x' g' m' hE'
    -- `β` is not closed for `U`, hence reserved, hence missing in `W`
    have hG : GamOf ends s c ((range (n + 1)).image δ) (Γ j) U β := by
      have h1 := hLow.closed j (Nat.lt_succ_self j) (g₀ 1) hg₀1 hbd₀
        ⟨v, hv, by rw [hfirst₀]; exact hvβ⟩
      rwa [hfirst₀] at h1
    obtain ⟨-, -, v', hv', hm'⟩ := hlvl.gamOf (hG.mono hWU)
    have helW : Elementary ends s κ W := fun a ha b hb hab d h1 h2 =>
      helU a (hWU ha) b (hWU hb) hab d ((hAκ.misses_iff (hWU ha) d).mpr h1)
        ((hAκ.misses_iff (hWU hb) d).mpr h2)
    exact no_exit_of_both_missing hBκ.proper G.hloop helW hγβ hxeW hv' hBκ.gmiss
      ((hAκ.misses_iff (hWU hv') β).mp hm')
      (fun h => hxeβ ((hAκ.misses_iff (hWU hxeW) β).mpr h)) huniq hE'

/-- **Ordering the starts**: two exits of `U_{j+1}` with different ends form a counterexample
`CEH`, after possibly exchanging them. -/
theorem ceh_of_exits (G : GSCtx ends s e k n) {M : ℕ} (hI : StmtI ends s e k n M j)
    (hA : StmtA ends s e k n M j) (hmM : m ≤ M) (hB : Base ends s c e α₀ γ δ n L w m)
    (hLow : IsLow ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ (j + 1))
    (hF : FirstE c (δ n) (w m) y f (pb (j + 1))) (hαα₀ : α ≠ α₀)
    (hmα : ∃ z ∈ TV (L m) y (pb (j + 1)), Misses ends s c z α)
    (hclα : ∀ g ∈ s, IsBoundary ends (TV (L m) y (pb (j + 1))) g → c g ≠ α)
    {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ}
    (hE₁ : IsExit ends s c α β (TV (L m) y (pb (j + 1))) x₁ g₁ m₁)
    (hE₂ : IsExit ends s c α β (TV (L m) y (pb (j + 1))) x₂ g₂ m₂) (hne : x₁ m₁ ≠ x₂ m₂) :
    ∃ (x₁' x₂' : ℕ → V) (g₁' g₂' : ℕ → ι) (m₁' m₂' t₂ : ℕ),
      CEH ends s e n c α₀ γ δ L w m y f pb Γ j α β x₁' x₂' g₁' g₂' m₁' m₂' t₂ := by
  obtain ⟨huniq, hbad, -⟩ := kappa_facts G hI hA hmM hB hLow hF hαα₀ hclα hE₁
  have hlt := hLow.lt j (Nat.lt_succ_self j)
  have hne0 : x₁ 0 ≠ x₂ 0 := fun h => hne (hE₁.end_eq_of_start_eq hB.proper hclα hE₂ h)
  -- not both starts in `W`
  have hnotW : x₁ 0 ∈ TV (L m) y (pb j) → x₂ 0 ∈ TV (L m) y (pb j) → False := by
    intro h1 h2
    obtain ⟨x₁', g₁', m₁', hE₁', he₁⟩ := hbad x₁ g₁ m₁ hE₁ ⟨_, h1, SimpleGraph.Reachable.refl _⟩
    obtain ⟨x₂', g₂', m₂', hE₂', he₂⟩ := hbad x₂ g₂ m₂ hE₂ ⟨_, h2, SimpleGraph.Reachable.refl _⟩
    exact hne (he₁.symm.trans ((huniq _ _ _ _ _ _ hE₁' hE₂').trans he₂))
  have pos : ∀ v ∈ TV (L m) y (pb (j + 1)), v ∈ TV (L m) y (pb j) ∨
      ∃ t, pb j < t ∧ t ≤ pb (j + 1) ∧ v = y t := by
    intro v hv
    rcases mem_TV.mp hv with h | ⟨t, h1, h2, h3⟩
    · exact Or.inl (base_subset_TV _ h)
    · by_cases ht : t ≤ pb j
      · exact Or.inl (h3 ▸ mem_TV_self h1 ht)
      · exact Or.inr ⟨t, by omega, h2, h3.symm⟩
  rcases pos _ hE₁.start with h1 | ⟨t₁, h1a, h1b, h1c⟩ <;>
    rcases pos _ hE₂.start with h2 | ⟨t₂, h2a, h2b, h2c⟩
  · exact (hnotW h1 h2).elim
  · exact ⟨x₁, x₂, g₁, g₂, m₁, m₂, t₂, hB, hLow, hF, hαα₀, hmα, hclα, hE₁, hE₂, hne, h2a, h2b,
      h2c, TV_mono (by omega) h1⟩
  · exact ⟨x₂, x₁, g₂, g₁, m₂, m₁, t₁, hB, hLow, hF, hαα₀, hmα, hclα, hE₂, hE₁, hne.symm, h1a,
      h1b, h1c, TV_mono (by omega) h2⟩
  · rcases lt_trichotomy t₁ t₂ with hlt' | heq | hgt
    · exact ⟨x₁, x₂, g₁, g₂, m₁, m₂, t₂, hB, hLow, hF, hαα₀, hmα, hclα, hE₁, hE₂, hne, h2a,
        h2b, h2c, h1c ▸ mem_TV_self (by omega) (by omega)⟩
    · exact (hne0 (h1c.trans (heq ▸ h2c.symm))).elim
    · exact ⟨x₂, x₁, g₂, g₁, m₂, m₁, t₁, hB, hLow, hF, hαα₀, hmα, hclα, hE₂, hE₁, hne.symm,
        h1a, h1b, h1c, h2c ▸ mem_TV_self (by omega) (by omega)⟩

variable {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ t₂ : ℕ}

set_option maxHeartbeats 1000000 in
/-- **No counterexample with a vertex missing `δ n` before the later start.** -/
theorem noCEH_Q0 (G : GSCtx ends s e k n) {M : ℕ} (hI : StmtI ends s e k n M j)
    (hA : StmtA ends s e k n M j) :
    ∀ (N : ℕ) (c : ι → Fin k) (α₀ γ : Fin k) (δ : ℕ → Fin k) (L : ℕ → Finset V) (w : ℕ → V)
      (m : ℕ) (y : ℕ → V) (f : ℕ → ι) (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k))
      (α β : Fin k) (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ t₂ : ℕ), m ≤ M →
      CEH ends s e n c α₀ γ δ L w m y f pb Γ j α β x₁ x₂ g₁ g₂ m₁ m₂ t₂ → m₁ + m₂ ≤ N →
      (∃ v ∈ TV (L m) y (t₂ - 1), Misses ends s c v (δ n)) → False := by
  intro N
  induction N with
  | zero =>
    intro c α₀ γ δ L w m y f pb Γ α β x₁ x₂ g₁ g₂ m₁ m₂ t₂ _ H hN _
    have := H.e₁.one_le
    omega
  | succ N ih =>
    intro c α₀ γ δ L w m y f pb Γ α β x₁ x₂ g₁ g₂ m₁ m₂ t₂ hmM H hN hQ
    obtain ⟨η, hη⟩ := exists_misses G.hdeg s c (y t₂)
    by_cases hβ : β = δ n
    · subst hβ
      obtain ⟨v, hv, hvδ⟩ := hQ
      obtain ⟨-, hbad, hnoexit⟩ :=
        kappa_facts G hI hA hmM H.base H.low H.first H.hα H.clα H.e₂
      have hT2U : TV (L m) y (t₂ - 1) ⊆ TV (L m) y (pb (j + 1)) :=
        TV_mono (by have := H.t₂hi; omega)
      have hxeL : (ends e).1 ∈ L m :=
        H.base.stage_sub (endsSet_subset_stage n (by simp [endsSet]))
      have hno := hnoexit ⟨v, hT2U hv, hvδ⟩ (H.base.delta_not_missing _ hxeL)
      have hav : ∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
          (kempeSwap ends c α γ {u | u ∉ TV (L m) y (pb (j + 1))}) γ (δ n)).Reachable
          (x₂ 0) t := by
        intro t ht hr
        obtain ⟨x', g', m', hE', -⟩ :=
          hbad x₂ g₂ m₂ H.e₂ ⟨t, base_subset_TV _ (H.base.stage_sub ht), hr⟩
        exact hno x' g' m' hE'
      have hσ := base_caseII G hA hmM H hη hav
      exact (hier_step G hA hmM H.base H.low H.first H.clα H.e₁ H.e₂ H.ne H.t₂lo H.t₂hi H.x₂0
        H.x₁0 hη (σ := stepCol ends c (TV (L m) y (pb (j + 1))) α (δ n) η x₂ m₂) rfl hσ).1
        v hv hvδ
    · have hσ := base_caseI G hA hmM H hη hβ
      obtain ⟨y', f', pb', x₁', x₂', g₁', g₂', M₁, M₂, t', H', hlen, hQ'⟩ :=
        ceh_step G hA hmM H hη hσ
      exact ih _ α₀ γ δ L w m y' f' pb' Γ β η x₁' x₂' g₁' g₂' M₁ M₂ t' hmM H' (by omega)
        (hQ' (Or.inl hQ))

/-- **Case II with a good later exit**: contradiction with `noCEH_Q0`. -/
theorem caseII_good (G : GSCtx ends s e k n) {M : ℕ} (hI : StmtI ends s e k n M j)
    (hA : StmtA ends s e k n M j) (hmM : m ≤ M)
    (H : CEH ends s e n c α₀ γ δ L w m y f pb Γ j α (δ n) x₁ x₂ g₁ g₂ m₁ m₂ t₂)
    (hav : ∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
      (kempeSwap ends c α γ {u | u ∉ TV (L m) y (pb (j + 1))}) γ (δ n)).Reachable (x₂ 0) t) :
    False := by
  obtain ⟨η, hη⟩ := exists_misses G.hdeg s c (y t₂)
  have hσ := base_caseII G hA hmM H hη hav
  obtain ⟨y', f', pb', x₁', x₂', g₁', g₂', M₁, M₂, t', H', -, hQ'⟩ :=
    ceh_step G hA hmM H hη hσ
  exact noCEH_Q0 G hI hA _ _ α₀ γ δ L w m y' f' pb' Γ (δ n) η x₁' x₂' g₁' g₂' M₁ M₂ t' hmM H'
    le_rfl (hQ' (Or.inr rfl))

set_option maxHeartbeats 2000000 in
/-- **No counterexample to exit uniqueness at level `j + 1`.** -/
theorem noCE_hier (G : GSCtx ends s e k n) {M : ℕ} (hI : StmtI ends s e k n M j)
    (hA : StmtA ends s e k n M j) :
    ∀ (N : ℕ) (c : ι → Fin k) (α₀ γ : Fin k) (δ : ℕ → Fin k) (L : ℕ → Finset V) (w : ℕ → V)
      (m : ℕ) (y : ℕ → V) (f : ℕ → ι) (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k))
      (α β : Fin k) (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ t₂ : ℕ), m ≤ M →
      CEH ends s e n c α₀ γ δ L w m y f pb Γ j α β x₁ x₂ g₁ g₂ m₁ m₂ t₂ → m₁ + m₂ ≤ N →
      False := by
  intro N
  induction N with
  | zero =>
    intro c α₀ γ δ L w m y f pb Γ α β x₁ x₂ g₁ g₂ m₁ m₂ t₂ _ H hN
    have := H.e₁.one_le
    omega
  | succ N ih =>
    intro c α₀ γ δ L w m y f pb Γ α β x₁ x₂ g₁ g₂ m₁ m₂ t₂ hmM H hN
    by_cases hβ : β = δ n
    · subst hβ
      obtain ⟨huniq, hbad, hnoexit⟩ :=
        kappa_facts G hI hA hmM H.base H.low H.first H.hα H.clα H.e₂
      have hstW : stage ends s c e α₀ δ n ⊆ TV (L m) y (pb j) :=
        H.base.stage_sub.trans (base_subset_TV _)
      by_cases hb₂ : ∃ t ∈ TV (L m) y (pb j), (kempeGraph ends s
          (kempeSwap ends c α γ {u | u ∉ TV (L m) y (pb (j + 1))}) γ (δ n)).Reachable (x₂ 0) t
      · -- the later exit is bad: replace it by a third exit
        obtain ⟨x₂', g₂', m₂', hE₂', he₂⟩ := hbad x₂ g₂ m₂ H.e₂ hb₂
        have hgood : ∀ (x : ℕ → V) (g : ℕ → ι) (M' : ℕ),
            IsExit ends s c α (δ n) (TV (L m) y (pb (j + 1))) x g M' → x M' ≠ x₂ m₂ →
            ∀ t ∈ TV (L m) y (pb j), ¬ (kempeGraph ends s
              (kempeSwap ends c α γ {u | u ∉ TV (L m) y (pb (j + 1))}) γ (δ n)).Reachable
              (x 0) t := by
          intro x g M' hE hxne t ht hr
          obtain ⟨x', g', m', hE', he'⟩ := hbad x g M' hE ⟨t, ht, hr⟩
          exact hxne (he'.symm.trans ((huniq _ _ _ _ _ _ hE' hE₂').trans he₂))
        have hxeL : (ends e).1 ∈ L m :=
          H.base.stage_sub (endsSet_subset_stage n (by simp [endsSet]))
        have hβU : ∀ v ∈ TV (L m) y (pb (j + 1)), ¬ Misses ends s c v (δ n) := fun v hv hvδ =>
          hnoexit ⟨v, hv, hvδ⟩ (H.base.delta_not_missing _ hxeL) x₂' g₂' m₂' hE₂'
        have helU : Elementary ends s c (TV (L m) y (pb (j + 1))) :=
          hA c α₀ γ δ L w m y f pb Γ (pb (j + 1)) hmM H.base H.low.isHier H.first
        obtain ⟨z, hz, hzα⟩ := H.mα
        obtain ⟨x₃, g₃, m₃, hE₃, h31, h32⟩ :=
          exists_third_exit_of H.base.proper G.hloop helU hz hzα hβU H.e₁ H.e₂ H.ne
        have hg₁ := hgood x₁ g₁ m₁ H.e₁ H.ne
        have hg₃ := hgood x₃ g₃ m₃ hE₃ h32
        have h1W : x₁ 0 ∉ TV (L m) y (pb j) := fun h =>
          hg₁ _ h (SimpleGraph.Reachable.refl _)
        have h3W : x₃ 0 ∉ TV (L m) y (pb j) := fun h =>
          hg₃ _ h (SimpleGraph.Reachable.refl _)
        have hne0 : x₁ 0 ≠ x₃ 0 := fun h =>
          h31 (hE₃.end_eq_of_start_eq H.base.proper H.clα H.e₁ h.symm)
        have pos : ∀ v ∈ TV (L m) y (pb (j + 1)), v ∉ TV (L m) y (pb j) →
            ∃ t, pb j < t ∧ t ≤ pb (j + 1) ∧ v = y t := by
          intro v hv hvW
          rcases mem_TV.mp hv with h | ⟨t, h1, h2, h3⟩
          · exact absurd (base_subset_TV _ h) hvW
          · refine ⟨t, ?_, h2, h3.symm⟩
            by_contra ht
            push Not at ht
            exact hvW (h3 ▸ mem_TV_self h1 ht)
        obtain ⟨t₁, h1a, h1b, h1c⟩ := pos _ H.e₁.start h1W
        obtain ⟨t₃, h3a, h3b, h3c⟩ := pos _ hE₃.start h3W
        rcases lt_trichotomy t₁ t₃ with hlt | heq | hgt
        · exact caseII_good G hI hA hmM
            (⟨H.base, H.low, H.first, H.hα, ⟨z, hz, hzα⟩, H.clα, H.e₁, hE₃, h31.symm, h3a, h3b,
              h3c, h1c ▸ mem_TV_self (by omega) (by omega)⟩ :
              CEH ends s e n c α₀ γ δ L w m y f pb Γ j α (δ n) x₁ x₃ g₁ g₃ m₁ m₃ t₃)
            (fun t ht => hg₃ t (hstW ht))
        · exact (hne0 (h1c.trans (heq ▸ h3c.symm))).elim
        · exact caseII_good G hI hA hmM
            (⟨H.base, H.low, H.first, H.hα, ⟨z, hz, hzα⟩, H.clα, hE₃, H.e₁, h31, h1a, h1b,
              h1c, h3c ▸ mem_TV_self (by omega) (by omega)⟩ :
              CEH ends s e n c α₀ γ δ L w m y f pb Γ j α (δ n) x₃ x₁ g₃ g₁ m₃ m₁ t₁)
            (fun t ht => hg₁ t (hstW ht))
      · -- the later exit is good
        exact caseII_good G hI hA hmM H (fun t ht hr => hb₂ ⟨t, hstW ht, hr⟩)
    · obtain ⟨η, hη⟩ := exists_misses G.hdeg s c (y t₂)
      have hσ := base_caseI G hA hmM H hη hβ
      obtain ⟨y', f', pb', x₁', x₂', g₁', g₂', M₁, M₂, t', H', hlen, -⟩ :=
        ceh_step G hA hmM H hη hσ
      exact ih _ α₀ γ δ L w m y' f' pb' Γ β η x₁' x₂' g₁' g₂' M₁ M₂ t' hmM H' (by omega)

/-- **Jing's Claim 5.3 (b), induction step**: exit uniqueness for `U_{j+1}`. -/
theorem stmtI_succ (G : GSCtx ends s e k n) {M : ℕ} (hI : StmtI ends s e k n M j)
    (hA : StmtA ends s e k n M j) : StmtI ends s e k n M (j + 1) := by
  intro c α₀ γ δ L w m y f pb Γ hmM hB hLow hF α β hαα₀ hmα hclα x₁ x₂ g₁ g₂ m₁ m₂ hE₁ hE₂
  by_contra hne
  obtain ⟨x₁', x₂', g₁', g₂', m₁', m₂', t₂, H⟩ :=
    ceh_of_exits G hI hA hmM hB hLow hF hαα₀ hmα hclα hE₁ hE₂ hne
  exact noCE_hier G hI hA _ c α₀ γ δ L w m y f pb Γ α β x₁' x₂' g₁' g₂' m₁' m₂' t₂ hmM H le_rfl

/-- **Claim 5.3 (b) for the base**: exit uniqueness for `U_0 = L m` is Lemma 4.1 for levels. -/
theorem stmtI_zero (G : GSCtx ends s e k n) {M : ℕ}
    (helLev : ∀ (c' : ι → Fin k) (α₀ : Fin k) (δ : ℕ → Fin k), ProperOn ends s c' →
      Adm ends s e c' α₀ (n + 1) → ∀ L' w' m', m' ≤ M → IsLevels ends s c' e α₀ δ n L' w' m' →
      Elementary ends s c' (L' m')) : StmtI ends s e k n M 0 := by
  intro c α₀ γ δ L w m y f pb Γ hmM hB hLow hF α β hαα₀ hmα hclα x₁ x₂ g₁ g₂ m₁ m₂ hE₁ hE₂
  obtain ⟨z, hz, hzα⟩ := hmα
  rw [hLow.zero, TV_zero] at hz hE₁ hE₂
  exact levelExitUniq G.hloop G.hdeg G.he (fun i hi => G.exitUniq hi.le) (G.exitUniq le_rfl)
    (fun c' hc' hadm' L' w' m' hm' hL' => helLev c' α₀ δ hc' hadm' L' w' m' hm' hL')
    (claim7 G.hloop G.hdeg G.hno G.he G.hNB (fun i hi => G.exitUniq hi) helLev) hB.proper
    (Adm.of_pos hB.miss hB.seven) hB.exα hB.lev hmM (Ne.symm hαα₀) hz hzα hE₁ hE₂

end GoldbergSeymour
