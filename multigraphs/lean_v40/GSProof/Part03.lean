-- Adapted for Lean 4.34.1 from Juan Pablo Traverso Gianini's Apache-2.0 proofs.
-- See LICENSE. Imports narrowed, modules grouped, exposure markers removed.
-- jtraverso/shannon-edge-colouring d590cfeb50d88710b454905f896aab928fcb5156
-- jtraverso/goldberg-seymour 76b97d2544ab1d30f00833e99270c19f964055df
import GSProof.Part02

-- Source module GoldbergSeymour.StageA3Final
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's Lemma 4.3 (A3) for stages

`a3_stage`: let `T = stage N` under `NoBad n` (`N ≤ n`), `γ` missing in `T`, `δ'` missing nowhere
in `T`, `α ≠ γ` missing in `T`, and `P` an entire `α`/`β` path disjoint from `T`. Then the
`(γ, δ')`-exit paths of `T` under `c` and under `c / P` start at the same vertex.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}

set_option maxHeartbeats 2000000 in
/-- **Jing's Lemma 4.3 (A3) for stages.** -/
theorem a3_stage [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n N : ℕ}
    (hNB : NoBad ends s e k n) (hNn : N ≤ n) (hc : ProperOn ends s c)
    (hadm : Adm ends s e c α₀ N) {γ δ' α β : Fin k}
    (hγ : ∃ z ∈ stage ends s c e α₀ δ N, Misses ends s c z γ)
    (hnoδ : ∀ w ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c w δ')
    (hαT : ∃ w ∈ stage ends s c e α₀ δ N, Misses ends s c w α) (hαγ : α ≠ γ)
    {P : ℕ → V} {Q : ℕ → ι} {MP : ℕ} (hP : IsChainPath ends s c α β P Q MP) (hM1 : 1 ≤ MP)
    (hP0 : MissAB ends s c α β (P 0)) (hPM : MissAB ends s c α β (P MP))
    (hPout : ∀ l ≤ MP, P l ∉ stage ends s c e α₀ δ N)
    {E E' : ℕ → V} {Eg Eg' : ℕ → ι} {ME ME' : ℕ}
    (hE : IsExit ends s c γ δ' (stage ends s c e α₀ δ N) E Eg ME)
    (hE' : IsExit ends s (kempeSwap ends c α β (pathSet P MP)) γ δ' (stage ends s c e α₀ δ N)
      E' Eg' ME') : E 0 = E' 0 := by
  set T := stage ends s c e α₀ δ N with hTdef
  have hEUall : ∀ i ≤ N, ExitUniq ends s e k i := fun i hi =>
    exitUniq_of_noBad hloop hdeg hno he i (hNB.mono (hi.trans hNn))
  have hEU : ∀ i < N, ExitUniq ends s e k i := fun i hi => hEUall i hi.le
  have hK : KempeClosed ends s c α β (pathSet P MP) := hP.kempeClosed hc hM1 hP0 hPM
  set c' := kempeSwap ends c α β (pathSet P MP) with hc'def
  have hc' : ProperOn ends s c' := hc.kempeSwap hK
  have hTP : ∀ v ∈ T, v ∉ pathSet P MP := by
    rintro v hv ⟨l, hl, rfl⟩
    exact hPout l hl hv
  have hAg : AgreeAt ends s c c' T := agreeAt_kempeSwap_of_disjoint hK hTP
  have hadm' : Adm ends s e c' α₀ N := hadm.of_agreeAt hAg
  have hst : ∀ i ≤ N, stage ends s c' e α₀ δ i = stage ends s c e α₀ δ i :=
    stage_eq_of_agree_adm hc hloop hadm hEU hAg
  have hTT : stage ends s c' e α₀ δ N = T := hst N le_rfl
  have hL : ∀ j ≤ N, ∀ m, layer ends s c' (Wset ends s c' e α₀ δ j) m =
      layer ends s c (Wset ends s c e α₀ δ j) m :=
    fun j hj m => layer_eq_of_agreeT hc hloop hc' hadm hEU hAg hj m
  -- the changed edges
  have hdiff : ∀ i ∈ s, c' i ≠ c i → (ends i).1 ∈ pathSet P MP ∧ (ends i).2 ∈ pathSet P MP ∧
      (c i = α ∨ c i = β) := by
    intro i hi hne
    by_cases hcol : c i = α ∨ c i = β
    · by_cases h1 : (ends i).1 ∈ pathSet P MP
      · exact ⟨h1, (hK i hi hcol).mp h1, hcol⟩
      · exact absurd (kempeSwap_of_first_notMem h1) hne
    · exact absurd (kempeSwap_of_not hcol) hne
  have hdiff' : ∀ i ∈ s, c i ≠ c' i → (ends i).1 ∈ pathSet P MP ∧ (ends i).2 ∈ pathSet P MP ∧
      (c' i = α ∨ c' i = β) := by
    intro i hi hne
    obtain ⟨h1, h2, hcol⟩ := hdiff i hi (Ne.symm hne)
    refine ⟨h1, h2, ?_⟩
    rw [hc'def, kempeSwap_mem_or hcol, if_pos h1]
    rcases hcol with h | h
    · right; rw [h, Equiv.swap_apply_left]
    · left; rw [h, Equiv.swap_apply_right]
  by_contra hxy
  -- positions of the two exit vertices
  obtain ⟨jx, hjx, rx, hxr, hxj1, hxmin⟩ := exists_pos (hE.start : E 0 ∈ T)
  obtain ⟨jy, hjy, ry, hyr, hyj1, hymin⟩ := exists_pos (hE'.start : E' 0 ∈ T)
  rcases prefix_total hxr hyr with hy | hx
  · exact a3_core hloop hdeg hno he hNB hNn hEUall hc hadm hc' hadm' hTT hAg hγ hnoδ hαT hαγ
      hP hP0 hPM hPout hdiff hE hE' hxy hjx hxj1 hxr hxmin hy
  · -- the symmetric case: exchange the roles of `c` and `c' = c / P`
    have hmiss : ∀ w ∈ T, ∀ d, Misses ends s c w d ↔ Misses ends s c' w d :=
      fun w hw d => hAg.misses_iff hw d
    have hAg' : AgreeAt ends s c' c (stage ends s c' e α₀ δ N) := by rw [hTT]; exact hAg.symm
    obtain ⟨z, hzT, hzγ⟩ := hγ
    obtain ⟨w, hwT, hwα⟩ := hαT
    exact a3_core (c := c') (c' := c) (E := E') (E' := E) hloop hdeg hno he hNB hNn hEUall hc'
      hadm' hc hadm (by rw [hTT]) hAg'
      ⟨z, by rw [hTT]; exact hzT, (hmiss z hzT γ).mp hzγ⟩
      (by rw [hTT]; exact fun v hv h => hnoδ v hv ((hmiss v hv δ').mpr h))
      ⟨w, by rw [hTT]; exact hwT, (hmiss w hwT α).mp hwα⟩ hαγ
      (hP.kempeSwap_same _) (hP0.kempeSwap hK) (hPM.kempeSwap hK)
      (by rw [hTT]; exact hPout) hdiff' (by rw [hTT]; exact hE') (by rw [hTT]; exact hE)
      (Ne.symm hxy) hjy (fun h1 => by rw [hst _ (by omega)]; exact hyj1 h1)
      (by rw [hL jy hjy]; exact hyr) (fun m hm => by rw [hL jy hjy]; exact hymin m hm)
      (by rw [hL jy hjy]; exact hx)

end GoldbergSeymour

-- Source module GoldbergSeymour.StageLevels
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Levels between two stages

Between stage `n` and stage `n + 1` we grow *levels* (Chen–Hao–Yu–Zang, Definition 2.2; Jing's
RE extensions): `L 0 = stage n` and `L (i + 1) = clo (L i + v)`, where `v` is the first vertex
outside `L i` of an `α₀`/`δ n`-ear of stage `n` (an `α₀`/`δ n`-path with both ends in stage `n`
and no inner vertex in it) whose initial segment lies in `L i`.

* every level lies in stage `n + 1` (`IsLevels.subset_stage_succ`);
* a level with no further ear step contains stage `n + 1` (`IsLevels.stage_succ_subset`);
* finished level sequences exist (`exists_finished_levels`);
* hence `NoBad n` and the elementarity of all levels over stage `n` give `NoBad (n + 1)`
  (`noBad_succ_of_levels`).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}

/-- `v ∉ L` is the first vertex outside `L` of an `α`/`d`-ear of `T` (an `α`/`d`-path with both
ends in `T` and no inner vertex in `T`) whose initial segment lies in `L`. -/
def EarStep (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α d : Fin k) (T L : Finset V)
    (v : V) : Prop :=
  ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), IsChainPath ends s c α d x g m ∧ x 0 ∈ T ∧ x m ∈ T ∧
    (∀ l, 0 < l → l < m → x l ∉ T) ∧ ∃ l < m, (∀ i ≤ l, x i ∈ L) ∧ x (l + 1) = v ∧ v ∉ L

/-- `L 0, …, L m` is a sequence of levels over stage `n`. -/
def IsLevels (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (e : ι) (α₀ : Fin k)
    (δ : ℕ → Fin k) (n : ℕ) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ) : Prop :=
  L 0 = stage ends s c e α₀ δ n ∧ ∀ i < m, EarStep ends s c α₀ (δ n)
    (stage ends s c e α₀ δ n) (L i) (w i) ∧ L (i + 1) = clo ends s c (insert (w i) (L i))

variable {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}

theorem IsLevels.mono_succ (hL : IsLevels ends s c e α₀ δ n L w m) {i : ℕ} (hi : i < m) :
    L i ⊆ L (i + 1) := by
  obtain ⟨-, hv⟩ := hL.2 i hi
  rw [hv]
  exact (subset_insert _ _).trans (subset_clo _)

theorem IsLevels.stage_subset (hL : IsLevels ends s c e α₀ δ n L w m) :
    ∀ i ≤ m, stage ends s c e α₀ δ n ⊆ L i := by
  intro i hi
  induction i with
  | zero => rw [hL.1]
  | succ i ih => exact (ih (by omega)).trans (hL.mono_succ (by omega))

theorem IsLevels.closed (hL : IsLevels ends s c e α₀ δ n L w m) {i : ℕ} (hi : i ≤ m) :
    Closed ends s c (L i) := by
  rcases i with _ | i
  · rw [hL.1]; exact stage_closed n
  · obtain ⟨-, hv⟩ := hL.2 i (by omega)
    rw [hv]; exact clo_closed _

/-- The vertex of an ear step is an inner vertex of an ear, hence in `plus`. -/
theorem EarStep.mem_plus {T L : Finset V} {d : Fin k} {v : V} (hTL : T ⊆ L)
    (h : EarStep ends s c α₀ d T L v) : v ∈ plus ends s c α₀ d T := by
  obtain ⟨x, g, M, hP, h0, hM, hint, l, hlM, -, rfl, hvL⟩ := h
  have hlt : l + 1 < M := by
    rcases Nat.lt_or_ge (l + 1) M with h | h
    · exact h
    · obtain rfl : M = l + 1 := by omega
      exact absurd (hTL hM) hvL
  exact GoldbergSeymour.mem_plus.mpr (Or.inr ⟨x, g, M, hP, h0, hM, hint, l + 1, by omega, hlt, rfl⟩)

/-- **Levels lie in stage `n + 1`.** -/
theorem IsLevels.subset_stage_succ (hL : IsLevels ends s c e α₀ δ n L w m) :
    ∀ i ≤ m, L i ⊆ stage ends s c e α₀ δ (n + 1) := by
  intro i hi
  induction i with
  | zero => rw [hL.1]; exact stage_subset_succ n
  | succ i ih =>
    obtain ⟨hv, hLv⟩ := hL.2 i (by omega)
    rw [hLv]
    refine clo_subset_of_closed (stage_closed (n + 1)) (insert_subset ?_ (ih (by omega)))
    exact plus_subset_stage_succ n (hv.mem_plus (hL.stage_subset i (by omega)))

/-- **A finished level contains stage `n + 1`.** -/
theorem IsLevels.stage_succ_subset (hL : IsLevels ends s c e α₀ δ n L w m)
    (hfin : ∀ v, ¬ EarStep ends s c α₀ (δ n) (stage ends s c e α₀ δ n) (L m) v) :
    stage ends s c e α₀ δ (n + 1) ⊆ L m := by
  have hTL := hL.stage_subset m le_rfl
  refine clo_subset_of_closed (hL.closed le_rfl) ?_
  intro v hv
  rcases mem_plus.mp hv with hv | ⟨x, g, M, hP, h0, hM, hint, l', hl'0, hl'M, rfl⟩
  · exact hTL hv
  · have key : ∀ l ≤ M, ∀ i ≤ l, x i ∈ L m := by
      intro l hl
      induction l with
      | zero => intro i hi; obtain rfl : i = 0 := by omega
                exact hTL h0
      | succ l ih =>
        intro i hi
        rcases Nat.lt_or_ge i (l + 1) with h | h
        · exact ih (by omega) i (by omega)
        · obtain rfl : i = l + 1 := by omega
          by_contra hout
          exact hfin _ ⟨x, g, M, hP, h0, hM, hint, l, by omega, ih (by omega), rfl, hout⟩
    exact key l' hl'M.le l' le_rfl

/-- **Finished level sequences exist.** -/
theorem exists_finished_levels (n : ℕ) :
    ∃ L w m, IsLevels ends s c e α₀ δ n L w m ∧
      ∀ v, ¬ EarStep ends s c α₀ (δ n) (stage ends s c e α₀ δ n) (L m) v := by
  suffices H : ∀ r, ∀ L w m, IsLevels ends s c e α₀ δ n L w m →
      Fintype.card V - (L m).card ≤ r →
      ∃ L' w' m', IsLevels ends s c e α₀ δ n L' w' m' ∧
        ∀ v, ¬ EarStep ends s c α₀ (δ n) (stage ends s c e α₀ δ n) (L' m') v by
    exact H _ (fun _ => stage ends s c e α₀ δ n) (fun _ => (ends e).1) 0
      ⟨rfl, fun i hi => absurd hi (by omega)⟩ le_rfl
  intro r
  induction r with
  | zero =>
    intro L w m hL hr
    refine ⟨L, w, m, hL, fun v hv => ?_⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvL⟩ := hv
    have hle : (L m).card ≤ Fintype.card V := card_le_univ _
    have heq : L m = univ := eq_univ_of_card _ (by omega)
    exact hvL (heq ▸ mem_univ v)
  | succ r ih =>
    intro L w m hL hr
    by_cases hfin : ∀ v, ¬ EarStep ends s c α₀ (δ n) (stage ends s c e α₀ δ n) (L m) v
    · exact ⟨L, w, m, hL, hfin⟩
    push Not at hfin
    obtain ⟨v, hv⟩ := hfin
    have hvL : v ∉ L m := by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ := hv; exact h
    set L' : ℕ → Finset V := fun i => if i ≤ m then L i else clo ends s c (insert v (L m))
      with hL'def
    set w' : ℕ → V := fun i => if i < m then w i else v with hw'def
    have hL' : IsLevels ends s c e α₀ δ n L' w' (m + 1) := by
      refine ⟨by simp [hL'def, hL.1], fun i hi => ?_⟩
      rcases Nat.lt_or_ge i m with him | him
      · obtain ⟨hw, hLw⟩ := hL.2 i him
        refine ⟨by simpa [hL'def, hw'def, him, him.le] using hw, ?_⟩
        simp only [hL'def, hw'def, if_pos him.le, if_pos him, if_pos (show i + 1 ≤ m by omega)]
        exact hLw
      · obtain rfl : i = m := by omega
        refine ⟨by simpa [hL'def, hw'def] using hv, ?_⟩
        simp [hL'def, hw'def]
    apply ih L' w' (m + 1) hL'
    have hsub : insert v (L m) ⊆ L' (m + 1) := by
      simp only [hL'def, if_neg (show ¬ m + 1 ≤ m by omega)]; exact subset_clo _
    have hcard : (L m).card + 1 ≤ (L' (m + 1)).card := by
      rw [← card_insert_of_notMem hvL]; exact card_le_card hsub
    have hle : (L' (m + 1)).card ≤ Fintype.card V := card_le_univ _
    omega

/-- Elementarity of all levels over stage `n` (for admissible data). -/
def LevelsElem (ends : ι → V × V) (s : Finset ι) (e : ι) (k : ℕ) (n : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (α₀ : Fin k) (δ : ℕ → Fin k), ProperOn ends s c →
    MissEnd ends s c e α₀ → 7 ≤ (clo ends s c (endsSet ends e)).card →
    ∀ L w m, IsLevels ends s c e α₀ δ n L w m → Elementary ends s c (L m)

/-- **The elementarity step reduces to levels.** -/
theorem noBad_succ_of_levels (hNB : NoBad ends s e k n) (hLv : LevelsElem ends s e k n) :
    NoBad ends s e k (n + 1) := by
  intro c α₀ δ hc j hj1 hjn hα h7
  rcases Nat.lt_or_ge j (n + 1) with hj | hj
  · exact hNB c α₀ δ hc j hj1 (by omega) hα h7
  · obtain rfl : j = n + 1 := by omega
    obtain ⟨L, w, m, hL, hfin⟩ := exists_finished_levels (ends := ends) (s := s) (c := c) (e := e)
      (α₀ := α₀) (δ := δ) n
    have heq : stage ends s c e α₀ δ (n + 1) = L m :=
      Subset.antisymm (hL.stage_succ_subset hfin) (hL.subset_stage_succ m le_rfl)
    rw [heq]
    exact hLv c α₀ δ hc hα h7 L w m hL

end GoldbergSeymour

-- Source module GoldbergSeymour.StageLevelsInv
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Levels under a change of colouring (Jing's (A2.5) for RE extensions)

`IsLevels.of_agree`: a sequence of levels over stage `n` stays a sequence of levels under a
colouring `c'` that keeps the colours at the last level, keeps stage `n`, and has no
`α₀`/`δ n`-exit path of stage `n` starting at a vertex where `c` has none. The proof: every ear
step uses an `α₀`/`δ n`-ear of stage `n`; its segment up to the step is coloured the same under
`c'`, and its continuation under `c'` returns to stage `n` (else it would be an exit path under
`c'`, hence also under `c`, starting with the same edge as the ear: impossible, `not_ear_exit`).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}

theorem Joins.isBoundary {X : Finset V} {i : ι} {a b : V} (hJ : Joins ends i a b) (ha : a ∈ X)
    (hb : b ∉ X) : IsBoundary ends X i := by
  unfold IsBoundary
  rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left; rw [e1, e2]; exact ⟨ha, hb⟩
  · right; rw [e1, e2]; exact ⟨hb, ha⟩

/-- **An ear and an exit path of a closed set cannot start at the same vertex** (when the first
colour is missing in the set). -/
theorem not_ear_exit (hc : ProperOn ends s c) {α d : Fin k} {T : Finset V}
    (hcl : Closed ends s c T) (hαT : ∃ z ∈ T, Misses ends s c z α)
    {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c α d x g m) (hm : 2 ≤ m)
    (h0 : x 0 ∈ T) (hmT : x m ∈ T) (hint : ∀ l, 0 < l → l < m → x l ∉ T)
    {y : ℕ → V} {h : ℕ → ι} {M : ℕ} (hE : IsExit ends s c α d T y h M) (hy0 : y 0 = x 0) :
    False := by
  obtain ⟨z, hz, hzα⟩ := hαT
  have hJ1 := hP.joins 1 le_rfl (by omega)
  have hE1 := hE.path.joins 1 le_rfl hE.one_le
  simp only [Nat.sub_self] at hJ1 hE1
  have hb1 : IsBoundary ends T (g 1) := hJ1.symm.isBoundary h0 (hint 1 (by omega) (by omega))
  have hbE : IsBoundary ends T (h 1) :=
    hE1.symm.isBoundary (hy0 ▸ h0) (hE.out 1 le_rfl hE.one_le)
  have hg1 : c (g 1) = d := by
    rcases hP.col 1 le_rfl (by omega) with h' | h'
    · exact absurd (h' ▸ hzα) (hcl _ (hP.mem 1 le_rfl (by omega)) hb1 z hz)
    · exact h'
  have hh1 : c (h 1) = d := by
    rcases hE.path.col 1 le_rfl hE.one_le with h' | h'
    · exact absurd (h' ▸ hzα) (hcl _ (hE.path.mem 1 le_rfl hE.one_le) hbE z hz)
    · exact h'
  have hgh : g 1 = h 1 := by
    by_contra hne
    exact hc _ (hP.mem 1 le_rfl (by omega)) _ (hE.path.mem 1 le_rfl hE.one_le) hne
      ⟨x 0, hJ1.symm.incident_left, by rw [← hy0]; exact hE1.symm.incident_left⟩
      (by rw [hg1, hh1])
  have agree := hP.agree_of_first hc hE.path hy0.symm (fun _ _ => hgh)
  rcases Nat.lt_or_ge M m with hMm | hMm
  · have hxy := (agree M (by omega) le_rfl).1
    exact hP.not_missAB hc hE.one_le (by omega) (hxy ▸ hE.last)
  · have hxy := (agree m le_rfl hMm).1
    exact hE.out m (by omega) hMm (hxy ▸ hmT)

variable {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}

theorem IsLevels.mono (hL : IsLevels ends s c e α₀ δ n L w m) {i j : ℕ} (hij : i ≤ j)
    (hjm : j ≤ m) : L i ⊆ L j := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact Subset.rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (hL.mono_succ (by omega))
    · obtain rfl : i = j + 1 := by omega
      exact Subset.rfl

/-- **An ear step survives a change of colouring** that keeps the colours at the current level
and creates no exit of `T` at a new start. -/
theorem EarStep.of_agree (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') {d : Fin k} {T Li : Finset V} {v : V}
    (hv : EarStep ends s c α₀ d T Li v) (hTL : T ⊆ Li) (hcl : Closed ends s c T)
    (hcl' : Closed ends s c' T) (hAg : AgreeAt ends s c c' Li)
    (hαT : ∃ z ∈ T, Misses ends s c z α₀) (hαd : α₀ ≠ d)
    (hEx : ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ), IsExit ends s c' α₀ d T y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ), IsExit ends s c α₀ d T y₁ h₁ M₁ ∧ y₁ 0 = y 0) :
    EarStep ends s c' α₀ d T Li v := by
  obtain ⟨x, g, M, hP, h0, hM, hint, l, hlM, hseg, hxv, hvL⟩ := hv
  have hl1M : l + 1 < M := by
    rcases Nat.lt_or_ge (l + 1) M with h | h
    · exact h
    · obtain rfl : M = l + 1 := by omega
      exact absurd (hxv ▸ hTL hM) hvL
  have hcj : ∀ j, 1 ≤ j → j ≤ l + 1 → c (g j) = c' (g j) := fun j h1 h2 =>
    hAg _ (hP.mem j h1 (by omega)) _ (hseg (j - 1) (by omega))
      (hP.joins j h1 (by omega)).incident_right
  have hseg' : IsChainPath ends s c' α₀ d x g (l + 1) :=
    ⟨fun a ha b hb => hP.inj a (by omega) b (by omega), fun j h1 _ => hP.mem j h1 (by omega),
      fun j h1 h2 => by rw [← hcj j h1 h2]; exact hP.col j h1 (by omega),
      fun j h1 _ => hP.joins j h1 (by omega)⟩
  obtain ⟨z, hz, hzα⟩ := hαT
  have hzα' : Misses ends s c' z α₀ := (hAg.misses_iff (hTL hz) α₀).mp hzα
  have hαX' : ∀ i ∈ s, IsBoundary ends T i → c' i ≠ α₀ := fun i hi hb h =>
    hcl' i hi hb z hz (h ▸ hzα')
  have hJ1 := hP.joins 1 le_rfl (by omega)
  simp only [Nat.sub_self] at hJ1
  have hb1 : IsBoundary ends T (g 1) := hJ1.symm.isBoundary h0 (hint 1 (by omega) (by omega))
  have hcol' : c' (g 1) = d := by
    rcases hseg'.col 1 le_rfl (by omega) with h' | h'
    · exact absurd h' (hαX' _ (hP.mem 1 le_rfl (by omega)) hb1)
    · exact h'
  obtain ⟨y, h, M', hQ, hM'1, hy0, hh1, hcase⟩ :=
    exit_or_return (c := c') hc' hloop hαd hαX' h0 (hP.mem 1 le_rfl (by omega)) hb1
      hJ1.symm.incident_left hcol'
  have agree := hseg'.agree_of_first hc' hQ hy0.symm (fun _ _ => hh1.symm)
  rcases hcase with ⟨hyT, hyint⟩ | hE'
  · have hlM' : l + 1 ≤ M' := by
      by_contra hlt
      have hxy := (agree M' (by omega) le_rfl).1
      exact hint M' (by omega) (by omega) (hxy ▸ hyT)
    refine ⟨y, h, M', hQ, hy0 ▸ h0, hyT, hyint, l, by omega, fun j hj => ?_, ?_, hvL⟩
    · rw [← (agree j (by omega) (by omega)).1]; exact hseg j hj
    · rw [← (agree (l + 1) le_rfl hlM').1]; exact hxv
  · obtain ⟨y₁, h₁, M₁, hE₁, hy₁⟩ := hEx y h M' hE'
    exact (not_ear_exit hc hcl ⟨z, hz, hzα⟩ hP (by omega) h0 hM hint hE₁
      (hy₁.trans hy0)).elim

/-- **Levels under a change of colouring.** -/
theorem IsLevels.of_agree (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') (hL : IsLevels ends s c e α₀ δ n L w m)
    (hst : stage ends s c' e α₀ δ n = stage ends s c e α₀ δ n)
    (hAg : AgreeAt ends s c c' (L m))
    (hαT : ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α₀) (hαδ : α₀ ≠ δ n)
    (hEx : ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ),
      IsExit ends s c' α₀ (δ n) (stage ends s c e α₀ δ n) y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ),
        IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) y₁ h₁ M₁ ∧ y₁ 0 = y 0) :
    IsLevels ends s c' e α₀ δ n L w m := by
  refine ⟨by rw [hst, hL.1], fun i hi => ?_⟩
  obtain ⟨hv, hLv⟩ := hL.2 i hi
  have hAgi : AgreeAt ends s c c' (L i) := hAg.mono (hL.mono hi.le le_rfl)
  refine ⟨?_, ?_⟩
  · rw [hst]
    exact hv.of_agree hc hloop hc' (hL.stage_subset i hi.le) (stage_closed n)
      (by rw [← hst]; exact stage_closed n) hAgi hαT hαδ hEx
  · rw [hLv]
    exact (clo_congr (clo_closed _) (subset_clo _) (hAg.mono (hLv ▸ hL.mono hi le_rfl))).symm

/-- **When a vertex of a level enters**: it lies in stage `n`, or it enters at level `i + 1`
(`i < m`), in a minimal layer of the closure of `insert (w i) (L i)`. -/
theorem IsLevels.exists_pos (hL : IsLevels ends s c e α₀ δ n L w m) {v : V} (hv : v ∈ L m) :
    v ∈ stage ends s c e α₀ δ n ∨ ∃ i < m, v ∉ L i ∧ ∃ r,
      v ∈ layer ends s c (insert (w i) (L i)) r ∧
      ∀ r' < r, v ∉ layer ends s c (insert (w i) (L i)) r' := by
  by_cases h0 : v ∈ stage ends s c e α₀ δ n
  · exact Or.inl h0
  right
  have hex : ∃ j, v ∈ L j ∧ j ≤ m := ⟨m, hv, le_rfl⟩
  obtain ⟨hvj, hjm⟩ := Nat.find_spec hex
  have hj0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h, hL.1] at hvj
    exact h0 hvj
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hvi : v ∉ L i := fun h => Nat.find_min hex (show i < Nat.find hex by omega) ⟨h, by omega⟩
  obtain ⟨-, hLi⟩ := hL.2 i (by omega)
  have hvc : v ∈ clo ends s c (insert (w i) (L i)) := by rw [← hLi, ← hi]; exact hvj
  have hex' : ∃ r, v ∈ layer ends s c (insert (w i) (L i)) r := ⟨_, hvc⟩
  exact ⟨i, by omega, hvi, Nat.find hex', Nat.find_spec hex', fun r' hr' => Nat.find_min hex' hr'⟩

end GoldbergSeymour

-- Source module GoldbergSeymour.WeakAgree
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Weak agreement of colourings (Jing's `(T, D, φ)`-stable colourings)

`WAgree ends s c c' W C`: at every vertex of `W` the two colourings miss the same colours, and
every edge at `W` whose colour (under either colouring) lies in `C` has the same colour under
both. With `C ⊇ φ̄(W) ∪ {α₀, δ 0, …, δ n}` this is Jing's stability; the edges at `W` with other
colours may change (Kempe chains through `W` on two colours outside `C`).

The invariance lemmas for closures, stages, ear steps and levels are proved again under weak
agreement.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {e : ι} {c c' : ι → Fin k} {α₀ : Fin k} {δ : ℕ → Fin k}

/-- Weak agreement at `W` on the colours of `C`. -/
def WAgree (ends : ι → V × V) (s : Finset ι) (c c' : ι → Fin k) (W : Finset V)
    (C : Set (Fin k)) : Prop :=
  (∀ v ∈ W, ∀ β, Misses ends s c v β ↔ Misses ends s c' v β) ∧
    ∀ i ∈ s, ∀ v ∈ W, Incident ends i v → (c i ∈ C ∨ c' i ∈ C) → c i = c' i

variable {W : Finset V} {C : Set (Fin k)}

theorem AgreeAt.wAgree (h : AgreeAt ends s c c' W) (C : Set (Fin k)) :
    WAgree ends s c c' W C :=
  ⟨fun _ hv β => h.misses_iff hv β, fun i hi v hv hI _ => h i hi v hv hI⟩

theorem WAgree.refl (c : ι → Fin k) (W : Finset V) (C : Set (Fin k)) : WAgree ends s c c W C :=
  ⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ _ _ => rfl⟩

theorem WAgree.symm (h : WAgree ends s c c' W C) : WAgree ends s c' c W C :=
  ⟨fun v hv β => (h.1 v hv β).symm, fun i hi v hv hI hC => (h.2 i hi v hv hI hC.symm).symm⟩

theorem WAgree.mono (h : WAgree ends s c c' W C) {W' : Finset V} (hW : W' ⊆ W) {C' : Set (Fin k)}
    (hC : C' ⊆ C) : WAgree ends s c c' W' C' :=
  ⟨fun v hv β => h.1 v (hW hv) β,
    fun i hi v hv hI hC' => h.2 i hi v (hW hv) hI (hC'.imp (fun h => hC h) fun h => hC h)⟩

theorem WAgree.misses_iff (h : WAgree ends s c c' W C) {v : V} (hv : v ∈ W) (β : Fin k) :
    Misses ends s c v β ↔ Misses ends s c' v β := h.1 v hv β

theorem WAgree.trans {c'' : ι → Fin k} (h : WAgree ends s c c' W C)
    (h' : WAgree ends s c' c'' W C) : WAgree ends s c c'' W C := by
  refine ⟨fun v hv β => (h.1 v hv β).trans (h'.1 v hv β), fun i hi v hv hI hC => ?_⟩
  rcases hC with hC | hC
  · have h1 := h.2 i hi v hv hI (Or.inl hC)
    exact h1.trans (h'.2 i hi v hv hI (Or.inl (h1 ▸ hC)))
  · have h1 := h'.2 i hi v hv hI (Or.inr hC)
    exact (h.2 i hi v hv hI (Or.inr (h1 ▸ hC))).trans h1

theorem WAgree.grow_eq (h : WAgree ends s c c' W C)
    (hC : ∀ v ∈ W, ∀ β, Misses ends s c v β → β ∈ C) {X : Finset V} (hX : X ⊆ W) :
    grow ends s c X = grow ends s c' X := by
  ext v
  simp only [mem_grow]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨i, hi, u, hu, hJ, w, hw, hm⟩
    have hci : c i = c' i :=
      h.2 i hi u (hX hu) hJ.symm.incident_left (Or.inl (hC w (hX hw) _ hm))
    exact ⟨i, hi, u, hu, hJ, w, hw, by rw [← hci]; exact (h.misses_iff (hX hw) _).mp hm⟩
  · rintro ⟨i, hi, u, hu, hJ, w, hw, hm⟩
    have hm' := (h.misses_iff (hX hw) _).mpr hm
    have hci : c i = c' i :=
      h.2 i hi u (hX hu) hJ.symm.incident_left (Or.inr (hC w (hX hw) _ hm'))
    exact ⟨i, hi, u, hu, hJ, w, hw, by rw [hci]; exact hm'⟩

/-- **Closures depend only on the missing colours and the edges of missing colours.** -/
theorem clo_congr_w {U : Finset V} (hW : Closed ends s c W) (hUW : U ⊆ W)
    (h : WAgree ends s c c' W C) (hC : ∀ v ∈ W, ∀ β, Misses ends s c v β → β ∈ C) :
    clo ends s c' U = clo ends s c U := by
  have key : ∀ m, layer ends s c' U m = layer ends s c U m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [layer_succ, layer_succ, ih]
      exact (h.grow_eq hC (layer_subset_of_closed hW hUW m)).symm
  exact key _

theorem WAgree.closed (h : WAgree ends s c c' W C)
    (hC : ∀ v ∈ W, ∀ β, Misses ends s c v β → β ∈ C) (hW : Closed ends s c W) :
    Closed ends s c' W := by
  intro i hi hb x hx hm
  have hm' := (h.misses_iff hx _).mpr hm
  have hci : c i = c' i := by
    unfold IsBoundary at hb
    rcases hb with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact h.2 i hi _ h1 (Or.inl rfl) (Or.inr (hC x hx _ hm'))
    · exact h.2 i hi _ h2 (Or.inr rfl) (Or.inr (hC x hx _ hm'))
  exact hW i hi hb x hx (by rw [hci]; exact hm')

theorem WAgree.elementary_iff (h : WAgree ends s c c' W C) :
    Elementary ends s c W ↔ Elementary ends s c' W := by
  constructor
  · intro hel x hx y hy hxy β h1 h2
    exact hel x hx y hy hxy β ((h.misses_iff hx β).mpr h1) ((h.misses_iff hy β).mpr h2)
  · intro hel x hx y hy hxy β h1 h2
    exact hel x hx y hy hxy β ((h.misses_iff hx β).mp h1) ((h.misses_iff hy β).mp h2)

/-- A chain path on two colours of `C` inside `W` stays a chain path. -/
theorem IsChainPath.of_wAgree (hAg : WAgree ends s c c' W C) {α β : Fin k} (hα : α ∈ C)
    (hβ : β ∈ C) {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c α β x g m)
    (hZ : ∀ l ≤ m, x l ∈ W) : IsChainPath ends s c' α β x g m where
  inj := hP.inj
  mem := hP.mem
  col l h1 h2 := by
    have hcC : c (g l) ∈ C := by
      rcases hP.col l h1 h2 with h | h <;> rw [h] <;> assumption
    have hci : c (g l) = c' (g l) :=
      hAg.2 _ (hP.mem l h1 h2) _ (hZ l h2) (hP.joins l h1 h2).incident_left (Or.inl hcC)
    rw [← hci]; exact hP.col l h1 h2
  joins := hP.joins

/-- Weak version of `exit_of_new_path`. -/
theorem exit_of_new_path_w (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {α₀ δ : Fin k} {X Y : Finset V} (hXcl : Closed ends s c X)
    (hα : ∃ z ∈ X, Misses ends s c z α₀) (hY : WAgree ends s c c' Y C) (hα₀C : α₀ ∈ C)
    (hδC : δ ∈ C) (hXY : X ⊆ Y)
    (hplus : plus ends s c α₀ δ X ⊆ Y) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hQ : IsChainPath ends s c' α₀ δ x g m) (hm : 2 ≤ m) (h0 : x 0 ∈ X)
    (hint : ∀ l, 0 < l → l < m → x l ∉ X) (hdiff : ∃ l, 1 ≤ l ∧ l ≤ m ∧ c (g l) ≠ c' (g l)) :
    ∃ (y : ℕ → V) (h : ℕ → ι) (r : ℕ), IsExit ends s c α₀ δ X y h r ∧ y 0 = x 0 ∧ h 1 = g 1 := by
  obtain ⟨z, hz, hzα⟩ := hα
  have hQC : ∀ l, 1 ≤ l → l ≤ m → c' (g l) ∈ C := by
    intro l h1 h2
    rcases hQ.col l h1 h2 with h | h <;> rw [h] <;> assumption
  have hg1 := hQ.mem 1 le_rfl (by omega)
  have hJ1 := hQ.joins 1 le_rfl (by omega)
  simp only [Nat.sub_self] at hJ1
  have hc1 : c (g 1) = c' (g 1) :=
    hY.2 _ hg1 _ (hXY h0) hJ1.incident_right (Or.inr (hQC 1 le_rfl (by omega)))
  have hx1 : x 1 ∉ X := hint 1 (by omega) (by omega)
  have hb1 : IsBoundary ends X (g 1) := by
    unfold IsBoundary
    rcases hJ1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨hx1, h0⟩
    · left; rw [e1, e2]; exact ⟨h0, hx1⟩
  have hαX : ∀ i ∈ s, IsBoundary ends X i → c i ≠ α₀ := fun i hi hb h =>
    hXcl i hi hb z hz (h ▸ hzα)
  have hcol1 : c (g 1) = δ := by
    rcases hQ.col 1 le_rfl (by omega) with h | h
    · exact absurd (hc1.trans h) (hαX _ hg1 hb1)
    · exact hc1.trans h
  have hαδ : α₀ ≠ δ := fun h => hαX _ hg1 hb1 (hcol1.trans h.symm)
  obtain ⟨y, h, r, hR, hr1, hy0, hh1, hret | hex⟩ :=
    exit_or_return hc hloop hαδ hαX h0 hg1 hb1 hJ1.incident_right hcol1
  · exfalso
    obtain ⟨hrX, hrint⟩ := hret
    let l₁ := Nat.find hdiff
    obtain ⟨hl1, hl1m, hl1d⟩ := Nat.find_spec hdiff
    have hbefore : ∀ l, 1 ≤ l → l < l₁ → c (g l) = c' (g l) := by
      intro l h1 hl
      by_contra hne
      exact Nat.find_min hdiff hl ⟨h1, by omega, hne⟩
    have hQc : IsChainPath ends s c α₀ δ x g (l₁ - 1) :=
      (hQ.mono (by omega)).of_eq fun l h1 h2 => (hbefore l h1 (by omega)).symm
    have hag := hQc.agree_of_first hc hR hy0.symm (fun _ _ => hh1.symm)
    have hle : l₁ - 1 ≤ r := by
      by_contra hlt
      push Not at hlt
      have := (hag r (by omega) le_rfl).1
      exact hint r (by omega) (by omega) (this ▸ hrX)
    have hxY : x (l₁ - 1) ∈ Y := by
      rw [(hag (l₁ - 1) le_rfl hle).1]
      exact hplus (mem_plus_of_path hR (hy0 ▸ h0) hrX hrint _ hle)
    have hJl := hQ.joins l₁ hl1 hl1m
    exact hl1d (hY.2 _ (hQ.mem l₁ hl1 hl1m) _ hxY hJl.incident_right (Or.inr (hQC l₁ hl1 hl1m)))
  · exact ⟨y, h, r, hex, hy0, hh1⟩

/-- Weak version of `innerPath_iff`. -/
theorem innerPath_iff_w (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {α₀ δ : Fin k} {X Y : Finset V} (hXcl : Closed ends s c X)
    (hα : ∃ z ∈ X, Misses ends s c z α₀) (hY : WAgree ends s c c' Y C) (hα₀C : α₀ ∈ C)
    (hδC : δ ∈ C) (hXY : X ⊆ Y) (hplus : plus ends s c α₀ δ X ⊆ Y)
    (hEU : ∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ),
      IsExit ends s c α₀ δ X x₁ g₁ m₁ → IsExit ends s c α₀ δ X x₂ g₂ m₂ → x₁ m₁ = x₂ m₂)
    (v : V) : InnerPath ends s c' α₀ δ X v ↔ InnerPath ends s c α₀ δ X v := by
  constructor
  · rintro ⟨x, g, m, hQ, h0, hm, hint, l, hl0, hlm, rfl⟩
    by_cases hall : ∀ l, 1 ≤ l → l ≤ m → c (g l) = c' (g l)
    · exact ⟨x, g, m, hQ.of_eq fun l h1 h2 => (hall l h1 h2).symm, h0, hm, hint, l, hl0, hlm, rfl⟩
    exfalso
    push Not at hall
    obtain ⟨l', hl'1, hl'm, hl'd⟩ := hall
    obtain ⟨y₁, h₁, r₁, hE₁, hy₁, -⟩ :=
      exit_of_new_path_w hc hloop hXcl hα hY hα₀C hδC hXY hplus hQ (by omega) h0 hint
        ⟨l', hl'1, hl'm, hl'd⟩
    have hQr := hQ.reverse
    obtain ⟨y₂, h₂, r₂, hE₂, hy₂, -⟩ :=
      exit_of_new_path_w hc hloop hXcl hα hY hα₀C hδC hXY hplus hQr (by omega) (by simpa using hm)
        (fun l h1 h2 => hint (m - l) (by omega) (by omega))
        ⟨m + 1 - l', by omega, by omega, by rwa [show m + 1 - (m + 1 - l') = l' by omega]⟩
    have hend := hEU _ _ _ _ _ _ hE₁ hE₂
    obtain ⟨-, hall⟩ := hE₁.eq_of_eq_end hc hE₂ hend
    have h00 := (hall 0 (Nat.zero_le _)).1
    rw [hy₁, hy₂] at h00
    simp only [Nat.sub_zero] at h00
    have := hQ.inj 0 (Nat.zero_le _) m le_rfl h00
    omega
  · rintro ⟨x, g, m, hR, h0, hm, hint, l, hl0, hlm, rfl⟩
    refine ⟨x, g, m, hR.of_wAgree hY hα₀C hδC fun l hl =>
      hplus (mem_plus_of_path hR h0 hm hint l hl), h0, hm, hint, l, hl0, hlm, rfl⟩

/-- **Stages are unchanged** under weak agreement at stage `J` on a colour set containing the
missing colours of stage `J`, `α₀` and the connecting colours `δ i`, `i < J`. -/
theorem stage_eq_of_wAgree (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {J : ℕ} (hadm : Adm ends s e c α₀ J) (hEU : ∀ i < J, ExitUniq ends s e k i)
    (hY : WAgree ends s c c' (stage ends s c e α₀ δ J) C)
    (hC : ∀ v ∈ stage ends s c e α₀ δ J, ∀ β, Misses ends s c v β → β ∈ C)
    (hα₀C : α₀ ∈ C) (hδC : ∀ i < J, δ i ∈ C) :
    ∀ i ≤ J, stage ends s c' e α₀ δ i = stage ends s c e α₀ δ i := by
  intro i
  induction i with
  | zero =>
    intro _
    exact clo_congr_w (stage_closed 0) (subset_clo _)
      (hY.mono (stage_mono (Nat.zero_le J)) subset_rfl)
      (fun v hv => hC v (stage_mono (Nat.zero_le J) hv))
  | succ i ih =>
    intro hi
    obtain ⟨hα, h7⟩ := hadm.resolve_left (by omega)
    have hXY : stage ends s c e α₀ δ (i + 1) ⊆ stage ends s c e α₀ δ J := stage_mono hi
    have hplus_eq : plus ends s c' α₀ (δ i) (stage ends s c e α₀ δ i) =
        plus ends s c α₀ (δ i) (stage ends s c e α₀ δ i) := by
      ext v
      rw [mem_plus, mem_plus]
      apply or_congr Iff.rfl
      exact innerPath_iff_w hc hloop (stage_closed i) (hα.exists_mem i) hY hα₀C
        (hδC i (by omega)) ((stage_subset_succ i).trans hXY)
        ((plus_subset_stage_succ i).trans hXY)
        (fun x₁ x₂ g₁ g₂ m₁ m₂ h₁ h₂ => hEU i (by omega) c α₀ δ hc (Adm.of_pos hα h7) α₀ (δ i)
          (hα.exists_mem i) x₁ x₂ g₁ g₂ m₁ m₂ h₁ h₂) v
    rw [stage_succ, stage_succ, ih (by omega), hplus_eq]
    exact clo_congr_w (stage_closed (i + 1)) (plus_subset_stage_succ i)
      (hY.mono hXY subset_rfl) (fun v hv => hC v (hXY hv))

/-- Admissibility under weak agreement at the stage. -/
theorem Adm.of_wAgree {N : ℕ} (hadm : Adm ends s e c α₀ N)
    (hA : WAgree ends s c c' (stage ends s c e α₀ δ N) C)
    (hC : ∀ v ∈ stage ends s c e α₀ δ N, ∀ β, Misses ends s c v β → β ∈ C) :
    Adm ends s e c' α₀ N := by
  rcases hadm with h | ⟨hα, h7⟩
  · exact Or.inl h
  have hends : endsSet ends e ⊆ stage ends s c e α₀ δ N := endsSet_subset_stage N
  refine Or.inr ⟨?_, ?_⟩
  · rcases hα with h | h
    · exact Or.inl ((hA.misses_iff (hends (by simp [endsSet])) α₀).mp h)
    · exact Or.inr ((hA.misses_iff (hends (by simp [endsSet])) α₀).mp h)
  · rw [clo_congr_w (stage_closed 0) (endsSet_subset_stage 0)
      (hA.mono (stage_mono (Nat.zero_le N)) subset_rfl)
      (fun v hv => hC v (stage_mono (Nat.zero_le N) hv))]
    exact h7

/-- Weak version of `EarStep.of_agree`. -/
theorem EarStep.of_wAgree (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hc' : ProperOn ends s c') {d : Fin k} {T Li : Finset V} {v : V}
    (hv : EarStep ends s c α₀ d T Li v) (hTL : T ⊆ Li) (hcl : Closed ends s c T)
    (hcl' : Closed ends s c' T) (hAg : WAgree ends s c c' Li C) (hα₀C : α₀ ∈ C) (hdC : d ∈ C)
    (hαT : ∃ z ∈ T, Misses ends s c z α₀) (hαd : α₀ ≠ d)
    (hEx : ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ), IsExit ends s c' α₀ d T y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ), IsExit ends s c α₀ d T y₁ h₁ M₁ ∧ y₁ 0 = y 0) :
    EarStep ends s c' α₀ d T Li v := by
  obtain ⟨x, g, M, hP, h0, hM, hint, l, hlM, hseg, hxv, hvL⟩ := hv
  have hl1M : l + 1 < M := by
    rcases Nat.lt_or_ge (l + 1) M with h | h
    · exact h
    · obtain rfl : M = l + 1 := by omega
      exact absurd (hxv ▸ hTL hM) hvL
  have hcj : ∀ j, 1 ≤ j → j ≤ l + 1 → c (g j) = c' (g j) := fun j h1 h2 =>
    hAg.2 _ (hP.mem j h1 (by omega)) _ (hseg (j - 1) (by omega))
      (hP.joins j h1 (by omega)).incident_right
      (Or.inl (by rcases hP.col j h1 (by omega) with h | h <;> rw [h] <;> assumption))
  have hseg' : IsChainPath ends s c' α₀ d x g (l + 1) :=
    ⟨fun a ha b hb => hP.inj a (by omega) b (by omega), fun j h1 _ => hP.mem j h1 (by omega),
      fun j h1 h2 => by rw [← hcj j h1 h2]; exact hP.col j h1 (by omega),
      fun j h1 _ => hP.joins j h1 (by omega)⟩
  obtain ⟨z, hz, hzα⟩ := hαT
  have hzα' : Misses ends s c' z α₀ := (hAg.misses_iff (hTL hz) α₀).mp hzα
  have hαX' : ∀ i ∈ s, IsBoundary ends T i → c' i ≠ α₀ := fun i hi hb h =>
    hcl' i hi hb z hz (h ▸ hzα')
  have hJ1 := hP.joins 1 le_rfl (by omega)
  simp only [Nat.sub_self] at hJ1
  have hb1 : IsBoundary ends T (g 1) := hJ1.symm.isBoundary h0 (hint 1 (by omega) (by omega))
  have hcol' : c' (g 1) = d := by
    rcases hseg'.col 1 le_rfl (by omega) with h' | h'
    · exact absurd h' (hαX' _ (hP.mem 1 le_rfl (by omega)) hb1)
    · exact h'
  obtain ⟨y, h, M', hQ, hM'1, hy0, hh1, hcase⟩ :=
    exit_or_return (c := c') hc' hloop hαd hαX' h0 (hP.mem 1 le_rfl (by omega)) hb1
      hJ1.symm.incident_left hcol'
  have agree := hseg'.agree_of_first hc' hQ hy0.symm (fun _ _ => hh1.symm)
  rcases hcase with ⟨hyT, hyint⟩ | hE'
  · have hlM' : l + 1 ≤ M' := by
      by_contra hlt
      have hxy := (agree M' (by omega) le_rfl).1
      exact hint M' (by omega) (by omega) (hxy ▸ hyT)
    refine ⟨y, h, M', hQ, hy0 ▸ h0, hyT, hyint, l, by omega, fun j hj => ?_, ?_, hvL⟩
    · rw [← (agree j (by omega) (by omega)).1]; exact hseg j hj
    · rw [← (agree (l + 1) le_rfl hlM').1]; exact hxv
  · obtain ⟨y₁, h₁, M₁, hE₁, hy₁⟩ := hEx y h M' hE'
    exact (not_ear_exit hc hcl ⟨z, hz, hzα⟩ hP (by omega) h0 hM hint hE₁
      (hy₁.trans hy0)).elim

variable {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}

/-- **Levels under weak agreement** (Jing's (A2.5) for stable colourings). -/
theorem IsLevels.of_wAgree (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hc' : ProperOn ends s c') (hL : IsLevels ends s c e α₀ δ n L w m)
    (hst : stage ends s c' e α₀ δ n = stage ends s c e α₀ δ n)
    (hAg : WAgree ends s c c' (L m) C)
    (hC : ∀ v ∈ L m, ∀ β, Misses ends s c v β → β ∈ C) (hα₀C : α₀ ∈ C) (hδC : δ n ∈ C)
    (hαT : ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α₀) (hαδ : α₀ ≠ δ n)
    (hEx : ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ),
      IsExit ends s c' α₀ (δ n) (stage ends s c e α₀ δ n) y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ),
        IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) y₁ h₁ M₁ ∧ y₁ 0 = y 0) :
    IsLevels ends s c' e α₀ δ n L w m := by
  refine ⟨by rw [hst, hL.1], fun i hi => ?_⟩
  obtain ⟨hv, hLv⟩ := hL.2 i hi
  have hAgi : WAgree ends s c c' (L i) C := hAg.mono (hL.mono hi.le le_rfl) subset_rfl
  refine ⟨?_, ?_⟩
  · rw [hst]
    exact hv.of_wAgree hc hloop hc' (hL.stage_subset i hi.le) (stage_closed n)
      (by rw [← hst]; exact stage_closed n) hAgi hα₀C hδC hαT hαδ hEx
  · rw [hLv]
    have hsub : L (i + 1) ⊆ L m := hL.mono hi le_rfl
    exact (clo_congr_w (clo_closed _) (subset_clo _) (hAg.mono (hLv ▸ hsub) subset_rfl)
      (fun v hv => hC v (hsub (hLv ▸ hv)))).symm

end GoldbergSeymour

-- Source module GoldbergSeymour.StageCollapse
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Degenerate towers and the count of missing colours

The connecting colours `δ` of a tower of stages are arbitrary, so a stage may fail to grow
(`stage (i + 1) = stage i`). Such a tower equals the tower of `δ ∘ skipAt i` with one stage less
(`stage_skip`), hence levels over a degenerate tower are elementary by the elementarity of the stages
(`levels_elem_of_degenerate`). In a nondegenerate tower stage `j` has at least `7 + 2 j` vertices
(`card_stage_nondeg`), and an elementary set containing the ends of `e` misses at least
`|X| + 2` colours (`card_missSet_ge`): this is the counting behind Jing's Claim 5.5.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}

/-- The colours missing at some vertex of `X`. -/
noncomputable def missSet (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (X : Finset V) :
    Finset (Fin k) :=
  univ.filter fun β => ∃ v ∈ X, Misses ends s c v β

theorem mem_missSet {X : Finset V} {β : Fin k} :
    β ∈ missSet ends s c X ↔ ∃ v ∈ X, Misses ends s c v β := by
  simp [missSet]

theorem missSet_mono {X Y : Finset V} (h : X ⊆ Y) : missSet ends s c X ⊆ missSet ends s c Y := by
  intro β hβ
  obtain ⟨v, hv, hm⟩ := mem_missSet.mp hβ
  exact mem_missSet.mpr ⟨v, h hv, hm⟩

/-- An elementary set containing both ends of `e` misses at least `|X| + 2` colours. -/
theorem card_missSet_ge [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (he : e ∉ s) {X : Finset V}
    (hel : Elementary ends s c X) (hends : endsSet ends e ⊆ X) :
    X.card + 2 ≤ (missSet ends s c X).card := by
  let M : V → Finset (Fin k) := fun v => univ.filter (Misses ends s c v)
  have hdisj : (X : Set V).PairwiseDisjoint M := by
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro γ hγa hγb
    simp only [M, mem_filter, mem_univ, true_and] at hγa hγb
    exact hel a ha b hb hab γ hγa hγb
  have heq : missSet ends s c X = X.biUnion M := by
    ext β
    simp only [mem_missSet, mem_biUnion, M, mem_filter, mem_univ, true_and]
  rw [heq, card_biUnion hdisj]
  have hu : (ends e).1 ∈ X := hends (by simp [endsSet])
  have hv : (ends e).2 ∈ X := hends (by simp [endsSet])
  have hne := hloop e
  have hle : ∀ v ∈ X, (1 + (if v = (ends e).1 then 1 else 0) + (if v = (ends e).2 then 1 else 0))
      ≤ (M v).card := by
    intro v _
    by_cases h1 : v = (ends e).1
    · have h2 : v ≠ (ends e).2 := fun h => hne (h1.symm.trans h)
      have := two_le_card_misses_of_incident (s := s) (c := c) hdeg he
        (x := v) (Or.inl h1.symm)
      simp only [if_pos h1, if_neg h2]
      exact this
    · by_cases h2 : v = (ends e).2
      · have := two_le_card_misses_of_incident (s := s) (c := c) hdeg he
          (x := v) (Or.inr h2.symm)
        simp only [if_neg h1, if_pos h2]
        exact this
      · have := one_le_card_misses (s := s) (c := c) hdeg v
        simp only [if_neg h1, if_neg h2]
        exact this
  have hsum := Finset.sum_le_sum hle
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' X (ends e).1,
    Finset.sum_ite_eq' X (ends e).2, if_pos hu, if_pos hv] at hsum
  simp only [sum_const, smul_eq_mul, mul_one] at hsum
  omega

/-! ### Degenerate towers -/

theorem stage_congr_delta {δ' : ℕ → Fin k} :
    ∀ j, (∀ i < j, δ i = δ' i) → stage ends s c e α₀ δ j = stage ends s c e α₀ δ' j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro h
    rw [stage_succ, stage_succ, ih (fun i hi => h i (by omega)), h j (by omega)]

/-- Skip the index `i`. -/
def skipAt (i j : ℕ) : ℕ := if j < i then j else j + 1

/-- **A tower with a stage that does not grow** is the tower of the connecting colours with that
index skipped. -/
theorem stage_skip {i : ℕ}
    (h : stage ends s c e α₀ δ (i + 1) = stage ends s c e α₀ δ i) :
    ∀ j, i ≤ j →
      stage ends s c e α₀ (fun t => δ (skipAt i t)) j = stage ends s c e α₀ δ (j + 1) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    rw [h]
    exact stage_congr_delta i fun t ht => by simp [skipAt, ht]
  | succ j hj ih =>
    rw [stage_succ, ih, stage_succ (δ := δ) (j + 1)]
    have : skipAt i j = j + 1 := by simp [skipAt]; omega
    rw [this]

/-- Every stage up to `n` is strictly larger than the previous one. -/
def Nondeg (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (e : ι) (α₀ : Fin k)
    (δ : ℕ → Fin k) (n : ℕ) : Prop :=
  ∀ i < n, stage ends s c e α₀ δ (i + 1) ≠ stage ends s c e α₀ δ i

/-- In a nondegenerate tower, stage `j` has at least `7 + 2 j` vertices. -/
theorem card_stage_nondeg [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hc : ProperOn ends s c) (hα : MissEnd ends s c e α₀)
    (h7 : 7 ≤ (clo ends s c (endsSet ends e)).card) (hnd : Nondeg ends s c e α₀ δ n) :
    ∀ j ≤ n, 7 + 2 * j ≤ (stage ends s c e α₀ δ j).card := by
  have hodd : ∀ j ≤ n, Odd (stage ends s c e α₀ δ j).card := by
    intro j hj
    obtain ⟨z, hz, hzα⟩ := hα.exists_mem (δ := δ) j
    exact odd_card_of_closed hloop hc (stage_closed j)
      (elementary_stage hloop hdeg hno he hNB hc (Adm.of_pos hα h7) hj) hz hzα
  intro j
  induction j with
  | zero => intro _; exact h7
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have hss : stage ends s c e α₀ δ j ⊂ stage ends s c e α₀ δ (j + 1) :=
      (stage_subset_succ j).ssubset_of_ne (hnd j (by omega)).symm
    have hlt := card_lt_card hss
    obtain ⟨a, ha⟩ := hodd j (by omega)
    obtain ⟨b, hb⟩ := hodd (j + 1) hj
    omega

variable {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}

/-- Levels over stage `N + 1` of a tower with a stage `i ≤ N` that does not grow are levels over
stage `N` of the tower with the index `i` skipped. -/
theorem IsLevels.of_degenerate {N i : ℕ} (hi : i ≤ N)
    (h : stage ends s c e α₀ δ (i + 1) = stage ends s c e α₀ δ i)
    (hL : IsLevels ends s c e α₀ δ (N + 1) L w m) :
    IsLevels ends s c e α₀ (fun t => δ (skipAt i t)) N L w m := by
  have hst := stage_skip h N hi
  have hd : skipAt i N = N + 1 := by simp [skipAt]; omega
  refine ⟨by rw [hst]; exact hL.1, fun t ht => ?_⟩
  have h2 := hL.2 t ht
  show EarStep ends s c α₀ (δ (skipAt i N)) _ _ _ ∧ _
  rw [hd, hst]
  exact h2

/-- **Levels over a degenerate tower are elementary** by the elementarity of the stages. -/
theorem levels_elem_of_degenerate {N i : ℕ} (hNB : NoBad ends s e k (N + 1))
    (hc : ProperOn ends s c) (hα : MissEnd ends s c e α₀)
    (h7 : 7 ≤ (clo ends s c (endsSet ends e)).card) (hi : i ≤ N)
    (h : stage ends s c e α₀ δ (i + 1) = stage ends s c e α₀ δ i)
    (hL : IsLevels ends s c e α₀ δ (N + 1) L w m) : Elementary ends s c (L m) := by
  have hel := hNB c α₀ (fun t => δ (skipAt i t)) hc (N + 1) (by omega) le_rfl hα h7
  have hsub := (hL.of_degenerate hi h).subset_stage_succ m le_rfl
  exact fun x hx y hy => hel x (hsub hx) y (hsub hy)

end GoldbergSeymour

-- Source module GoldbergSeymour.Hier
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Hierarchies over a level (Jing's Definition 5)

Over a base `B` (a level `L m`, closed and elementary) we grow a tree sequence
`y 1, f 1, y 2, f 2, …`: `TV B y i = B ∪ {y 1, …, y i}`. A *hierarchy* cuts the sequence at
breakpoints `pb 0 = 0 < pb 1 < ⋯ < pb q ≤ P` into levels `U_j = TV (pb j)`; for every dangerous
colour `d` (a connecting colour in `Dn`) not yet missing in `U_j` there is a reserved set `Γ j d`
of two colours missing in `U_j`.

* `IsLvl … a b G`: the part of the sequence between `a` and `b` is grown by TAA over `TV a`, and
  a colour of `G d` (`d` dangerous at `TV a`) is only used on an edge after `d` became missing
  (Definition 5 (i)); `G` satisfies the size and disjointness conditions (Definition 5 (ii)).
* `IsLow … q`: levels `0, …, q - 1` are levels in this sense, `U_{j+1}` is closed up to the
  colours reserved by `Γ j` for the colours still dangerous at `U_{j+1}` (Definition 5 (iv)), and
  new reserved colours are missing at new vertices (Definition 5 (iii)). This is Jing's
  "`T_{n,q}` has a good hierarchy of `q - 1` levels up to itself".
* `IsHier … q P`: `IsLow … q` together with a top level from `pb q` to `P`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {B : Finset V} {y : ℕ → V} {f : ℕ → ι}

/-! ### The vertex sets of a tree sequence -/

/-- The base together with the first `i` tree vertices. -/
def TV (B : Finset V) (y : ℕ → V) (i : ℕ) : Finset V := B ∪ (Icc 1 i).image y

theorem mem_TV {i : ℕ} {v : V} : v ∈ TV B y i ↔ v ∈ B ∨ ∃ j, 1 ≤ j ∧ j ≤ i ∧ y j = v := by
  simp only [TV, mem_union, mem_image, mem_Icc]
  constructor
  · rintro (h | ⟨j, ⟨h1, h2⟩, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, h1, h2, h3⟩
  · rintro (h | ⟨j, h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, ⟨h1, h2⟩, h3⟩

theorem TV_zero : TV B y 0 = B := by
  ext v; rw [mem_TV]
  constructor
  · rintro (h | ⟨j, h1, h2, -⟩)
    · exact h
    · omega
  · exact Or.inl

theorem base_subset_TV (i : ℕ) : B ⊆ TV B y i := fun _ h => mem_TV.mpr (Or.inl h)

theorem TV_mono {i j : ℕ} (h : i ≤ j) : TV B y i ⊆ TV B y j := by
  intro v hv
  rcases mem_TV.mp hv with h' | ⟨l, h1, h2, h3⟩
  · exact mem_TV.mpr (Or.inl h')
  · exact mem_TV.mpr (Or.inr ⟨l, h1, by omega, h3⟩)

theorem mem_TV_self {i j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ i) : y j ∈ TV B y i :=
  mem_TV.mpr (Or.inr ⟨j, h1, hj, rfl⟩)

theorem TV_succ (i : ℕ) : TV B y (i + 1) = insert (y (i + 1)) (TV B y i) := by
  ext v
  rw [mem_insert, mem_TV, mem_TV]
  constructor
  · rintro (h | ⟨j, h1, h2, h3⟩)
    · exact Or.inr (Or.inl h)
    · rcases Nat.eq_or_lt_of_le h2 with rfl | h2'
      · exact Or.inl h3.symm
      · exact Or.inr (Or.inr ⟨j, h1, by omega, h3⟩)
  · rintro (rfl | h | ⟨j, h1, h2, h3⟩)
    · exact Or.inr ⟨i + 1, by omega, le_rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, h1, by omega, h3⟩

/-! ### Dangerous colours and reserved colours -/

/-- The colour `d ∈ Dn` is still dangerous at `X`: it is missing nowhere in `X`. -/
def Dang (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (Dn : Finset (Fin k))
    (X : Finset V) (d : Fin k) : Prop :=
  d ∈ Dn ∧ ∀ v ∈ X, ¬ Misses ends s c v d

variable {Dn : Finset (Fin k)} {G : Fin k → Finset (Fin k)} {X Y : Finset V} {d x : Fin k}

theorem Dang.mono (h : Dang ends s c Dn Y d) (hXY : X ⊆ Y) : Dang ends s c Dn X d :=
  ⟨h.1, fun v hv => h.2 v (hXY hv)⟩

/-- The colour `x` is reserved by `G` for a colour that is still dangerous at `X`. -/
def GamOf (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (Dn : Finset (Fin k))
    (G : Fin k → Finset (Fin k)) (X : Finset V) (x : Fin k) : Prop :=
  ∃ d, Dang ends s c Dn X d ∧ x ∈ G d

theorem GamOf.mono (h : GamOf ends s c Dn G Y x) (hXY : X ⊆ Y) : GamOf ends s c Dn G X x := by
  obtain ⟨d, hd, hx⟩ := h
  exact ⟨d, hd.mono hXY, hx⟩

/-- `X` is closed for all colours missing in `X`, except those reserved by `G` for the colours
still dangerous at `X` (Jing's `C⁻`-closed). -/
def GClosed (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (Dn : Finset (Fin k))
    (G : Fin k → Finset (Fin k)) (X : Finset V) : Prop :=
  ∀ g ∈ s, IsBoundary ends X g → (∃ v ∈ X, Misses ends s c v (c g)) →
    GamOf ends s c Dn G X (c g)

/-! ### Levels and hierarchies -/

/-- One level of a hierarchy: the tree sequence between `a` and `b`, grown by TAA over `TV a`,
with the reserved sets `G`. -/
structure IsLvl (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α₀ γ : Fin k)
    (Dn : Finset (Fin k)) (B : Finset V) (y : ℕ → V) (f : ℕ → ι) (a b : ℕ)
    (G : Fin k → Finset (Fin k)) : Prop where
  le : a ≤ b
  gsub : ∀ d, Dang ends s c Dn (TV B y a) d → ∀ x ∈ G d,
    x ≠ α₀ ∧ x ≠ γ ∧ ∃ v ∈ TV B y a, Misses ends s c v x
  gcard : ∀ d, Dang ends s c Dn (TV B y a) d → (G d).card = 2
  gdisj : ∀ d d', Dang ends s c Dn (TV B y a) d → Dang ends s c Dn (TV B y a) d' → d ≠ d' →
    Disjoint (G d) (G d')
  mem : ∀ i, a < i → i ≤ b → f i ∈ s
  new : ∀ i, a < i → i ≤ b → y i ∉ TV B y (i - 1)
  joins : ∀ i, a < i → i ≤ b → ∃ u ∈ TV B y (i - 1), Joins ends (f i) (y i) u
  taa : ∀ i, a < i → i ≤ b → 2 ≤ i → ∃ v ∈ TV B y (i - 1), Misses ends s c v (c (f i))
  use : ∀ i, a < i → i ≤ b → ∀ d, Dang ends s c Dn (TV B y a) d → c (f i) ∈ G d →
    ∃ v ∈ TV B y (i - 1), Misses ends s c v d

/-- New reserved colours are missing at new vertices (Definition 5 (iii)). -/
def Fresh (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (Dn : Finset (Fin k))
    (G G' : Fin k → Finset (Fin k)) (X X' : Finset V) : Prop :=
  ∀ x, GamOf ends s c Dn G' X' x →
    GamOf ends s c Dn G X x ∨ ∃ v ∈ X', v ∉ X ∧ Misses ends s c v x

/-- The levels below `U_q = TV (pb q)`: Jing's "`T_{n,q}` has a good hierarchy of `q - 1` levels
up to itself". -/
structure IsLow (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α₀ γ : Fin k)
    (Dn : Finset (Fin k)) (B : Finset V) (y : ℕ → V) (f : ℕ → ι) (pb : ℕ → ℕ)
    (Γ : ℕ → Fin k → Finset (Fin k)) (q : ℕ) : Prop where
  zero : pb 0 = 0
  lt : ∀ j < q, pb j < pb (j + 1)
  lvl : ∀ j < q, IsLvl ends s c α₀ γ Dn B y f (pb j) (pb (j + 1)) (Γ j)
  closed : ∀ j < q, GClosed ends s c Dn (Γ j) (TV B y (pb (j + 1)))
  fresh : ∀ j, j + 1 < q → Fresh ends s c Dn (Γ j) (Γ (j + 1)) (TV B y (pb j))
    (TV B y (pb (j + 1)))

/-- A hierarchy with `q` levels and top `P` (Jing's good hierarchy, Definition 5). -/
structure IsHier (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α₀ γ : Fin k)
    (Dn : Finset (Fin k)) (B : Finset V) (y : ℕ → V) (f : ℕ → ι) (pb : ℕ → ℕ)
    (Γ : ℕ → Fin k → Finset (Fin k)) (q P : ℕ) : Prop where
  low : IsLow ends s c α₀ γ Dn B y f pb Γ q
  top : IsLvl ends s c α₀ γ Dn B y f (pb q) P (Γ q)
  fresh : ∀ j, j + 1 = q → Fresh ends s c Dn (Γ j) (Γ (j + 1)) (TV B y (pb j))
    (TV B y (pb (j + 1)))

variable {α₀ γ : Fin k} {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

theorem IsLow.mono (h : IsLow ends s c α₀ γ Dn B y f pb Γ q) {q' : ℕ} (hq : q' ≤ q) :
    IsLow ends s c α₀ γ Dn B y f pb Γ q' :=
  ⟨h.zero, fun j hj => h.lt j (by omega), fun j hj => h.lvl j (by omega),
    fun j hj => h.closed j (by omega), fun j hj => h.fresh j (by omega)⟩

theorem IsLow.pb_mono (h : IsLow ends s c α₀ γ Dn B y f pb Γ q) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ q → pb i ≤ pb j := by
  intro i j hij
  induction hij with
  | refl => intro _; exact le_rfl
  | step _ ih => intro hj; exact (ih (by omega)).trans (h.lt _ (by omega)).le

/-- The levels below `q + 1` form a hierarchy with `q` levels and top `pb (q + 1)`. -/
theorem IsLow.isHier (h : IsLow ends s c α₀ γ Dn B y f pb Γ (q + 1)) :
    IsHier ends s c α₀ γ Dn B y f pb Γ q (pb (q + 1)) :=
  ⟨h.mono (Nat.le_succ q), h.lvl q (Nat.lt_succ_self q),
    fun j hj => h.fresh j (by omega)⟩

/-- A hierarchy whose top set is closed up to the reserved colours gives the next `IsLow`. -/
theorem IsHier.isLow (h : IsHier ends s c α₀ γ Dn B y f pb Γ q P) (hP : pb (q + 1) = P)
    (hlt : pb q < P) (hcl : GClosed ends s c Dn (Γ q) (TV B y P)) :
    IsLow ends s c α₀ γ Dn B y f pb Γ (q + 1) := by
  refine ⟨h.low.zero, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · exact h.low.lt j hj'
    · rw [hP]; exact hlt
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · exact h.low.lvl j hj'
    · rw [hP]; exact h.top
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · exact h.low.closed j hj'
    · rw [hP]; exact hcl
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
    · exact h.low.fresh j hj'
    · exact h.fresh j hj'

/-- Reserved colours of a level are different from `α₀` and `γ`, and missing in its base. -/
theorem IsLvl.gamOf {a b : ℕ} (h : IsLvl ends s c α₀ γ Dn B y f a b G)
    (hx : GamOf ends s c Dn G (TV B y a) x) :
    x ≠ α₀ ∧ x ≠ γ ∧ ∃ v ∈ TV B y a, Misses ends s c v x := by
  obtain ⟨d, hd, hxd⟩ := hx
  exact h.gsub d hd x hxd

/-- **Jing's Claim 5.3 (a)** in general form: a colour missing in `U_{j+1}` that is not reserved
by `Γ j` for a colour still dangerous at `U_{j+1}` is closed for `U_{j+1}`. -/
theorem IsLow.closed_of_not_gamOf (h : IsLow ends s c α₀ γ Dn B y f pb Γ q) {j : ℕ}
    (hj : j < q) (hx : ∃ v ∈ TV B y (pb (j + 1)), Misses ends s c v x)
    (hnot : ¬ GamOf ends s c Dn (Γ j) (TV B y (pb (j + 1))) x) :
    ∀ g ∈ s, IsBoundary ends (TV B y (pb (j + 1))) g → c g ≠ x := by
  intro g hg hb hcg
  exact hnot (hcg ▸ h.closed j hj g hg hb (hcg ▸ hx))

/-- A colour missing in the base `B` and different from all reserved colours is closed for every
level `U_j`, `j ≤ q` (used for `α₀` and `γ`). -/
theorem IsLow.closed_of_base (h : IsLow ends s c α₀ γ Dn B y f pb Γ q)
    (hB : Closed ends s c B) (hx : ∃ v ∈ B, Misses ends s c v x)
    (hnot : ∀ j < q, ¬ GamOf ends s c Dn (Γ j) (TV B y (pb j)) x) {j : ℕ} (hj : j ≤ q) :
    ∀ g ∈ s, IsBoundary ends (TV B y (pb j)) g → c g ≠ x := by
  obtain ⟨v, hv, hm⟩ := hx
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · rw [h.zero, TV_zero]
    intro g hg hb hcg
    exact hB g hg hb v hv (hcg ▸ hm)
  · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact h.closed_of_not_gamOf (by omega) ⟨v, base_subset_TV _ hv, hm⟩
      (fun hG => hnot j (by omega) (hG.mono (TV_mono (h.lt j (by omega)).le)))

/-- `α₀` is closed for every level. -/
theorem IsLow.closed_α₀ (h : IsLow ends s c α₀ γ Dn B y f pb Γ q)
    (hB : Closed ends s c B) (hx : ∃ v ∈ B, Misses ends s c v α₀) {j : ℕ} (hj : j ≤ q) :
    ∀ g ∈ s, IsBoundary ends (TV B y (pb j)) g → c g ≠ α₀ :=
  h.closed_of_base hB hx (fun j hj hG => ((h.lvl j hj).gamOf hG).1 rfl) hj

/-- `γ` is closed for every level. -/
theorem IsLow.closed_γ (h : IsLow ends s c α₀ γ Dn B y f pb Γ q)
    (hB : Closed ends s c B) (hx : ∃ v ∈ B, Misses ends s c v γ) {j : ℕ} (hj : j ≤ q) :
    ∀ g ∈ s, IsBoundary ends (TV B y (pb j)) g → c g ≠ γ :=
  h.closed_of_base hB hx (fun j hj hG => ((h.lvl j hj).gamOf hG).2.1 rfl) hj

end GoldbergSeymour

-- Source module GoldbergSeymour.HierKempe
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Hierarchies under a change of colouring

Transfer lemmas for the hierarchy structures of `Hier.lean` (Jing's Claim 5.2 and Remark 4):

* `IsLvl.congr`, `Fresh.congr`: a level only depends on the colours of its tree edges and on the
  missing colours at its vertices.
* `GClosed.kempe`: closedness up to reserved colours survives a Kempe change on `α`, `β` that
  keeps the missing colours, provided the chain avoids the set or `α`, `β` are reserved (or not
  missing) there.
* `IsLow.kempe`: the levels below `U_q` survive such a Kempe change.
* `wAgree_kempeSwap`: a Kempe change on two colours outside `Cs` weakly agrees with the original
  colouring on the colours of `Cs`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c c' : ι → Fin k} {B : Finset V} {y : ℕ → V} {f : ℕ → ι} {Dn : Finset (Fin k)}
  {G : Fin k → Finset (Fin k)} {X : Finset V} {α₀ γ : Fin k} {pb : ℕ → ℕ}
  {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

theorem dang_congr (hm : ∀ v ∈ X, ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) {d : Fin k} :
    Dang ends s c' Dn X d ↔ Dang ends s c Dn X d :=
  and_congr Iff.rfl (forall₂_congr fun v hv => not_congr (hm v hv d))

theorem gamOf_congr (hm : ∀ v ∈ X, ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) {x : Fin k} :
    GamOf ends s c' Dn G X x ↔ GamOf ends s c Dn G X x :=
  exists_congr fun _ => and_congr (dang_congr hm) Iff.rfl

/-- A level only depends on the colours of its tree edges and the missing colours at the
vertices before its last one. -/
theorem IsLvl.congr {a b t : ℕ} (h : IsLvl ends s c α₀ γ Dn B y f a b G) (hat : a ≤ t)
    (hbt : b ≤ t + 1)
    (hm : ∀ v ∈ TV B y t, ∀ d, Misses ends s c' v d ↔ Misses ends s c v d)
    (he : ∀ i, a < i → i ≤ b → c' (f i) = c (f i)) :
    IsLvl ends s c' α₀ γ Dn B y f a b G := by
  have hma : ∀ v ∈ TV B y a, ∀ d, Misses ends s c' v d ↔ Misses ends s c v d :=
    fun v hv => hm v (TV_mono hat hv)
  have hD : ∀ d, Dang ends s c' Dn (TV B y a) d ↔ Dang ends s c Dn (TV B y a) d :=
    fun d => dang_congr hma
  refine ⟨h.le, ?_, ?_, ?_, h.mem, h.new, h.joins, ?_, ?_⟩
  · intro d hd x hx
    obtain ⟨h1, h2, v, hv, hmv⟩ := h.gsub d ((hD d).mp hd) x hx
    exact ⟨h1, h2, v, hv, (hma v hv x).mpr hmv⟩
  · exact fun d hd => h.gcard d ((hD d).mp hd)
  · exact fun d d' hd hd' => h.gdisj d d' ((hD d).mp hd) ((hD d').mp hd')
  · intro i hai hib h2
    obtain ⟨v, hv, hmv⟩ := h.taa i hai hib h2
    rw [he i hai hib]
    exact ⟨v, hv, (hm v (TV_mono (by omega) hv) _).mpr hmv⟩
  · intro i hai hib d hd hG
    rw [he i hai hib] at hG
    obtain ⟨v, hv, hmv⟩ := h.use i hai hib d ((hD d).mp hd) hG
    exact ⟨v, hv, (hm v (TV_mono (by omega) hv) _).mpr hmv⟩

theorem Fresh.congr {G' : Fin k → Finset (Fin k)} {X' : Finset V}
    (h : Fresh ends s c Dn G G' X X') (hXX : X ⊆ X')
    (hm : ∀ v ∈ X', ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) :
    Fresh ends s c' Dn G G' X X' := by
  intro x hx
  rcases h x ((gamOf_congr hm).mp hx) with h1 | ⟨v, hv, hvX, hmv⟩
  · exact Or.inl ((gamOf_congr fun v hv => hm v (hXX hv)).mpr h1)
  · exact Or.inr ⟨v, hv, hvX, (hm v hv x).mpr hmv⟩

/-- A Kempe change does not change the missing colours at a vertex that is outside the chain or
misses neither colour. -/
theorem misses_kempeSwap_of_clean {α β : Fin k} {C : Set V}
    (hK : KempeClosed ends s c α β C) {v : V}
    (hv : v ∈ C → ¬ Misses ends s c v α ∧ ¬ Misses ends s c v β) (d : Fin k) :
    Misses ends s (kempeSwap ends c α β C) v d ↔ Misses ends s c v d := by
  rw [misses_kempeSwap_iff hK]
  by_cases hC : v ∈ C
  · rw [if_pos hC]
    obtain ⟨h1, h2⟩ := hv hC
    by_cases hdα : d = α
    · subst hdα
      rw [Equiv.swap_apply_left]
      exact ⟨fun h => absurd h h2, fun h => absurd h h1⟩
    · by_cases hdβ : d = β
      · subst hdβ
        rw [Equiv.swap_apply_right]
        exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hdα hdβ]
  · rw [if_neg hC]

/-- Closedness up to reserved colours under a Kempe change. -/
theorem GClosed.kempe {α β : Fin k} {C : Set V} (h : GClosed ends s c Dn G X)
    (hK : KempeClosed ends s c α β C)
    (hm : ∀ v ∈ X, v ∈ C → ¬ Misses ends s c v α ∧ ¬ Misses ends s c v β)
    (hor : (∀ v ∈ X, v ∉ C) ∨ ∀ x, (x = α ∨ x = β) → (∃ v ∈ X, Misses ends s c v x) →
      GamOf ends s c Dn G X x) :
    GClosed ends s (kempeSwap ends c α β C) Dn G X := by
  have hm' : ∀ v ∈ X, ∀ d, Misses ends s (kempeSwap ends c α β C) v d ↔ Misses ends s c v d :=
    fun v hv d => misses_kempeSwap_of_clean hK (hm v hv) d
  rintro g hg hb ⟨v, hv, hmv⟩
  rw [gamOf_congr hm']
  have hmv' := (hm' v hv _).mp hmv
  by_cases hch : kempeSwap ends c α β C g = c g
  · rw [hch] at hmv' ⊢
    exact h g hg hb ⟨v, hv, hmv'⟩
  · obtain ⟨hcol, hcol', hC1⟩ := kempeSwap_ne_cases hch
    rcases hor with hor | hor
    · exfalso
      unfold IsBoundary at hb
      rcases hb with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact hor _ h1 hC1
      · exact hor _ h2 ((hK g hg hcol).mp hC1)
    · exact hor _ hcol' ⟨v, hv, hmv'⟩

/-- **The levels below `U_q` under a Kempe change** (Jing's Claim 5.2 / Claim 5.7 (i)): the
missing colours on `U_q` and the tree edges are kept, and for every level the chain avoids it or
the two colours are reserved (or not missing) there. -/
theorem IsLow.kempe {α β : Fin k} {C : Set V}
    (h : IsLow ends s c α₀ γ Dn B y f pb Γ q) (hK : KempeClosed ends s c α β C)
    (hm : ∀ v ∈ TV B y (pb q), v ∈ C → ¬ Misses ends s c v α ∧ ¬ Misses ends s c v β)
    (he : ∀ i, 1 ≤ i → i ≤ pb q → kempeSwap ends c α β C (f i) = c (f i))
    (hor : ∀ j < q, (∀ v ∈ TV B y (pb (j + 1)), v ∉ C) ∨
      ∀ x, (x = α ∨ x = β) → (∃ v ∈ TV B y (pb (j + 1)), Misses ends s c v x) →
        GamOf ends s c Dn (Γ j) (TV B y (pb (j + 1))) x) :
    IsLow ends s (kempeSwap ends c α β C) α₀ γ Dn B y f pb Γ q := by
  have hm' : ∀ v ∈ TV B y (pb q), ∀ d,
      Misses ends s (kempeSwap ends c α β C) v d ↔ Misses ends s c v d :=
    fun v hv d => misses_kempeSwap_of_clean hK (hm v hv) d
  refine ⟨h.zero, h.lt, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have hle : pb (j + 1) ≤ pb q := h.pb_mono (i := j + 1) (j := q) (by omega) le_rfl
    exact (h.lvl j hj).congr (t := pb q) ((h.lt j hj).le.trans hle) (by omega) hm'
      (fun i hai hib => he i (by omega) (by omega))
  · have hle : pb (j + 1) ≤ pb q := h.pb_mono (i := j + 1) (j := q) (by omega) le_rfl
    exact (h.closed j hj).kempe hK (fun v hv => hm v (TV_mono hle hv)) (hor j hj)
  · have hle : pb (j + 1) ≤ pb q := h.pb_mono (i := j + 1) (j := q) (by omega) le_rfl
    exact (h.fresh j hj).congr (TV_mono (h.lt j (by omega)).le)
      (fun v hv => hm' v (TV_mono hle hv))

/-- A Kempe change on two colours outside `Cs` weakly agrees with the original colouring. -/
theorem wAgree_kempeSwap {α β : Fin k} {C : Set V} (hK : KempeClosed ends s c α β C)
    {W : Finset V} {Cs : Set (Fin k)} (hα : α ∉ Cs) (hβ : β ∉ Cs)
    (hm : ∀ v ∈ W, v ∈ C → ¬ Misses ends s c v α ∧ ¬ Misses ends s c v β) :
    WAgree ends s c (kempeSwap ends c α β C) W Cs := by
  refine ⟨fun v hv d => (misses_kempeSwap_of_clean hK (hm v hv) d).symm,
    fun i hi v hv hI hC => ?_⟩
  by_contra hne
  obtain ⟨h1, h2, -⟩ := kempeSwap_ne_cases (Ne.symm hne)
  rcases hC with hC | hC
  · rcases h1 with h | h
    · exact hα (h ▸ hC)
    · exact hβ (h ▸ hC)
  · rcases h2 with h | h
    · exact hα (h ▸ hC)
    · exact hβ (h ▸ hC)

end GoldbergSeymour

-- Source module GoldbergSeymour.StageLevelsSwap
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Recolourings that do not touch the colours `α₀`, `δ n`

`SameOn c c' a b`: the two colourings agree on every edge coloured `a` or `b` (under either).
Then `a`/`b` chain paths, exits and missing colours `a`, `b` are the same, so stage `n` has the same
`α₀`/`δ n`-exits and the levels survive (`IsLevels.of_sameOn`). A Kempe swap of two colours both
different from `a` and `b` is `SameOn` (`sameOn_kempeSwap`). In particular a swap of two colours
missing in the last level, outside it, keeps the levels (`IsLevels.swap_out`; Jing, proof of
Lemma 4.1, claim (1)).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}

/-- `c` and `c'` agree on every edge of `s` coloured `a` or `b` under one of them. -/
def SameOn (ends : ι → V × V) (s : Finset ι) (c c' : ι → Fin k) (a b : Fin k) : Prop :=
  ∀ i ∈ s, (c i = a ∨ c i = b ∨ c' i = a ∨ c' i = b) → c i = c' i

variable {c' : ι → Fin k} {a b : Fin k}

theorem SameOn.symm (h : SameOn ends s c c' a b) : SameOn ends s c' c a b :=
  fun i hi hcol => (h i hi (by tauto)).symm

theorem SameOn.misses_iff (h : SameOn ends s c c' a b) (v : V) {d : Fin k} (hd : d = a ∨ d = b) :
    Misses ends s c v d ↔ Misses ends s c' v d := by
  constructor
  · intro hm i hi hI hci
    have heq := h i hi (by rcases hd with rfl | rfl <;> tauto)
    exact hm i hi hI (heq.trans hci)
  · intro hm i hi hI hci
    have heq := h i hi (by rcases hd with rfl | rfl <;> tauto)
    exact hm i hi hI (heq.symm.trans hci)

theorem SameOn.missAB (h : SameOn ends s c c' a b) {v : V} (hv : MissAB ends s c a b v) :
    MissAB ends s c' a b v := by
  rcases hv with hv | hv
  · exact Or.inl ((h.misses_iff v (Or.inl rfl)).mp hv)
  · exact Or.inr ((h.misses_iff v (Or.inr rfl)).mp hv)

theorem IsChainPath.of_sameOn (h : SameOn ends s c c' a b) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c a b x g m) : IsChainPath ends s c' a b x g m where
  inj := hP.inj
  mem := hP.mem
  col l h1 h2 := by
    have hcol := hP.col l h1 h2
    rw [← h _ (hP.mem l h1 h2) (by tauto)]; exact hcol
  joins := hP.joins

theorem IsExit.of_sameOn (h : SameOn ends s c c' a b) {X : Finset V} {x : ℕ → V} {g : ℕ → ι}
    {m : ℕ} (hE : IsExit ends s c a b X x g m) : IsExit ends s c' a b X x g m :=
  ⟨hE.one_le, hE.path.of_sameOn h, hE.start, hE.out, h.missAB hE.last⟩

/-- A Kempe swap of two colours different from `a` and `b` is `SameOn` for `a`, `b`. -/
theorem sameOn_kempeSwap {α γ : Fin k} (C : Set V) (ha : a ≠ α) (ha' : a ≠ γ) (hb : b ≠ α)
    (hb' : b ≠ γ) : SameOn ends s c (kempeSwap ends c α γ C) a b := by
  intro i _ hcol
  by_cases hc : c i = α ∨ c i = γ
  · exfalso
    have hnew : kempeSwap ends c α γ C i = α ∨ kempeSwap ends c α γ C i = γ := by
      rw [kempeSwap_mem_or hc]
      split_ifs
      · rcases hc with h | h
        · right; rw [h, Equiv.swap_apply_left]
        · left; rw [h, Equiv.swap_apply_right]
      · exact hc
    rcases hc with h | h <;> rcases hnew with h2 | h2 <;> rcases hcol with h3 | h3 | h3 | h3 <;>
      simp_all
  · push Not at hc
    exact (kempeSwap_eq_of_ne hc.1 hc.2).symm

variable {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}

/-- **Levels survive recolourings keeping the last level and the colours `α₀`, `δ n`.** -/
theorem IsLevels.of_sameOn (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hc' : ProperOn ends s c') (hL : IsLevels ends s c e α₀ δ n L w m)
    (hst : stage ends s c' e α₀ δ n = stage ends s c e α₀ δ n)
    (hAg : AgreeAt ends s c c' (L m))
    (hαT : ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α₀) (hαδ : α₀ ≠ δ n)
    (hS : SameOn ends s c c' α₀ (δ n)) : IsLevels ends s c' e α₀ δ n L w m :=
  hL.of_agree hc hloop hc' hst hAg hαT hαδ fun y h M hE => ⟨y, h, M, hE.of_sameOn hS.symm, rfl⟩

/-- **A swap outside the last level of two colours missing in it, both different from `α₀` and
`δ n`, keeps the levels** (and stage `n`). -/
theorem IsLevels.swap_out (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hadm : Adm ends s e c α₀ n)
    (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hαT : ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α₀) (hαδ : α₀ ≠ δ n)
    {α γ : Fin k} {z₁ z₂ : V} (hz₁ : z₁ ∈ L m) (hz₂ : z₂ ∈ L m) (hα : Misses ends s c z₁ α)
    (hγ : Misses ends s c z₂ γ) (h1 : α₀ ≠ α) (h2 : α₀ ≠ γ) (h3 : δ n ≠ α) (h4 : δ n ≠ γ) :
    IsLevels ends s (kempeSwap ends c α γ {u | u ∉ L m}) e α₀ δ n L w m ∧
      stage ends s (kempeSwap ends c α γ {u | u ∉ L m}) e α₀ δ n = stage ends s c e α₀ δ n := by
  have hK : KempeClosed ends s c α γ {u | u ∉ L m} :=
    (hL.closed le_rfl).kempeClosed_compl hz₁ hz₂ hα hγ
  have hAg : AgreeAt ends s c (kempeSwap ends c α γ {u | u ∉ L m}) (L m) :=
    agreeAt_kempeSwap_of_disjoint hK fun v hv h => h hv
  have hst : stage ends s (kempeSwap ends c α γ {u | u ∉ L m}) e α₀ δ n =
      stage ends s c e α₀ δ n :=
    stage_eq_of_agree_adm hc hloop hadm hEU (hAg.mono (hL.stage_subset m le_rfl)) n le_rfl
  exact ⟨hL.of_sameOn hc hloop (hc.kempeSwap hK) hst hAg hαT hαδ
    (sameOn_kempeSwap _ h1 h2 h3 h4), hst⟩

end GoldbergSeymour

-- Source module GoldbergSeymour.ColClosed
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Sets closed for single colours

A level of a hierarchy is not closed, but it is closed for some colours (no boundary edge has
that colour). The lemmas on exterior interchanges (`StageSwapOut.lean`, `IsExit.swap_out`) are
proved here from colourwise closedness: the complement of a set closed for `p` and `q` is a union
of `p`/`q`-chains (`kempeClosed_compl_of_colClosed`), and that is all the interchange needs.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {T : Finset V} {p q : Fin k}

omit [Fintype V] in
/-- The complement of a set that is closed for the colours `p` and `q` is a union of
`p`/`q`-chains. -/
theorem kempeClosed_compl_of_colClosed (hp : ∀ g ∈ s, IsBoundary ends T g → c g ≠ p)
    (hq : ∀ g ∈ s, IsBoundary ends T g → c g ≠ q) :
    KempeClosed ends s c p q {v | v ∉ T} := by
  intro i hi hcol
  show (ends i).1 ∉ T ↔ (ends i).2 ∉ T
  by_contra hne
  have hb : IsBoundary ends T i := by
    unfold IsBoundary
    by_cases h1 : (ends i).1 ∈ T <;> by_cases h2 : (ends i).2 ∈ T
    · exact absurd (iff_of_false (not_not.mpr h1) (not_not.mpr h2)) hne
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (iff_of_true h1 h2) hne
  rcases hcol with h | h
  · exact hp i hi hb h
  · exact hq i hi hb h

/-- On an edge with an end outside `T`, the swap outside `T` acts as `swap p q`. -/
theorem kempeSwap_compl_apply (hK : KempeClosed ends s c p q {v | v ∉ T}) {i : ι} (hi : i ∈ s)
    (h : (ends i).1 ∉ T ∨ (ends i).2 ∉ T) :
    ShannonColouring.kempeSwap ends c p q {v | v ∉ T} i = Equiv.swap p q (c i) := by
  by_cases hcol : c i = p ∨ c i = q
  · have hKi := hK i hi hcol
    have h1 : (ends i).1 ∈ {v | v ∉ T} := by
      rcases h with h | h
      · exact h
      · exact hKi.mpr h
    rw [kempeSwap_mem_or hcol, if_pos h1]
  · rw [kempeSwap_of_not hcol]
    push Not at hcol
    exact (Equiv.swap_apply_of_ne_of_ne hcol.1 hcol.2).symm

theorem Misses.swap_compl (hK : KempeClosed ends s c p q {v | v ∉ T}) {x : V} (hx : x ∉ T)
    {d : Fin k} (h : Misses ends s c x d) :
    Misses ends s (ShannonColouring.kempeSwap ends c p q {v | v ∉ T}) x (Equiv.swap p q d) := by
  have := Misses.kempeSwap_image hK h
  rwa [if_pos (show x ∈ {v | v ∉ T} from hx)] at this

theorem MissAB.swap_compl (hK : KempeClosed ends s c p q {v | v ∉ T}) {x : V} (hx : x ∉ T)
    {a b : Fin k} (h : MissAB ends s c a b x) :
    MissAB ends s (ShannonColouring.kempeSwap ends c p q {v | v ∉ T}) (Equiv.swap p q a)
      (Equiv.swap p q b) x := by
  rcases h with h | h
  · exact Or.inl (Misses.swap_compl hK hx h)
  · exact Or.inr (Misses.swap_compl hK hx h)

theorem IsChainPath.swap_compl (hK : KempeClosed ends s c p q {v | v ∉ T}) {a b : Fin k}
    {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c a b x g m)
    (hout : ∀ l, 1 ≤ l → l ≤ m → (ends (g l)).1 ∉ T ∨ (ends (g l)).2 ∉ T) :
    IsChainPath ends s (ShannonColouring.kempeSwap ends c p q {v | v ∉ T}) (Equiv.swap p q a)
      (Equiv.swap p q b) x g m := by
  refine ⟨hP.inj, hP.mem, fun l h1 h2 => ?_, hP.joins⟩
  rw [kempeSwap_compl_apply hK (hP.mem l h1 h2) (hout l h1 h2)]
  rcases hP.col l h1 h2 with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h])

omit [Fintype V] in
/-- The first edge of an `α`/`β`-exit path of a set closed for `α` has the colour `β`. -/
theorem IsExit.first_colour_of {α β : Fin k} {X : Finset V} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hE : IsExit ends s c α β X x g m) (hα : ∀ g ∈ s, IsBoundary ends X g → c g ≠ α) :
    c (g 1) = β := by
  have hJ := hE.path.joins 1 le_rfl hE.one_le
  have hb : IsBoundary ends X (g 1) := by
    have h1 : x 1 ∉ X := hE.out 1 le_rfl hE.one_le
    have h0 : x 0 ∈ X := hE.start
    unfold IsBoundary
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨h1, h0⟩
    · left; rw [e1, e2]; exact ⟨h0, h1⟩
  rcases hE.path.col 1 le_rfl hE.one_le with h | h
  · exact absurd h (hα _ (hE.path.mem 1 le_rfl hE.one_le) hb)
  · exact h

/-- Swapping `α` and `μ` outside a set closed for both turns `α`/`β` exits into `μ`/`β`
exits. -/
theorem IsExit.swap_compl {X : Finset V} {α β μ : Fin k}
    (hC₁ : KempeClosed ends s c α μ {u | u ∉ X})
    (hα : ∀ g ∈ s, IsBoundary ends X g → c g ≠ α) (hαβ : α ≠ β) (hμβ : μ ≠ β) {x : ℕ → V}
    {g : ℕ → ι} {m : ℕ} (hE : IsExit ends s c α β X x g m) :
    IsExit ends s (ShannonColouring.kempeSwap ends c α μ {u | u ∉ X}) μ β X x g m := by
  have hfirst := hE.first_colour_of hα
  refine ⟨hE.one_le, ⟨hE.path.inj, hE.path.mem, fun l h1 h2 => ?_, hE.path.joins⟩, hE.start,
    hE.out, ?_⟩
  · by_cases hl1 : l = 1
    · subst hl1
      right
      rw [kempeSwap_eq_of_ne (by rw [hfirst]; exact hαβ.symm) (by rw [hfirst]; exact hμβ.symm),
        hfirst]
    · have hJ := hE.path.joins l h1 h2
      have hout : (ends (g l)).1 ∈ {u | u ∉ X} := by
        rcases hJ with ⟨e1, _⟩ | ⟨e1, _⟩
        · rw [e1]; exact hE.out l h1 h2
        · rw [e1]; exact hE.out (l - 1) (by omega) (by omega)
      rcases hE.path.col l h1 h2 with h | h
      · left
        rw [show ShannonColouring.kempeSwap ends c α μ {u | u ∉ X} (g l) = _ from
          kempeSwap_mem_or (Or.inl h), if_pos hout, h, Equiv.swap_apply_left]
      · right
        rw [kempeSwap_eq_of_ne (by rw [h]; exact hαβ.symm) (by rw [h]; exact hμβ.symm), h]
  · have hxm : x m ∈ {u | u ∉ X} := hE.out m hE.one_le le_rfl
    unfold MissAB
    rw [misses_kempeSwap_of_mem_iff hC₁ hxm, misses_kempeSwap_of_mem_iff hC₁ hxm,
      Equiv.swap_apply_right]
    by_cases hαμ : α = μ
    · subst hαμ
      rw [Equiv.swap_self, Equiv.refl_apply]
      exact hE.last
    · rw [Equiv.swap_apply_of_ne_of_ne hαβ.symm hμβ.symm]
      exact hE.last

end GoldbergSeymour

-- Source module GoldbergSeymour.HierBase
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The base of a hierarchy (Jing's `T_n + f_n mod φ` colourings)

`GSCtx` bundles the global hypotheses of the level step. `Base … c … L w m` says that the fixed
sets `L 0, …, L m` are levels over stage `n` for the colouring `c` and that `w m` is the vertex
of an ear step over `L m`: this is Jing's "`c` is a `T_n + f_n` mod `φ` colouring" for the base
`B = L m` and the connecting edge into `w m`.

`Base.of_wAgree` is Jing's (A2.5): a colouring that weakly agrees with `c` at `L m` (on the
colours missing in `L m` and the connecting colours) and creates no exit of stage `n` at a new
start is again a base colouring. `Base.kempe_out` and `Base.kempe_same` are the two Kempe-change
instances used in Statement A.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c c' : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}

/-- The global hypotheses of the level step over stage `n`. -/
structure GSCtx (ends : ι → V × V) (s : Finset ι) (e : ι) (k n : ℕ) : Prop where
  hloop : ∀ i, (ends i).1 ≠ (ends i).2
  hdeg : ∀ v, degree ends v + 1 ≤ k
  hno : NoExt ends s e k
  he : e ∉ s
  hNB : NoBad ends s e k n

theorem GSCtx.exitUniq (G : GSCtx ends s e k n) {i : ℕ} (hi : i ≤ n) : ExitUniq ends s e k i :=
  exitUniq_of_noBad G.hloop G.hdeg G.hno G.he i (G.hNB.mono hi)

/-- `c` is a base colouring: `L 0, …, L m` are levels over stage `n` and `w m` is the vertex of
an ear step over `L m`; moreover the reserved colour `γ ≠ α₀` is missing at the first end of `e`
and the tower of stages is nondegenerate. -/
structure Base (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (e : ι) (α₀ γ : Fin k)
    (δ : ℕ → Fin k) (n : ℕ) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ) : Prop where
  proper : ProperOn ends s c
  miss : MissEnd ends s c e α₀
  seven : 7 ≤ (clo ends s c (endsSet ends e)).card
  lev : IsLevels ends s c e α₀ δ n L w m
  ear : EarStep ends s c α₀ (δ n) (stage ends s c e α₀ δ n) (L m) (w m)
  gmiss : Misses ends s c (ends e).1 γ
  gne : γ ≠ α₀
  nd : Nondeg ends s c e α₀ δ n

omit [Fintype ι] in
theorem Base.adm (h : Base ends s c e α₀ γ δ n L w m) : Adm ends s e c α₀ n :=
  Adm.of_pos h.miss h.seven

omit [Fintype ι] in
theorem Base.stage_sub (h : Base ends s c e α₀ γ δ n L w m) :
    stage ends s c e α₀ δ n ⊆ L m := h.lev.stage_subset m le_rfl

omit [Fintype ι] in
theorem Base.exα (h : Base ends s c e α₀ γ δ n L w m) :
    ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α₀ := h.miss.exists_mem n

omit [Fintype ι] in
theorem Base.exαL (h : Base ends s c e α₀ γ δ n L w m) : ∃ z ∈ L m, Misses ends s c z α₀ := by
  obtain ⟨z, hz, hm⟩ := h.exα
  exact ⟨z, h.stage_sub hz, hm⟩

omit [Fintype ι] in
theorem Base.closed (h : Base ends s c e α₀ γ δ n L w m) : Closed ends s c (L m) :=
  h.lev.closed le_rfl

omit [Fintype ι] in
theorem Base.w_notMem (h : Base ends s c e α₀ γ δ n L w m) : w m ∉ L m := by
  obtain ⟨x, g, M, hP, h0, hM, hint, l, hlM, hseg, hxv, hvL⟩ := h.ear
  exact hvL

omit [Fintype ι] in
/-- There is a `δ n`-coloured edge from `L m` to `w m`. -/
theorem Base.first_edge (h : Base ends s c e α₀ γ δ n L w m) :
    ∃ g ∈ s, ∃ u ∈ L m, Joins ends g (w m) u ∧ c g = δ n := by
  obtain ⟨x, g, M, hP, h0, hM, hint, l, hlM, hseg, hxv, hvL⟩ := h.ear
  obtain ⟨z, hz, hzα⟩ := h.exαL
  have hJ := hP.joins (l + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel, hxv] at hJ
  have hb : IsBoundary ends (L m) (g (l + 1)) := hJ.symm.isBoundary (hseg l le_rfl) hvL
  have hmem := hP.mem (l + 1) (by omega) (by omega)
  refine ⟨g (l + 1), hmem, x l, hseg l le_rfl, hJ, ?_⟩
  rcases hP.col (l + 1) (by omega) (by omega) with h' | h'
  · exact absurd (h' ▸ hzα) (h.closed _ hmem hb z hz)
  · exact h'

omit [Fintype ι] in
theorem Base.ne (h : Base ends s c e α₀ γ δ n L w m) : α₀ ≠ δ n := by
  obtain ⟨g, hg, u, hu, hJ, hcol⟩ := h.first_edge
  obtain ⟨z, hz, hzα⟩ := h.exαL
  intro heq
  exact h.closed g hg (hJ.symm.isBoundary hu h.w_notMem) z hz (by rw [hcol, ← heq]; exact hzα)

omit [Fintype ι] in
/-- The connecting colour `δ n` is missing nowhere in `L m`. -/
theorem Base.delta_not_missing (h : Base ends s c e α₀ γ δ n L w m) :
    ∀ v ∈ L m, ¬ Misses ends s c v (δ n) := by
  obtain ⟨g, hg, u, hu, hJ, hcol⟩ := h.first_edge
  intro v hv hm
  exact h.closed g hg (hJ.symm.isBoundary hu h.w_notMem) v hv (hcol ▸ hm)

omit [Fintype ι] in
theorem Base.exγ (h : Base ends s c e α₀ γ δ n L w m) :
    ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z γ :=
  ⟨(ends e).1, endsSet_subset_stage n (by simp [endsSet]), h.gmiss⟩

omit [Fintype ι] in
theorem Base.exγL (h : Base ends s c e α₀ γ δ n L w m) : ∃ z ∈ L m, Misses ends s c z γ := by
  obtain ⟨z, hz, hm⟩ := h.exγ
  exact ⟨z, h.stage_sub hz, hm⟩

/-- **The count behind Jing's Claim 5.5**: at least `9 + 2 n` colours are missing in `L m`. -/
theorem Base.card_missSet (G : GSCtx ends s e k n) (h : Base ends s c e α₀ γ δ n L w m) :
    9 + 2 * n ≤ (missSet ends s c (L m)).card := by
  have h1 := card_stage_nondeg G.hloop G.hdeg G.hno G.he G.hNB h.proper h.miss h.seven h.nd n
    le_rfl
  have h2 := card_missSet_ge G.hloop G.hdeg G.he
    (elementary_stage G.hloop G.hdeg G.hno G.he G.hNB h.proper h.adm le_rfl)
    (endsSet_subset_stage (ends := ends) (s := s) (c := c) (e := e) (α₀ := α₀) (δ := δ) n)
  have h3 := card_le_card (missSet_mono (ends := ends) (s := s) (c := c) h.stage_sub)
  omega

/-- **Jing's (A2.5) for the base**: weak agreement at `L m` and no exit of stage `n` at a new
start give a base colouring. -/
theorem Base.of_wAgree (G : GSCtx ends s e k n) (hB : Base ends s c e α₀ γ δ n L w m)
    (hc' : ProperOn ends s c') {Cs : Set (Fin k)} (hAg : WAgree ends s c c' (L m) Cs)
    (hC : ∀ v ∈ L m, ∀ β, Misses ends s c v β → β ∈ Cs) (hδC : ∀ i ≤ n, δ i ∈ Cs)
    (hEx : ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ),
      IsExit ends s c' α₀ (δ n) (stage ends s c e α₀ δ n) y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ),
        IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) y₁ h₁ M₁ ∧ y₁ 0 = y 0) :
    Base ends s c' e α₀ γ δ n L w m := by
  obtain ⟨z, hz, hzα⟩ := hB.exα
  have hsub := hB.stage_sub
  have hα₀C : α₀ ∈ Cs := hC z (hsub hz) α₀ hzα
  have hAgS : WAgree ends s c c' (stage ends s c e α₀ δ n) Cs := hAg.mono hsub subset_rfl
  have hCS : ∀ v ∈ stage ends s c e α₀ δ n, ∀ β, Misses ends s c v β → β ∈ Cs :=
    fun v hv => hC v (hsub hv)
  have hst := stage_eq_of_wAgree hB.proper G.hloop hB.adm (fun i hi => G.exitUniq hi.le) hAgS
    hCS hα₀C (fun i hi => hδC i hi.le)
  have hends : endsSet ends e ⊆ stage ends s c e α₀ δ n := endsSet_subset_stage n
  refine ⟨hc', ?_, ?_, ?_, ?_, ?_, hB.gne, ?_⟩
  · rcases hB.miss with h | h
    · exact Or.inl ((hAgS.misses_iff (hends (by simp [endsSet])) α₀).mp h)
    · exact Or.inr ((hAgS.misses_iff (hends (by simp [endsSet])) α₀).mp h)
  · rw [clo_congr_w (stage_closed 0) (endsSet_subset_stage 0)
      (hAgS.mono (stage_mono (Nat.zero_le n)) subset_rfl)
      (fun v hv => hCS v (stage_mono (Nat.zero_le n) hv))]
    exact hB.seven
  · exact hB.lev.of_wAgree hB.proper G.hloop hc' (hst n le_rfl) hAg hC hα₀C (hδC n le_rfl)
      hB.exα hB.ne hEx
  · rw [hst n le_rfl]
    exact hB.ear.of_wAgree hB.proper G.hloop hc' hsub (stage_closed n)
      (by rw [← hst n le_rfl]; exact stage_closed n) hAg hα₀C (hδC n le_rfl) hB.exα hB.ne hEx
  · exact (hAgS.misses_iff (hends (by simp [endsSet])) γ).mp hB.gmiss
  · intro i hi
    rw [hst (i + 1) (by omega), hst i (by omega)]
    exact hB.nd i hi

/-- A Kempe change on a chain disjoint from `L m` that creates no exit of stage `n` at a new
start gives a base colouring. -/
theorem Base.kempe_out (G : GSCtx ends s e k n) (hB : Base ends s c e α₀ γ δ n L w m)
    {α β : Fin k} {C : Set V} (hK : KempeClosed ends s c α β C) (hout : ∀ v ∈ L m, v ∉ C)
    (hEx : ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ),
      IsExit ends s (kempeSwap ends c α β C) α₀ (δ n) (stage ends s c e α₀ δ n) y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ),
        IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) y₁ h₁ M₁ ∧ y₁ 0 = y 0) :
    Base ends s (kempeSwap ends c α β C) e α₀ γ δ n L w m :=
  hB.of_wAgree G (hB.proper.kempeSwap hK)
    ((agreeAt_kempeSwap_of_disjoint hK hout).wAgree Set.univ)
    (fun _ _ _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _) hEx

/-- A Kempe change on two colours that are neither missing in `L m` nor connecting colours gives
a base colouring, even when the chain passes through `L m`. -/
theorem Base.kempe_same (G : GSCtx ends s e k n) (hB : Base ends s c e α₀ γ δ n L w m)
    {α β : Fin k} {C : Set V} (hK : KempeClosed ends s c α β C)
    (hα : ∀ v ∈ L m, ¬ Misses ends s c v α) (hβ : ∀ v ∈ L m, ¬ Misses ends s c v β)
    (hαD : ∀ i ≤ n, δ i ≠ α) (hβD : ∀ i ≤ n, δ i ≠ β) :
    Base ends s (kempeSwap ends c α β C) e α₀ γ δ n L w m := by
  obtain ⟨z, hz, hzα⟩ := hB.exαL
  have hα₀α : α₀ ≠ α := fun h => hα z hz (h ▸ hzα)
  have hα₀β : α₀ ≠ β := fun h => hβ z hz (h ▸ hzα)
  refine hB.of_wAgree G (hB.proper.kempeSwap hK)
    (Cs := {x | (∃ v ∈ L m, Misses ends s c v x) ∨ ∃ i ≤ n, x = δ i})
    (wAgree_kempeSwap hK ?_ ?_ (fun v hv _ => ⟨hα v hv, hβ v hv⟩))
    (fun v hv β hm => Or.inl ⟨v, hv, hm⟩) (fun i hi => Or.inr ⟨i, hi, rfl⟩) ?_
  · rintro (⟨v, hv, hm⟩ | ⟨i, hi, h⟩)
    · exact hα v hv hm
    · exact hαD i hi h.symm
  · rintro (⟨v, hv, hm⟩ | ⟨i, hi, h⟩)
    · exact hβ v hv hm
    · exact hβD i hi h.symm
  · intro y h M hE
    exact ⟨y, h, M, hE.of_sameOn
      (sameOn_kempeSwap C hα₀α hα₀β (hαD n le_rfl) (hβD n le_rfl)).symm, rfl⟩

end GoldbergSeymour

-- Source module GoldbergSeymour.LevelA35
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's Lemma 4.7 (A3.5) over a stage

Let `U` be a closed set containing `T₀ = stage n` in which `δ n` is missing nowhere, `α ≠ α₀` a
colour missing in `U`, and `P` an entire `α`/`β` path disjoint from `U`. Then `T₀` has the same
`α₀`/`δ n` exit vertex under `c / P` as under `c` (`a35_set`).

Proof (Jing): if `α` is not missing in `T₀`, pick `η` missing in `T₀`, `η ∉ {β, α₀}`, and
interchange `α` and `η` outside `U`; `P` becomes an `η`/`β` path disjoint from `T₀`, the
`α₀`/`δ n`-coloured edges are the same, and (A3) for stages (`a3_stage`) applies.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}

set_option maxHeartbeats 2000000 in
/-- **Jing's Lemma 4.7 (A3.5)** for a closed set over stage `n`. -/
theorem a35_set [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ n)
    {z₀ : V} (hz₀ : z₀ ∈ stage ends s c e α₀ δ n) (hz₀α : Misses ends s c z₀ α₀)
    {U : Finset V} (hclU : Closed ends s c U) (hTU : stage ends s c e α₀ δ n ⊆ U)
    (hnoδ : ∀ x ∈ U, ¬ Misses ends s c x (δ n)) {α β : Fin k} {a : V} (ha : a ∈ U)
    (haα : Misses ends s c a α) (hαα₀ : α ≠ α₀) (hαβ : α ≠ β)
    {P : ℕ → V} {Q : ℕ → ι} {MP : ℕ} (hP : IsChainPath ends s c α β P Q MP) (hM1 : 1 ≤ MP)
    (hP0 : MissAB ends s c α β (P 0)) (hPM : MissAB ends s c α β (P MP))
    (hPout : ∀ l ≤ MP, P l ∉ U)
    {E E' : ℕ → V} {Eg Eg' : ℕ → ι} {ME ME' : ℕ}
    (hE : IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) E Eg ME)
    (hE' : IsExit ends s (kempeSwap ends c α β (pathSet P MP)) α₀ (δ n)
      (stage ends s c e α₀ δ n) E' Eg' ME') : E 0 = E' 0 := by
  set T₀ := stage ends s c e α₀ δ n with hT₀def
  have hPT : ∀ l ≤ MP, P l ∉ T₀ := fun l hl h' => hPout l hl (hTU h')
  have hnoδT : ∀ x ∈ T₀, ¬ Misses ends s c x (δ n) := fun x hx => hnoδ x (hTU hx)
  by_cases hαT : ∃ w ∈ T₀, Misses ends s c w α
  · exact a3_stage hloop hdeg hno he hNB le_rfl hc hadm ⟨z₀, hz₀, hz₀α⟩ hnoδT hαT hαα₀ hP hM1 hP0
      hPM hPT hE hE'
  have hαδ : α ≠ δ n := fun h' => hnoδ a ha (h' ▸ haα)
  have helT : Elementary ends s c T₀ := elementary_stage hloop hdeg hno he hNB hc hadm le_rfl
  obtain ⟨η, hηβ, hηα₀, w, hwT, hwη⟩ :=
    exists_missing_avoid hloop hdeg he helT (endsSet_subset_stage n) β α₀
  have hηα : η ≠ α := fun h' => hαT ⟨w, hwT, h' ▸ hwη⟩
  have hηδ : η ≠ δ n := fun h' => hnoδT w hwT (h' ▸ hwη)
  -- interchange `α` and `η` outside `U`
  have hK₁ : KempeClosed ends s c α η {v | v ∉ U} := hclU.kempeClosed_compl ha (hTU hwT) haα hwη
  set c₁ := kempeSwap ends c α η {v | v ∉ U} with hc₁def
  have hc₁ : ProperOn ends s c₁ := hc.kempeSwap hK₁
  have hA₁ : AgreeAt ends s c c₁ U := agreeAt_kempeSwap_of_disjoint hK₁ (fun v hv h => h hv)
  have hA₁T : AgreeAt ends s c c₁ T₀ := hA₁.mono hTU
  have hS₁ : SameOn ends s c c₁ α₀ (δ n) :=
    sameOn_kempeSwap _ hαα₀.symm hηα₀.symm hαδ.symm hηδ.symm
  have hEUall : ∀ i ≤ n, ExitUniq ends s e k i := fun i hi =>
    exitUniq_of_noBad hloop hdeg hno he i (hNB.mono hi)
  have hst₁ : stage ends s c₁ e α₀ δ n = T₀ :=
    stage_eq_of_agree_adm hc hloop hadm (fun i hi => hEUall i hi.le) hA₁T n le_rfl
  have hadm₁ : Adm ends s e c₁ α₀ n := hadm.of_agreeAt hA₁T
  -- `P` under `c₁`
  have hP₁ : IsChainPath ends s c₁ η β P Q MP := by
    have := hP.swap_out hclU ha (hTU hwT) haα hwη
      (hP.out_of_tail (fun l _ h2 => hPout l h2))
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hαβ.symm hηβ.symm] at this
  have hmiss₁ : ∀ x, x ∉ U → MissAB ends s c α β x → MissAB ends s c₁ η β x := by
    intro x hx hm
    have := hm.swap_out hclU ha (hTU hwT) haα hwη hx
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hαβ.symm hηβ.symm] at this
  -- the `α₀`/`δ n`-coloured edges are the same under `c / P` and `c₁ / P`
  have hcmp : ∀ i, kempeSwap ends c α β (pathSet P MP) i =
      kempeSwap ends c₁ η β (pathSet P MP) i ∨
      ((kempeSwap ends c α β (pathSet P MP) i = α ∨ kempeSwap ends c α β (pathSet P MP) i = η) ∧
        (kempeSwap ends c₁ η β (pathSet P MP) i = α ∨
          kempeSwap ends c₁ η β (pathSet P MP) i = η)) := by
    intro i
    by_cases h1 : (ends i).1 ∈ pathSet P MP
    · have h1U : (ends i).1 ∈ {v | v ∉ U} := by
        obtain ⟨l, hl, hl'⟩ := h1
        exact hl' ▸ hPout l hl
      by_cases hia : c i = α
      · left
        have hc₁i : c₁ i = η := by
          show kempeSwap ends c α η {v | v ∉ U} i = η
          rw [kempeSwap_mem_or (Or.inl hia), if_pos h1U, hia, Equiv.swap_apply_left]
        rw [kempeSwap_mem_or (Or.inl hia), if_pos h1, hia, Equiv.swap_apply_left,
          kempeSwap_mem_or (Or.inl hc₁i), if_pos h1, hc₁i, Equiv.swap_apply_left]
      by_cases hib : c i = β
      · right
        have hc₁i : c₁ i = β :=
          (kempeSwap_eq_of_ne (by rw [hib]; exact hαβ.symm) (by rw [hib]; exact hηβ.symm)).trans hib
        refine ⟨Or.inl ?_, Or.inr ?_⟩
        · rw [kempeSwap_mem_or (Or.inr hib), if_pos h1, hib, Equiv.swap_apply_right]
        · rw [kempeSwap_mem_or (Or.inr hc₁i), if_pos h1, hc₁i, Equiv.swap_apply_right]
      by_cases hie : c i = η
      · right
        have hc₁i : c₁ i = α := by
          show kempeSwap ends c α η {v | v ∉ U} i = α
          rw [kempeSwap_mem_or (Or.inr hie), if_pos h1U, hie, Equiv.swap_apply_right]
        refine ⟨Or.inr ?_, Or.inl ?_⟩
        · exact (kempeSwap_eq_of_ne hia hib).trans hie
        · exact (kempeSwap_eq_of_ne (by rw [hc₁i]; exact hηα.symm) (by rw [hc₁i]; exact hαβ)).trans
            hc₁i
      · left
        have hc₁i : c₁ i = c i := kempeSwap_eq_of_ne hia hie
        rw [kempeSwap_eq_of_ne hia hib, kempeSwap_eq_of_ne (by rw [hc₁i]; exact hie)
          (by rw [hc₁i]; exact hib), hc₁i]
    · rw [kempeSwap_of_first_notMem h1, kempeSwap_of_first_notMem h1]
      by_cases hch : c₁ i = c i
      · exact Or.inl hch.symm
      · obtain ⟨h1', h2', -⟩ := kempeSwap_ne_cases hch
        exact Or.inr ⟨h1', h2'⟩
  have hS' : SameOn ends s (kempeSwap ends c α β (pathSet P MP))
      (kempeSwap ends c₁ η β (pathSet P MP)) α₀ (δ n) := by
    intro i _ hcol
    rcases hcmp i with h' | ⟨h1, h2⟩
    · exact h'
    · exfalso
      rcases hcol with h' | h' | h' | h'
      · rcases h1 with h'' | h''
        · exact hαα₀ (h''.symm.trans h')
        · exact hηα₀ (h''.symm.trans h')
      · rcases h1 with h'' | h''
        · exact hαδ (h''.symm.trans h')
        · exact hηδ (h''.symm.trans h')
      · rcases h2 with h'' | h''
        · exact hαα₀ (h''.symm.trans h')
        · exact hηα₀ (h''.symm.trans h')
      · rcases h2 with h'' | h''
        · exact hαδ (h''.symm.trans h')
        · exact hηδ (h''.symm.trans h')
  exact a3_stage (c := c₁) (α := η) (β := β) hloop hdeg hno he hNB le_rfl hc₁ hadm₁
    ⟨z₀, by rw [hst₁]; exact hz₀, (hA₁T.misses_iff hz₀ α₀).mp hz₀α⟩
    (by rw [hst₁]; exact fun x hx h' => hnoδT x hx ((hA₁T.misses_iff hx _).mpr h'))
    ⟨w, by rw [hst₁]; exact hwT, (hA₁T.misses_iff hwT η).mp hwη⟩ hηα₀ hP₁ hM1
    (hmiss₁ _ (hPout 0 (Nat.zero_le _)) hP0) (hmiss₁ _ (hPout MP le_rfl) hPM)
    (by rw [hst₁]; exact hPT) (by rw [hst₁]; exact hE.of_sameOn hS₁)
    (by rw [hst₁]; exact hE'.of_sameOn hS')

end GoldbergSeymour

-- Source module GoldbergSeymour.LevelA35Core
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# (A3.5) for sets closed for two colours

`a35_core` is `a35_set` with the closedness of `U` replaced by what the proof uses: the
complement of `U` is a union of `α`/`η`-chains, where `η` is a given colour missing in stage `n`.
This is the form needed for Jing's Claim 5.4, where `U` is a level of a hierarchy (closed only up
to reserved colours) and `η` is the reserved colour `γ`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {T : Finset V} {p q : Fin k}

set_option maxHeartbeats 2000000 in
/-- **(A3.5) over a stage, core form**: `U ⊇ stage n`, the complement of `U` is a union of
`α`/`η`-chains with `η` missing in stage `n`, and `P` is an entire `α`/`β`-path outside `U`. Then
stage `n` has the same `α₀`/`δ n` exit start under `c / P` as under `c`. -/
theorem a35_core [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ n)
    {z₀ : V} (hz₀ : z₀ ∈ stage ends s c e α₀ δ n) (hz₀α : Misses ends s c z₀ α₀)
    {U : Finset V} (hTU : stage ends s c e α₀ δ n ⊆ U)
    (hnoδT : ∀ x ∈ stage ends s c e α₀ δ n, ¬ Misses ends s c x (δ n)) {α β η : Fin k}
    (hK₁ : KempeClosed ends s c α η {v | v ∉ U}) (hαα₀ : α ≠ α₀) (hαβ : α ≠ β)
    (hαδ : α ≠ δ n) (hηβ : η ≠ β) (hηα₀ : η ≠ α₀) (hηα : η ≠ α) {w : V}
    (hwT : w ∈ stage ends s c e α₀ δ n) (hwη : Misses ends s c w η)
    {P : ℕ → V} {Q : ℕ → ι} {MP : ℕ} (hP : IsChainPath ends s c α β P Q MP) (hM1 : 1 ≤ MP)
    (hP0 : MissAB ends s c α β (P 0)) (hPM : MissAB ends s c α β (P MP))
    (hPout : ∀ l ≤ MP, P l ∉ U)
    {E E' : ℕ → V} {Eg Eg' : ℕ → ι} {ME ME' : ℕ}
    (hE : IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) E Eg ME)
    (hE' : IsExit ends s (kempeSwap ends c α β (pathSet P MP)) α₀ (δ n)
      (stage ends s c e α₀ δ n) E' Eg' ME') : E 0 = E' 0 := by
  set T₀ := stage ends s c e α₀ δ n with hT₀def
  have hPT : ∀ l ≤ MP, P l ∉ T₀ := fun l hl h' => hPout l hl (hTU h')
  have hηδ : η ≠ δ n := fun h' => hnoδT w hwT (h' ▸ hwη)
  set c₁ := kempeSwap ends c α η {v | v ∉ U} with hc₁def
  have hc₁ : ProperOn ends s c₁ := hc.kempeSwap hK₁
  have hA₁ : AgreeAt ends s c c₁ U := agreeAt_kempeSwap_of_disjoint hK₁ (fun v hv h => h hv)
  have hA₁T : AgreeAt ends s c c₁ T₀ := hA₁.mono hTU
  have hS₁ : SameOn ends s c c₁ α₀ (δ n) :=
    sameOn_kempeSwap _ hαα₀.symm hηα₀.symm hαδ.symm hηδ.symm
  have hEUall : ∀ i ≤ n, ExitUniq ends s e k i := fun i hi =>
    exitUniq_of_noBad hloop hdeg hno he i (hNB.mono hi)
  have hst₁ : stage ends s c₁ e α₀ δ n = T₀ :=
    stage_eq_of_agree_adm hc hloop hadm (fun i hi => hEUall i hi.le) hA₁T n le_rfl
  have hadm₁ : Adm ends s e c₁ α₀ n := hadm.of_agreeAt hA₁T
  -- `P` under `c₁`
  have hP₁ : IsChainPath ends s c₁ η β P Q MP := by
    have := hP.swap_compl hK₁ (hP.out_of_tail (fun l _ h2 => hPout l h2))
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hαβ.symm hηβ.symm] at this
  have hmiss₁ : ∀ x, x ∉ U → MissAB ends s c α β x → MissAB ends s c₁ η β x := by
    intro x hx hm
    have := hm.swap_compl hK₁ hx
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hαβ.symm hηβ.symm] at this
  -- the `α₀`/`δ n`-coloured edges are the same under `c / P` and `c₁ / P`
  have hcmp : ∀ i, kempeSwap ends c α β (pathSet P MP) i =
      kempeSwap ends c₁ η β (pathSet P MP) i ∨
      ((kempeSwap ends c α β (pathSet P MP) i = α ∨ kempeSwap ends c α β (pathSet P MP) i = η) ∧
        (kempeSwap ends c₁ η β (pathSet P MP) i = α ∨
          kempeSwap ends c₁ η β (pathSet P MP) i = η)) := by
    intro i
    by_cases h1 : (ends i).1 ∈ pathSet P MP
    · have h1U : (ends i).1 ∈ {v | v ∉ U} := by
        obtain ⟨l, hl, hl'⟩ := h1
        exact hl' ▸ hPout l hl
      by_cases hia : c i = α
      · left
        have hc₁i : c₁ i = η := by
          show kempeSwap ends c α η {v | v ∉ U} i = η
          rw [kempeSwap_mem_or (Or.inl hia), if_pos h1U, hia, Equiv.swap_apply_left]
        rw [kempeSwap_mem_or (Or.inl hia), if_pos h1, hia, Equiv.swap_apply_left,
          kempeSwap_mem_or (Or.inl hc₁i), if_pos h1, hc₁i, Equiv.swap_apply_left]
      by_cases hib : c i = β
      · right
        have hc₁i : c₁ i = β :=
          (kempeSwap_eq_of_ne (by rw [hib]; exact hαβ.symm) (by rw [hib]; exact hηβ.symm)).trans hib
        refine ⟨Or.inl ?_, Or.inr ?_⟩
        · rw [kempeSwap_mem_or (Or.inr hib), if_pos h1, hib, Equiv.swap_apply_right]
        · rw [kempeSwap_mem_or (Or.inr hc₁i), if_pos h1, hc₁i, Equiv.swap_apply_right]
      by_cases hie : c i = η
      · right
        have hc₁i : c₁ i = α := by
          show kempeSwap ends c α η {v | v ∉ U} i = α
          rw [kempeSwap_mem_or (Or.inr hie), if_pos h1U, hie, Equiv.swap_apply_right]
        refine ⟨Or.inr ?_, Or.inl ?_⟩
        · exact (kempeSwap_eq_of_ne hia hib).trans hie
        · exact (kempeSwap_eq_of_ne (by rw [hc₁i]; exact hηα.symm) (by rw [hc₁i]; exact hαβ)).trans
            hc₁i
      · left
        have hc₁i : c₁ i = c i := kempeSwap_eq_of_ne hia hie
        rw [kempeSwap_eq_of_ne hia hib, kempeSwap_eq_of_ne (by rw [hc₁i]; exact hie)
          (by rw [hc₁i]; exact hib), hc₁i]
    · rw [kempeSwap_of_first_notMem h1, kempeSwap_of_first_notMem h1]
      by_cases hch : c₁ i = c i
      · exact Or.inl hch.symm
      · obtain ⟨h1', h2', -⟩ := kempeSwap_ne_cases hch
        exact Or.inr ⟨h1', h2'⟩
  have hS' : SameOn ends s (kempeSwap ends c α β (pathSet P MP))
      (kempeSwap ends c₁ η β (pathSet P MP)) α₀ (δ n) := by
    intro i _ hcol
    rcases hcmp i with h' | ⟨h1, h2⟩
    · exact h'
    · exfalso
      rcases hcol with h' | h' | h' | h'
      · rcases h1 with h'' | h''
        · exact hαα₀ (h''.symm.trans h')
        · exact hηα₀ (h''.symm.trans h')
      · rcases h1 with h'' | h''
        · exact hαδ (h''.symm.trans h')
        · exact hηδ (h''.symm.trans h')
      · rcases h2 with h'' | h''
        · exact hαα₀ (h''.symm.trans h')
        · exact hηα₀ (h''.symm.trans h')
      · rcases h2 with h'' | h''
        · exact hαδ (h''.symm.trans h')
        · exact hηδ (h''.symm.trans h')
  exact a3_stage (c := c₁) (α := η) (β := β) hloop hdeg hno he hNB le_rfl hc₁ hadm₁
    ⟨z₀, by rw [hst₁]; exact hz₀, (hA₁T.misses_iff hz₀ α₀).mp hz₀α⟩
    (by rw [hst₁]; exact fun x hx h' => hnoδT x hx ((hA₁T.misses_iff hx _).mpr h'))
    ⟨w, by rw [hst₁]; exact hwT, (hA₁T.misses_iff hwT η).mp hwη⟩ hηα₀ hP₁ hM1
    (hmiss₁ _ (hPout 0 (Nat.zero_le _)) hP0) (hmiss₁ _ (hPout MP le_rfl) hPM)
    (by rw [hst₁]; exact hPT) (by rw [hst₁]; exact hE.of_sameOn hS₁)
    (by rw [hst₁]; exact hE'.of_sameOn hS')

end GoldbergSeymour

-- Source module GoldbergSeymour.ThreeExits
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Two exits give three

Let `T` be closed and elementary, `α` missing at `z ∈ T`. If `T` has two `α`/`β`-exit paths with
different ends, it has a third one whose end differs from both (`exists_third_exit`): the chain of
the second end has another end, which is either outside `T` (an end of a further exit), or `z`;
in the latter case the chain of the first end, or of `z`, supplies the third end (a chain has at
most two ends, `not_three_missing_in_chain`). This is the start of Jing's proof of Lemma 4.1.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}

/-- The last edge of an exit path is an `α`/`β` edge at its end. -/
theorem IsExit.last_edge {α β : Fin k} {X : Finset V} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hE : IsExit ends s c α β X x g m) :
    g m ∈ s ∧ Incident ends (g m) (x m) ∧ (c (g m) = α ∨ c (g m) = β) :=
  ⟨hE.path.mem m hE.one_le le_rfl, (hE.path.joins m hE.one_le le_rfl).incident_left,
    hE.path.col m hE.one_le le_rfl⟩

/-- **Two exits with different ends give a third.** -/
theorem exists_third_exit [Fintype ι] (hc : ProperOn ends s c)
    (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {T : Finset V} (hcl : Closed ends s c T)
    (hel : Elementary ends s c T) {α β : Fin k} {z : V} (hz : z ∈ T) (hzα : Misses ends s c z α)
    {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ} (hE₁ : IsExit ends s c α β T x₁ g₁ m₁)
    (hE₂ : IsExit ends s c α β T x₂ g₂ m₂) (hne : x₁ m₁ ≠ x₂ m₂) :
    ∃ (x₃ : ℕ → V) (g₃ : ℕ → ι) (m₃ : ℕ), IsExit ends s c α β T x₃ g₃ m₃ ∧ x₃ m₃ ≠ x₁ m₁ ∧
      x₃ m₃ ≠ x₂ m₂ := by
  have hb₁ := hE₁.first_colour hcl ⟨z, hz, hzα⟩
  -- `β` is missing nowhere in `T`
  have hβT : ∀ v ∈ T, ¬ Misses ends s c v β := by
    intro v hv hm
    have hJ := hE₁.path.joins 1 le_rfl hE₁.one_le
    simp only [Nat.sub_self] at hJ
    have hb : IsBoundary ends T (g₁ 1) := hJ.symm.isBoundary hE₁.start (hE₁.out 1 le_rfl hE₁.one_le)
    exact hcl _ (hE₁.path.mem 1 le_rfl hE₁.one_le) hb v hv (by rw [hb₁]; exact hm)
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

end GoldbergSeymour

-- Source module GoldbergSeymour.LevelExitBasic
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Exits of levels starting in the stage (Jing, proof of Lemma 4.1, claim (2))

`IsExit.notMissing_snd`: the second colour of an exit path of a closed set `X` (whose first colour
is missing in `X`) is missing nowhere in `X`.

`level_exits_not_both_in_stage`: two `α`/`β`-exit paths of a level `L m` over stage `n`
(`α` missing in `L m`) with different ends cannot both start in stage `n`. Swap `α` with a colour
`γ` missing at an end of `e`, outside `L m`; both become `γ`/`β`-exit paths of stage `n` (which is
unchanged) with different ends, against exit uniqueness for stage `n`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}

/-- The second colour of an exit path of a closed set is missing nowhere in it. -/
theorem IsExit.notMissing_snd {α β : Fin k} {X : Finset V} (hcl : Closed ends s c X)
    (hα : ∃ v ∈ X, Misses ends s c v α) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hE : IsExit ends s c α β X x g m) : ∀ v ∈ X, ¬ Misses ends s c v β := by
  intro v hv hm
  have hb₁ := hE.first_colour hcl hα
  have hJ := hE.path.joins 1 le_rfl hE.one_le
  simp only [Nat.sub_self] at hJ
  have hb : IsBoundary ends X (g 1) := hJ.symm.isBoundary hE.start (hE.out 1 le_rfl hE.one_le)
  exact hcl _ (hE.path.mem 1 le_rfl hE.one_le) hb v hv (by rw [hb₁]; exact hm)

/-- An exit path of `Y` starting in `X ⊆ Y` is an exit path of `X`. -/
theorem IsExit.of_subset {α β : Fin k} {X Y : Finset V} (hXY : X ⊆ Y) {x : ℕ → V} {g : ℕ → ι}
    {m : ℕ} (hE : IsExit ends s c α β Y x g m) (h0 : x 0 ∈ X) : IsExit ends s c α β X x g m :=
  ⟨hE.one_le, hE.path, h0, fun l h1 h2 h => hE.out l h1 h2 (hXY h), hE.last⟩

variable {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}

/-- **Two exits of a level with different ends do not both start in the stage.** -/
theorem level_exits_not_both_in_stage [Fintype ι] (hc : ProperOn ends s c)
    (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hadm : Adm ends s e c α₀ n)
    (hEU : ∀ i < n, ExitUniq ends s e k i) (hEUn : ExitUniq ends s e k n)
    {α β : Fin k} {z : V} (hz : z ∈ L m) (hzα : Misses ends s c z α)
    {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ} (hE₁ : IsExit ends s c α β (L m) x₁ g₁ m₁)
    (hE₂ : IsExit ends s c α β (L m) x₂ g₂ m₂) (hne : x₁ m₁ ≠ x₂ m₂)
    (h₁ : x₁ 0 ∈ stage ends s c e α₀ δ n) (h₂ : x₂ 0 ∈ stage ends s c e α₀ δ n) : False := by
  have hcl := hL.closed le_rfl
  have hTL := hL.stage_subset m le_rfl
  have hβ := hE₁.notMissing_snd hcl ⟨z, hz, hzα⟩
  have hαβ : α ≠ β := fun h => hβ z hz (h ▸ hzα)
  set u := (ends e).1 with hudef
  have hu : u ∈ stage ends s c e α₀ δ n := endsSet_subset_stage n (by simp [endsSet, hudef])
  obtain ⟨γ, hγ⟩ := exists_misses hdeg s c u
  have hγβ : γ ≠ β := fun h => hβ u (hTL hu) (h ▸ hγ)
  have hK : KempeClosed ends s c α γ {v | v ∉ L m} := hcl.kempeClosed_compl hz (hTL hu) hzα hγ
  set c' := kempeSwap ends c α γ {v | v ∉ L m} with hc'def
  have hc' : ProperOn ends s c' := hc.kempeSwap hK
  have hAg : AgreeAt ends s c c' (L m) := agreeAt_kempeSwap_of_disjoint hK fun v hv h => h hv
  have hAgT : AgreeAt ends s c c' (stage ends s c e α₀ δ n) := hAg.mono hTL
  have hst : stage ends s c' e α₀ δ n = stage ends s c e α₀ δ n :=
    stage_eq_of_agree_adm hc hloop hadm hEU hAgT n le_rfl
  have hadm' : Adm ends s e c' α₀ n := hadm.of_agreeAt hAgT
  have hE₁' := hE₁.swap_out hcl hz hzα (hTL hu) hγ hαβ hγβ
  have hE₂' := hE₂.swap_out hcl hz hzα (hTL hu) hγ hαβ hγβ
  have hγ' : Misses ends s c' u γ := (hAg.misses_iff (hTL hu) γ).mp hγ
  have hF₁ : IsExit ends s c' γ β (stage ends s c' e α₀ δ n) x₁ g₁ m₁ := by
    rw [hst]; exact hE₁'.of_subset hTL h₁
  have hF₂ : IsExit ends s c' γ β (stage ends s c' e α₀ δ n) x₂ g₂ m₂ := by
    rw [hst]; exact hE₂'.of_subset hTL h₂
  exact hne (hEUn c' α₀ δ hc' hadm' γ β ⟨u, by rw [hst]; exact hu, hγ'⟩ _ _ _ _ _ _ hF₁ hF₂)

end GoldbergSeymour

-- Source module GoldbergSeymour.LevelEars
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Exit starts when the ears stay in a region of agreement

`exitStart_of_earsIn`: let `T` be closed under `c` and `c'`, `α₀` missing in `T`, `c` and `c'`
agreeing at `T` and on the edges inside `Z ⊇ T`, and every `α₀`/`d`-ear of `T` under `c` lying in
`Z`. Then every `α₀`/`d`-exit path of `T` under `c'` starts where an exit path under `c` starts:
its first edge starts, under `c`, an ear or an exit path; an ear stays an ear under `c'` and
cannot share its start with an exit path (`not_ear_exit`). This is Jing's argument "all ears of
`T_h` are contained in `G[V(T_{n+1})]`, hence `T_h` keeps its exit vertex".

`earsIn_of_closed`: if `Z ⊇ T` is closed and both `α₀` and `d` are missing in `Z`, every ear of
`T` lies in `Z`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {α₀ : Fin k}

/-- Every `α₀`/`d`-ear of `T` under `c` lies in `Z`. -/
def EarsIn (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α d : Fin k) (T Z : Finset V) :
    Prop :=
  ∀ (x : ℕ → V) (g : ℕ → ι) (M : ℕ), IsChainPath ends s c α d x g M → 1 ≤ M → x 0 ∈ T →
    x M ∈ T → (∀ l, 0 < l → l < M → x l ∉ T) → ∀ l ≤ M, x l ∈ Z

/-- `c` and `c'` agree on the edges inside `Z` coloured `a` or `b` under `c`. -/
def AgreeCols (ends : ι → V × V) (s : Finset ι) (c c' : ι → Fin k) (Z : Finset V) (a b : Fin k) :
    Prop :=
  ∀ i ∈ s, (ends i).1 ∈ Z → (ends i).2 ∈ Z → (c i = a ∨ c i = b) → c i = c' i

theorem AgreeIn.cols {c' : ι → Fin k} {Z : Finset V} (h : AgreeIn ends s c c' Z) (a b : Fin k) :
    AgreeCols ends s c c' Z a b := fun i hi h1 h2 _ => h i hi h1 h2

/-- An `a`/`b` chain path inside `Z` survives a colouring agreeing on the `a`/`b` edges in `Z`. -/
theorem IsChainPath.of_agreeCols {c' : ι → Fin k} {Z : Finset V} {a b : Fin k}
    (hAg : AgreeCols ends s c c' Z a b) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c a b x g m) (hZ : ∀ l ≤ m, x l ∈ Z) :
    IsChainPath ends s c' a b x g m where
  inj := hP.inj
  mem := hP.mem
  col l h1 h2 := by
    have hJ := hP.joins l h1 h2
    have hcol := hP.col l h1 h2
    have hci : c (g l) = c' (g l) := by
      rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact hAg _ (hP.mem l h1 h2) (e1 ▸ hZ l h2) (e2 ▸ hZ (l - 1) (by omega)) hcol
      · exact hAg _ (hP.mem l h1 h2) (e1 ▸ hZ (l - 1) (by omega)) (e2 ▸ hZ l h2) hcol
    rw [← hci]; exact hcol
  joins := hP.joins

/-- **Ears in a closed set missing both colours.** -/
theorem earsIn_of_closed {d : Fin k} {T Z : Finset V} (hTZ : T ⊆ Z) (hZ : Closed ends s c Z)
    {u v : V} (hu : u ∈ Z) (hv : v ∈ Z) (huα : Misses ends s c u α₀) (hvd : Misses ends s c v d) :
    EarsIn ends s c α₀ d T Z := by
  intro x g M hP _ h0 _ _ l hl
  have hK : KempeClosed ends s c α₀ d {w | w ∈ Z} := hZ.kempeClosed hu hv huα hvd
  exact (hP.mem_iff_of_closed hK l hl).mpr (hTZ h0)

/-- **Exit starts are kept when the ears stay in a region of agreement.** -/
theorem exitStart_of_earsIn (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') {d : Fin k} {T Z : Finset V}
    (hcl : Closed ends s c T) (hcl' : Closed ends s c' T) (hαT : ∃ z ∈ T, Misses ends s c z α₀)
    (hαd : α₀ ≠ d) (hAgT : AgreeAt ends s c c' T) (hAgZ : AgreeCols ends s c c' Z α₀ d)
    (hears : EarsIn ends s c α₀ d T Z) :
    ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ), IsExit ends s c' α₀ d T y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ), IsExit ends s c α₀ d T y₁ h₁ M₁ ∧ y₁ 0 = y 0 := by
  intro y h M hE
  obtain ⟨z, hz, hzα⟩ := hαT
  have hzα' : Misses ends s c' z α₀ := (hAgT.misses_iff hz α₀).mp hzα
  have hJ1 := hE.path.joins 1 le_rfl hE.one_le
  simp only [Nat.sub_self] at hJ1
  have hb1 : IsBoundary ends T (h 1) := hJ1.symm.isBoundary hE.start (hE.out 1 le_rfl hE.one_le)
  have hmem := hE.path.mem 1 le_rfl hE.one_le
  have hcol' : c' (h 1) = d := by
    rcases hE.path.col 1 le_rfl hE.one_le with h' | h'
    · exact absurd (h' ▸ hzα') (hcl' _ hmem hb1 z hz)
    · exact h'
  have hcol : c (h 1) = d := by
    rw [hAgT _ hmem _ hE.start hJ1.symm.incident_left]; exact hcol'
  have hαX : ∀ i ∈ s, IsBoundary ends T i → c i ≠ α₀ := fun i hi hb hci =>
    hcl i hi hb z hz (hci ▸ hzα)
  obtain ⟨x, g, M', hQ, hM'1, hx0, hg1, hcase⟩ :=
    exit_or_return (c := c) hc hloop hαd hαX hE.start hmem hb1 hJ1.symm.incident_left hcol
  rcases hcase with ⟨hxT, hxint⟩ | hE₁
  · exfalso
    have hZ := hears x g M' hQ hM'1 (hx0 ▸ hE.start) hxT hxint
    have hQ' : IsChainPath ends s c' α₀ d x g M' := hQ.of_agreeCols hAgZ hZ
    have hM'2 : 2 ≤ M' := by
      by_contra hlt
      obtain rfl : M' = 1 := by omega
      have hJx := hQ.joins 1 le_rfl le_rfl
      simp only [Nat.sub_self] at hJx
      rw [hx0, hg1] at hJx
      have hxy : x 1 = y 1 := hJx.symm.eq_right hJ1.symm
      exact hE.out 1 le_rfl hE.one_le (hxy ▸ hxT)
    exact not_ear_exit hc' hcl' ⟨z, hz, hzα'⟩ hQ' hM'2 (hx0 ▸ hE.start) hxT hxint hE hx0.symm
  · exact ⟨x, g, M', hE₁, hx0⟩

variable {e : ι} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}

/-- **A swap outside the last level of two colours missing in it, both different from `α₀`,
keeps the levels** (Jing, proof of Lemma 4.1, claim (1)): if `δ n` is missing in `L m`, all ears
of stage `n` lie in `L m`; otherwise neither colour is `δ n`. -/
theorem IsLevels.swap_out' (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hadm : Adm ends s e c α₀ n)
    (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hαT : ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α₀) (hαδ : α₀ ≠ δ n)
    {α γ : Fin k} {z₁ z₂ : V} (hz₁ : z₁ ∈ L m) (hz₂ : z₂ ∈ L m) (hα : Misses ends s c z₁ α)
    (hγ : Misses ends s c z₂ γ) (h1 : α₀ ≠ α) (h2 : α₀ ≠ γ) :
    IsLevels ends s (kempeSwap ends c α γ {u | u ∉ L m}) e α₀ δ n L w m ∧
      stage ends s (kempeSwap ends c α γ {u | u ∉ L m}) e α₀ δ n = stage ends s c e α₀ δ n := by
  by_cases hδ : ∃ v ∈ L m, Misses ends s c v (δ n)
  · obtain ⟨v, hv, hvδ⟩ := hδ
    have hTL := hL.stage_subset m le_rfl
    have hK : KempeClosed ends s c α γ {u | u ∉ L m} :=
      (hL.closed le_rfl).kempeClosed_compl hz₁ hz₂ hα hγ
    set c' := kempeSwap ends c α γ {u | u ∉ L m} with hc'def
    have hc' : ProperOn ends s c' := hc.kempeSwap hK
    have hAg : AgreeAt ends s c c' (L m) := agreeAt_kempeSwap_of_disjoint hK fun v hv h => h hv
    have hst : stage ends s c' e α₀ δ n = stage ends s c e α₀ δ n :=
      stage_eq_of_agree_adm hc hloop hadm hEU (hAg.mono hTL) n le_rfl
    obtain ⟨z₀, hz₀, hz₀α⟩ := hαT
    refine ⟨hL.of_agree hc hloop hc' hst hAg ⟨z₀, hz₀, hz₀α⟩ hαδ ?_, hst⟩
    exact exitStart_of_earsIn hc hloop hc' (stage_closed n) (by rw [← hst]; exact stage_closed n)
      ⟨z₀, hz₀, hz₀α⟩ hαδ (hAg.mono hTL) (hAg.agreeIn.cols _ _)
      (earsIn_of_closed hTL (hL.closed le_rfl) (hTL hz₀) hv hz₀α hvδ)
  · push Not at hδ
    exact hL.swap_out hc hloop hadm hEU hαT hαδ hz₁ hz₂ hα hγ h1 h2
      (fun h => hδ z₁ hz₁ (h ▸ hα)) (fun h => hδ z₂ hz₂ (h ▸ hγ))

end GoldbergSeymour

-- Source module GoldbergSeymour.LevelCaseI
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's Lemma 4.1 for levels, Case I (`β ≠ δ n`): the reduction step

`level_caseI`: let `L 0, …, L m` be levels over stage `n` under `c`, `α ≠ α₀` missing at
`z ∈ L m`, and `P₁, P₂, P₃` three `α`/`β`-exit paths of `L m` with pairwise distinct ends, whose
starts `b₁, b₂, b₃` lie in the layer `r₃` of `W = insert (w i₃) (L i₃)` (`i₃ < m`), `b₃ ∉ L i₃`
entering exactly at that layer. Let `γ` be missing at `b₃`. With
`φγ = c / (G − L m, α, γ)` and `σ = φγ / P₃`, the levels up to `i₃` survive, the level
`T' = clo_σ W` contains the layer `r₃` (unchanged), `β` is missing at `b₃` under `σ`, and the
suffixes of `P₁, P₂, P₃` after `T'` are three `β`/`γ`-exit paths of `T'` under `σ` with the same
ends and smaller total length; the new starts on `P₁`, `P₂` lie outside the layer `r₃`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V}
  {w : ℕ → V} {m : ℕ}

/-! ### Admissibility for the level theory

The level theory over stage `n` uses `Adm … (n + 1)`, i.e. `α₀` is missing at an end of `e` and
the base has at least seven vertices, also when `n = 0` (where `Adm … 0` is vacuous). -/

/-- Admissibility at a positive index holds at every index. -/
theorem Adm.lower {j i : ℕ} (h : Adm ends s e c α₀ (j + 1)) : Adm ends s e c α₀ i :=
  Or.inr (h.resolve_left (by omega))

/-- Admissibility is kept when the colours at some stage are kept. -/
theorem Adm.of_agreeAt' {c' : ι → Fin k} {N M : ℕ} (hadm : Adm ends s e c α₀ N)
    (hA : AgreeAt ends s c c' (stage ends s c e α₀ δ M)) : Adm ends s e c' α₀ N := by
  rcases hadm with h | ⟨hα, h7⟩
  · exact Or.inl h
  have hends : endsSet ends e ⊆ stage ends s c e α₀ δ M := endsSet_subset_stage M
  refine Or.inr ⟨?_, ?_⟩
  · rcases hα with h | h
    · exact Or.inl ((hA.misses_iff (hends (by simp [endsSet])) α₀).mp h)
    · exact Or.inr ((hA.misses_iff (hends (by simp [endsSet])) α₀).mp h)
  · rw [clo_congr (stage_closed 0) (endsSet_subset_stage 0)
      (hA.mono (stage_mono (Nat.zero_le M)))]
    exact h7

theorem IsLevels.trunc (hL : IsLevels ends s c e α₀ δ n L w m) {m' : ℕ} (hm : m' ≤ m) :
    IsLevels ends s c e α₀ δ n L w m' :=
  ⟨hL.1, fun i hi => hL.2 i (by omega)⟩

theorem SameOn.trans {c₁ c₂ : ι → Fin k} {a b : Fin k} (h₁ : SameOn ends s c c₁ a b)
    (h₂ : SameOn ends s c₁ c₂ a b) : SameOn ends s c c₂ a b := by
  intro i hi hcol
  rcases hcol with h | h | h | h
  · have e1 := h₁ i hi (Or.inl h)
    exact e1.trans (h₂ i hi (Or.inl (e1 ▸ h)))
  · have e1 := h₁ i hi (Or.inr (Or.inl h))
    exact e1.trans (h₂ i hi (Or.inr (Or.inl (e1 ▸ h))))
  · have e2 := h₂ i hi (Or.inr (Or.inr (Or.inl h)))
    exact (h₁ i hi (Or.inr (Or.inr (Or.inl (e2.trans h))))).trans e2
  · have e2 := h₂ i hi (Or.inr (Or.inr (Or.inr h)))
    exact (h₁ i hi (Or.inr (Or.inr (Or.inr (e2.trans h))))).trans e2

set_option maxHeartbeats 1600000 in
/-- **Case I of Jing's Lemma 4.1 for levels: the reduction step.** -/
theorem level_caseI [Fintype ι] (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hadm : Adm ends s e c α₀ (n + 1))
    (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hαT : ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α₀) (hαδ : α₀ ≠ δ n)
    (hel : Elementary ends s c (L m))
    {α β : Fin k} (hα₀α : α₀ ≠ α) (hβδ : β ≠ δ n) {z : V} (hz : z ∈ L m)
    (hzα : Misses ends s c z α)
    {x₁ x₂ x₃ : ℕ → V} {g₁ g₂ g₃ : ℕ → ι} {m₁ m₂ m₃ : ℕ}
    (hE₁ : IsExit ends s c α β (L m) x₁ g₁ m₁) (hE₂ : IsExit ends s c α β (L m) x₂ g₂ m₂)
    (hE₃ : IsExit ends s c α β (L m) x₃ g₃ m₃) (h12 : x₁ m₁ ≠ x₂ m₂) (h13 : x₁ m₁ ≠ x₃ m₃)
    (h23 : x₂ m₂ ≠ x₃ m₃) {i₃ r₃ : ℕ} (hi₃ : i₃ < m) (hb₃i : x₃ 0 ∉ L i₃)
    (hb₃ : x₃ 0 ∈ layer ends s c (insert (w i₃) (L i₃)) r₃)
    (hb₃min : ∀ r' < r₃, x₃ 0 ∉ layer ends s c (insert (w i₃) (L i₃)) r')
    (hb₁ : x₁ 0 ∈ layer ends s c (insert (w i₃) (L i₃)) r₃)
    (hb₂ : x₂ 0 ∈ layer ends s c (insert (w i₃) (L i₃)) r₃)
    (helLev : ∀ σ' : ι → Fin k, ProperOn ends s σ' → Adm ends s e σ' α₀ (n + 1) → ∀ L' w',
      IsLevels ends s σ' e α₀ δ n L' w' (i₃ + 1) → Elementary ends s σ' (L' (i₃ + 1)))
    {γ : Fin k} (hγ : Misses ends s c (x₃ 0) γ) :
    ∃ σ : ι → Fin k, ProperOn ends s σ ∧ Adm ends s e σ α₀ (n + 1) ∧
      stage ends s σ e α₀ δ n = stage ends s c e α₀ δ n ∧
      IsLevels ends s σ e α₀ δ n
        (fun j => if j ≤ i₃ then L j else clo ends s σ (insert (w i₃) (L i₃))) w (i₃ + 1) ∧
      layer ends s σ (insert (w i₃) (L i₃)) r₃ = layer ends s c (insert (w i₃) (L i₃)) r₃ ∧
      (∀ v ∈ L m, v ≠ x₃ 0 → ∀ d, Misses ends s c v d ↔ Misses ends s σ v d) ∧
      x₃ 0 ∈ clo ends s σ (insert (w i₃) (L i₃)) ∧ Misses ends s σ (x₃ 0) β ∧ β ≠ α₀ ∧
      ∃ (y₁ y₂ y₃ : ℕ → V) (h₁ h₂ h₃ : ℕ → ι) (M₁ M₂ M₃ : ℕ),
        IsExit ends s σ β γ (clo ends s σ (insert (w i₃) (L i₃))) y₁ h₁ M₁ ∧
        IsExit ends s σ β γ (clo ends s σ (insert (w i₃) (L i₃))) y₂ h₂ M₂ ∧
        IsExit ends s σ β γ (clo ends s σ (insert (w i₃) (L i₃))) y₃ h₃ M₃ ∧
        y₁ M₁ = x₁ m₁ ∧ y₂ M₂ = x₂ m₂ ∧ y₃ M₃ = x₃ m₃ ∧ M₁ + M₂ + M₃ < m₁ + m₂ + m₃ ∧
        y₁ 0 ∉ layer ends s c (insert (w i₃) (L i₃)) r₃ ∧
        y₂ 0 ∉ layer ends s c (insert (w i₃) (L i₃)) r₃ := by
  set T := stage ends s c e α₀ δ n with hTdef
  set W := insert (w i₃) (L i₃) with hWdef
  have hTL : T ⊆ L m := hL.stage_subset m le_rfl
  have hcl : Closed ends s c (L m) := hL.closed le_rfl
  have hLi : L i₃ ⊆ L m := hL.mono hi₃.le le_rfl
  have hLsucc : L (i₃ + 1) = clo ends s c W := (hL.2 i₃ hi₃).2
  have hWL : ∀ r, layer ends s c W r ⊆ L m := fun r =>
    (layer_subset_clo W r).trans (hLsucc ▸ hL.mono (by omega) le_rfl)
  have hβ : ∀ v ∈ L m, ¬ Misses ends s c v β := hE₁.notMissing_snd hcl ⟨z, hz, hzα⟩
  have hb₃L : x₃ 0 ∈ L m := hE₃.start
  have hγβ : γ ≠ β := fun h => hβ _ hb₃L (h ▸ hγ)
  have hαβ : α ≠ β := fun h => hβ z hz (h ▸ hzα)
  have hβα₀ : β ≠ α₀ := by
    obtain ⟨z₀, hz₀, hz₀α⟩ := hαT
    exact fun h => hβ z₀ (hTL hz₀) (h ▸ hz₀α)
  have hb₃T : x₃ 0 ∉ T := fun h => hb₃i (hL.stage_subset i₃ hi₃.le h)
  have hγα₀ : α₀ ≠ γ := by
    intro h
    obtain ⟨z₀, hz₀, hz₀α⟩ := hαT
    exact hel z₀ (hTL hz₀) _ hb₃L (fun h' => hb₃T (h' ▸ hz₀)) α₀ hz₀α (h ▸ hγ)
  -- the exits of `L m` are determined by their starts
  have eqEnd : ∀ {y y' : ℕ → V} {h h' : ℕ → ι} {M M' : ℕ}, IsExit ends s c α β (L m) y h M →
      IsExit ends s c α β (L m) y' h' M' → y 0 = y' 0 → y M = y' M' := fun hE hE' h0 =>
    hE.eq_end_of_eq_start hc hcl ⟨z, hz, hzα⟩ hE' h0
  -- φγ: swap `α`, `γ` outside `L m`
  obtain ⟨hL₁, hst₁⟩ := hL.swap_out' hc hloop hadm.lower hEU hαT hαδ hz hb₃L hzα hγ hα₀α hγα₀
  have hK₁ : KempeClosed ends s c α γ {u | u ∉ L m} := hcl.kempeClosed_compl hz hb₃L hzα hγ
  set c₁ := kempeSwap ends c α γ {u | u ∉ L m} with hc₁def
  have hc₁ : ProperOn ends s c₁ := hc.kempeSwap hK₁
  have hAg₁ : AgreeAt ends s c c₁ (L m) := agreeAt_kempeSwap_of_disjoint hK₁ fun v hv h => h hv
  have hE₁' := hE₁.swap_out hcl hz hzα hb₃L hγ hαβ hγβ
  have hE₂' := hE₂.swap_out hcl hz hzα hb₃L hγ hαβ hγβ
  have hE₃' := hE₃.swap_out hcl hz hzα hb₃L hγ hαβ hγβ
  have hγ₁ : Misses ends s c₁ (x₃ 0) γ := (hAg₁.misses_iff hb₃L γ).mp hγ
  -- σ: swap `γ`, `β` on `P₃`
  have hK₂ : KempeClosed ends s c₁ γ β (pathSet x₃ m₃) :=
    hE₃'.path.kempeClosed hc₁ hE₃'.one_le (Or.inl hγ₁) hE₃'.last
  set σ := kempeSwap ends c₁ γ β (pathSet x₃ m₃) with hσdef
  have hσ : ProperOn ends s σ := hc₁.kempeSwap hK₂
  have pathL : ∀ v ∈ L m, v ∈ pathSet x₃ m₃ → v = x₃ 0 := by
    intro v hv hvP
    obtain ⟨l, hl, rfl⟩ := mem_pathSet.mp hvP
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rfl
    · exact absurd hv (hE₃.out l hl0 hl)
  have hx0P : x₃ 0 ∈ pathSet x₃ m₃ := mem_pathSet.mpr ⟨0, Nat.zero_le _, rfl⟩
  have hAg₂ : AgreeAt ends s c₁ σ ((L m).erase (x₃ 0)) := by
    intro i hi v hv hI
    obtain ⟨hvx, hvL⟩ := mem_erase.mp hv
    by_cases hcol : c₁ i = γ ∨ c₁ i = β
    · by_cases h1 : (ends i).1 ∈ pathSet x₃ m₃
      · exfalso
        have h2 := (hK₂ i hi hcol).mp h1
        have hvP : v ∈ pathSet x₃ m₃ := by
          rcases hI with h | h
          · exact h ▸ h1
          · exact h ▸ h2
        exact hvx (pathL v hvL hvP)
      · exact (kempeSwap_of_first_notMem h1).symm
    · push Not at hcol
      exact (kempeSwap_eq_of_ne hcol.1 hcol.2).symm
  have hAgIn₂ : AgreeIn ends s c₁ σ (L m) := by
    intro i hi h1 h2
    by_cases hcol : c₁ i = γ ∨ c₁ i = β
    · by_cases hP1 : (ends i).1 ∈ pathSet x₃ m₃
      · exfalso
        have hP2 := (hK₂ i hi hcol).mp hP1
        exact hloop i ((pathL _ h1 hP1).trans (pathL _ h2 hP2).symm)
      · exact (kempeSwap_of_first_notMem hP1).symm
    · push Not at hcol
      exact (kempeSwap_eq_of_ne hcol.1 hcol.2).symm
  have agZ : ∀ Z : Finset V, Z ⊆ L m → x₃ 0 ∉ Z → AgreeAt ends s c σ Z := fun Z hZ hxZ =>
    hAg₁.trans hAg₂ Z hZ (fun v hv => mem_erase.mpr ⟨fun h => hxZ (h ▸ hv), hZ hv⟩)
  have hAgT : AgreeAt ends s c σ T := agZ T hTL hb₃T
  have hstσ : stage ends s σ e α₀ δ n = T := stage_eq_of_agree_adm hc hloop hadm.lower hEU hAgT n le_rfl
  have hadmσ : Adm ends s e σ α₀ (n + 1) := hadm.of_agreeAt' hAgT
  have hclT' : Closed ends s σ T := by rw [← hstσ]; exact stage_closed n
  -- stage-`n` exits under `σ` start where they start under `c`
  have hEx : ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ), IsExit ends s σ α₀ (δ n) T y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ), IsExit ends s c α₀ (δ n) T y₁ h₁ M₁ ∧
        y₁ 0 = y 0 := by
    by_cases hδ : ∃ v ∈ L m, Misses ends s c v (δ n)
    · obtain ⟨v, hv, hvδ⟩ := hδ
      obtain ⟨z₀, hz₀, hz₀α⟩ := hαT
      exact exitStart_of_earsIn hc hloop hσ (stage_closed n) hclT' ⟨z₀, hz₀, hz₀α⟩ hαδ hAgT
        ((hAg₁.agreeIn.trans hAgIn₂).cols _ _)
        (earsIn_of_closed hTL hcl (hTL hz₀) hv hz₀α hvδ)
    · push Not at hδ
      have hS₁ : SameOn ends s c c₁ α₀ (δ n) :=
        sameOn_kempeSwap _ hα₀α hγα₀ (fun h => hδ z hz (h ▸ hzα))
          (fun h => hδ _ hb₃L (h ▸ hγ))
      have hS₂ : SameOn ends s c₁ σ α₀ (δ n) :=
        sameOn_kempeSwap _ hγα₀ hβα₀.symm (fun h => hδ _ hb₃L (h ▸ hγ)) hβδ.symm
      exact fun y h M hE => ⟨y, h, M, hE.of_sameOn (hS₁.trans hS₂).symm, rfl⟩
  -- the levels up to `i₃` and the step `i₃` under `σ`
  have hLσ : IsLevels ends s σ e α₀ δ n L w i₃ :=
    (hL.trunc hi₃.le).of_agree hc hloop hσ hstσ (agZ _ hLi hb₃i) hαT hαδ hEx
  have hstep : EarStep ends s σ α₀ (δ n) (stage ends s σ e α₀ δ n) (L i₃) (w i₃) := by
    rw [hstσ]
    exact (hL.2 i₃ hi₃).1.of_agree hc hloop hσ (hL.stage_subset i₃ hi₃.le) (stage_closed n)
      hclT' (agZ _ hLi hb₃i) hαT hαδ hEx
  set T' := clo ends s σ W with hT'def
  have hL' : IsLevels ends s σ e α₀ δ n (fun j => if j ≤ i₃ then L j else T') w (i₃ + 1) := by
    refine ⟨by simp only [if_pos (Nat.zero_le _)]; rw [hstσ, hL.1], fun j hj => ?_⟩
    rcases Nat.lt_or_ge j i₃ with hji | hji
    · obtain ⟨hs, he'⟩ := hLσ.2 j hji
      simp only [if_pos hji.le, if_pos (show j + 1 ≤ i₃ by omega)]
      exact ⟨hs, he'⟩
    · obtain rfl : j = i₃ := by omega
      simp only [if_pos le_rfl, if_neg (show ¬ j + 1 ≤ j by omega)]
      exact ⟨hstep, rfl⟩
  -- the layers up to `r₃` are unchanged
  have hlay : layer ends s σ W r₃ = layer ends s c W r₃ := by
    rcases Nat.eq_zero_or_pos r₃ with h0 | hr
    · rw [h0]; rfl
    · have hA : AgreeAt ends s c σ (layer ends s c W (r₃ - 1)) :=
        agZ _ (hWL _) (hb₃min _ (by omega))
      exact layer_congr hA r₃ (by omega)
  have hlayT' : layer ends s c W r₃ ⊆ T' := hlay ▸ layer_subset_clo W r₃
  have hb₃T' : x₃ 0 ∈ T' := hlayT' hb₃
  have hb₁T' : x₁ 0 ∈ T' := hlayT' hb₁
  have hb₂T' : x₂ 0 ∈ T' := hlayT' hb₂
  have hβσ : Misses ends s σ (x₃ 0) β := by
    rw [misses_kempeSwap_of_mem_iff hK₂ hx0P, Equiv.swap_apply_right]; exact hγ₁
  -- missing colours away from `b₃`
  have hmissσ : ∀ v ∈ L m, v ≠ x₃ 0 → ∀ d, Misses ends s c v d ↔ Misses ends s σ v d := by
    intro v hv hvx d
    have hA : AgreeAt ends s c σ {v} := agZ {v} (by simpa using hv) (by simpa using hvx.symm)
    exact hA.misses_iff (mem_singleton_self v) d
  -- `P₁`, `P₂` avoid `P₃`
  have avoid : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α β (L m) y h M →
      IsExit ends s c₁ γ β (L m) y h M → y M ≠ x₃ m₃ → ∀ l ≤ M, y l ∉ pathSet x₃ m₃ := by
    intro y h M hE hE' hne l hl hP
    have h0P := (hE'.path.mem_iff_of_closed hK₂ l hl).mp hP
    exact hne (eqEnd hE hE₃ (pathL _ hE.start h0P))
  have hP₁ : IsChainPath ends s σ γ β x₁ g₁ m₁ := hE₁'.path.kempeSwap_same _
  have hP₂ : IsChainPath ends s σ γ β x₂ g₂ m₂ := hE₂'.path.kempeSwap_same _
  have hP₃ : IsChainPath ends s σ γ β x₃ g₃ m₃ := hE₃'.path.kempeSwap_same _
  have ha₁ : MissAB ends s σ γ β (x₁ m₁) := hE₁'.last.kempeSwap hK₂
  have ha₂ : MissAB ends s σ γ β (x₂ m₂) := hE₂'.last.kempeSwap hK₂
  have ha₃ : MissAB ends s σ γ β (x₃ m₃) := hE₃'.last.kempeSwap hK₂
  -- `T'` is elementary and closed
  have helT' : Elementary ends s σ T' := by
    have := helLev σ hσ hadmσ _ w hL'
    simpa using this
  have hclT'' : Closed ends s σ T' := clo_closed W
  have outT : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α β (L m) y h M →
      y M ∉ L m := fun hE => hE.out _ hE.one_le le_rfl
  -- no end lies in `T'`
  have hnone : x₁ m₁ ∉ T' ∧ x₂ m₂ ∉ T' ∧ x₃ m₃ ∉ T' := by
    have key : ∀ a, a ∈ T' → a ≠ x₃ 0 → MissAB ends s σ γ β a →
        x₁ m₁ ∈ T' ∧ x₂ m₂ ∈ T' ∧ x₃ m₃ ∈ T' := by
      intro a ha hax ham
      rcases ham with haγ | haβ
      · have hK : KempeClosed ends s σ γ β {u | u ∈ T'} :=
          hclT''.kempeClosed ha hb₃T' haγ hβσ
        exact ⟨(hP₁.mem_iff_of_closed hK m₁ le_rfl).mpr hb₁T',
          (hP₂.mem_iff_of_closed hK m₂ le_rfl).mpr hb₂T',
          (hP₃.mem_iff_of_closed hK m₃ le_rfl).mpr hb₃T'⟩
      · exact absurd hβσ (helT' a ha _ hb₃T' hax β haβ)
    have hne₃ : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α β (L m) y h M →
        y M ≠ x₃ 0 := fun hE h => outT hE (h ▸ hb₃L)
    have all3 : x₁ m₁ ∈ T' ∧ x₂ m₂ ∈ T' ∧ x₃ m₃ ∈ T' → False := fun ⟨i1, i2, i3⟩ =>
      not_three_missAB helT' i1 i2 i3 h12 h13 h23 ha₁ ha₂ ha₃
    refine ⟨fun h => all3 (key _ h (hne₃ hE₁) ha₁), fun h => all3 (key _ h (hne₃ hE₂) ha₂),
      fun h => all3 (key _ h (hne₃ hE₃) ha₃)⟩
  -- second vertices of `P₁`, `P₂` lie in `T'`
  have second : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α β (L m) y h M →
      IsExit ends s c₁ γ β (L m) y h M → y M ≠ x₃ m₃ → y 0 ∈ T' → y 1 ∈ T' := by
    intro y h M hE hE' hne h0
    by_contra hout
    have hJ := hE.path.joins 1 le_rfl hE.one_le
    simp only [Nat.sub_self] at hJ
    have hb : IsBoundary ends T' (h 1) := hJ.symm.isBoundary h0 hout
    have hcolc : c (h 1) = β := hE.first_colour hcl ⟨z, hz, hzα⟩
    have hcol₁ : c₁ (h 1) = β := by
      rw [← hAg₁ _ (hE.path.mem 1 le_rfl hE.one_le) _ hE.start hJ.symm.incident_left]
      exact hcolc
    have hfirst : (ends (h 1)).1 ∉ pathSet x₃ m₃ := by
      rcases hJ with ⟨e1, _⟩ | ⟨e1, _⟩
      · rw [e1]; exact avoid hE hE' hne 1 hE.one_le
      · rw [e1]; exact avoid hE hE' hne 0 (Nat.zero_le _)
    have hcolσ : σ (h 1) = β := by rw [hσdef, kempeSwap_of_first_notMem hfirst, hcol₁]
    exact hclT'' _ (hE.path.mem 1 le_rfl hE.one_le) hb _ hb₃T' (by rw [hcolσ]; exact hβσ)
  have hy₁1 := second hE₁ hE₁' h13 hb₁T'
  have hy₂1 := second hE₂ hE₂' h23 hb₂T'
  -- the exit suffixes
  obtain ⟨l₁, hl₁, hl₁T, hlast₁, hF₁⟩ := exists_exit_suffix hP₁ hb₁T' hnone.1 ha₁
  obtain ⟨l₂, hl₂, hl₂T, hlast₂, hF₂⟩ := exists_exit_suffix hP₂ hb₂T' hnone.2.1 ha₂
  obtain ⟨l₃, hl₃, -, -, hF₃⟩ := exists_exit_suffix hP₃ hb₃T' hnone.2.2 ha₃
  have hl₁1 : 1 ≤ l₁ := by
    by_contra h0
    exact hlast₁ 1 (by omega) hE₁.one_le hy₁1
  have hl₂1 : 1 ≤ l₂ := by
    by_contra h0
    exact hlast₂ 1 (by omega) hE₂.one_le hy₂1
  have sw : ∀ {x : ℕ → V} {g : ℕ → ι} {M : ℕ}, IsExit ends s σ γ β T' x g M →
      IsExit ends s σ β γ T' x g M := fun hF =>
    ⟨hF.one_le, hF.path.symm, hF.start, hF.out, hF.last.symm⟩
  have e₁ : x₁ (l₁ + (m₁ - l₁)) = x₁ m₁ := by rw [show l₁ + (m₁ - l₁) = m₁ by omega]
  have e₂ : x₂ (l₂ + (m₂ - l₂)) = x₂ m₂ := by rw [show l₂ + (m₂ - l₂) = m₂ by omega]
  have e₃ : x₃ (l₃ + (m₃ - l₃)) = x₃ m₃ := by rw [show l₃ + (m₃ - l₃) = m₃ by omega]
  have outlay : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α β (L m) y h M →
      ∀ l, 1 ≤ l → l ≤ M → y l ∉ layer ends s c W r₃ := fun hE l h1 h2 hl =>
    hE.out l h1 h2 (hWL r₃ hl)
  refine ⟨σ, hσ, hadmσ, hstσ, hL', hlay, hmissσ, hb₃T', hβσ, hβα₀, _, _, _, _, _, _,
    m₁ - l₁, m₂ - l₂, m₃ - l₃, sw hF₁, sw hF₂, sw hF₃, e₁, e₂, e₃, by omega, ?_, ?_⟩
  · simpa using outlay hE₁ l₁ hl₁1 hl₁.le
  · simpa using outlay hE₂ l₂ hl₂1 hl₂.le

end GoldbergSeymour

-- Source module GoldbergSeymour.LevelCaseII
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's Lemma 4.1 for levels, Case II (`β = δ n`): the reduction step, given (7)

`level_caseII`: as in Case I, with `β = δ n`, two exits `P₁` (from `b₁`) and `P₃` (from `b₃`) of
`L m` with different ends, `b₁` in the layer of `b₃`, and `γ` missing at `b₃` (Jing's `η`). Let
`φγ = c / (G − L m, α, γ)` and `σ = φγ / P₃`. *Assuming* Jing's claim (7) — every
`α₀`/`δ n`-exit path of stage `n` under `σ` starts where one starts under `c` — the level `T'` of
`b₃` under `σ` has `δ n` missing at `b₃`, and the suffixes of `P₁`, `P₃` after `T'` are
`δ n`/`γ`-exit paths of `T'` with different ends, the first starting outside the layer of `b₃` and
the second at `b₃` or outside it. So the new counterexample has `Q = 0`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V}
  {w : ℕ → V} {m : ℕ}

set_option maxHeartbeats 1600000 in
/-- **Case II of Jing's Lemma 4.1 for levels: the reduction step, given claim (7).** -/
theorem level_caseII [Fintype ι] (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hadm : Adm ends s e c α₀ (n + 1))
    (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hαT : ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α₀) (hαδ : α₀ ≠ δ n)
    (hel : Elementary ends s c (L m))
    {α : Fin k} (hα₀α : α₀ ≠ α) {z : V} (hz : z ∈ L m)
    (hzα : Misses ends s c z α)
    {x₁ x₃ : ℕ → V} {g₁ g₃ : ℕ → ι} {m₁ m₃ : ℕ}
    (hE₁ : IsExit ends s c α (δ n) (L m) x₁ g₁ m₁) (hE₃ : IsExit ends s c α (δ n) (L m) x₃ g₃ m₃)
    (h13 : x₁ m₁ ≠ x₃ m₃) {i₃ r₃ : ℕ} (hi₃ : i₃ < m) (hb₃i : x₃ 0 ∉ L i₃)
    (hb₃ : x₃ 0 ∈ layer ends s c (insert (w i₃) (L i₃)) r₃)
    (hb₃min : ∀ r' < r₃, x₃ 0 ∉ layer ends s c (insert (w i₃) (L i₃)) r')
    (hb₁ : x₁ 0 ∈ layer ends s c (insert (w i₃) (L i₃)) r₃)
    (helLev : ∀ σ' : ι → Fin k, ProperOn ends s σ' → Adm ends s e σ' α₀ (n + 1) → ∀ L' w',
      IsLevels ends s σ' e α₀ δ n L' w' (i₃ + 1) → Elementary ends s σ' (L' (i₃ + 1)))
    {γ : Fin k} (hγ : Misses ends s c (x₃ 0) γ)
    (hEx : ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ),
      IsExit ends s (kempeSwap ends (kempeSwap ends c α γ {u | u ∉ L m}) γ (δ n)
        (pathSet x₃ m₃)) α₀ (δ n) (stage ends s c e α₀ δ n) y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ),
        IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) y₁ h₁ M₁ ∧ y₁ 0 = y 0) :
    ∃ σ : ι → Fin k, ProperOn ends s σ ∧ Adm ends s e σ α₀ (n + 1) ∧
      stage ends s σ e α₀ δ n = stage ends s c e α₀ δ n ∧
      IsLevels ends s σ e α₀ δ n
        (fun j => if j ≤ i₃ then L j else clo ends s σ (insert (w i₃) (L i₃))) w (i₃ + 1) ∧
      layer ends s σ (insert (w i₃) (L i₃)) r₃ = layer ends s c (insert (w i₃) (L i₃)) r₃ ∧
      (∀ v ∈ L m, v ≠ x₃ 0 → ∀ d, Misses ends s c v d ↔ Misses ends s σ v d) ∧
      x₃ 0 ∈ clo ends s σ (insert (w i₃) (L i₃)) ∧ Misses ends s σ (x₃ 0) (δ n) ∧
      ∃ (y₁ y₃ : ℕ → V) (h₁ h₃ : ℕ → ι) (M₁ M₃ : ℕ),
        IsExit ends s σ (δ n) γ (clo ends s σ (insert (w i₃) (L i₃))) y₁ h₁ M₁ ∧
        IsExit ends s σ (δ n) γ (clo ends s σ (insert (w i₃) (L i₃))) y₃ h₃ M₃ ∧
        y₁ M₁ = x₁ m₁ ∧ y₃ M₃ = x₃ m₃ ∧
        y₁ 0 ∉ layer ends s c (insert (w i₃) (L i₃)) r₃ ∧
        (y₃ 0 = x₃ 0 ∨ y₃ 0 ∉ layer ends s c (insert (w i₃) (L i₃)) r₃) := by
  set T := stage ends s c e α₀ δ n with hTdef
  set W := insert (w i₃) (L i₃) with hWdef
  have hTL : T ⊆ L m := hL.stage_subset m le_rfl
  have hcl : Closed ends s c (L m) := hL.closed le_rfl
  have hLi : L i₃ ⊆ L m := hL.mono hi₃.le le_rfl
  have hLsucc : L (i₃ + 1) = clo ends s c W := (hL.2 i₃ hi₃).2
  have hWL : ∀ r, layer ends s c W r ⊆ L m := fun r =>
    (layer_subset_clo W r).trans (hLsucc ▸ hL.mono (by omega) le_rfl)
  have hβ : ∀ v ∈ L m, ¬ Misses ends s c v (δ n) := hE₁.notMissing_snd hcl ⟨z, hz, hzα⟩
  have hb₃L : x₃ 0 ∈ L m := hE₃.start
  have hγβ : γ ≠ δ n := fun h => hβ _ hb₃L (h ▸ hγ)
  have hαβ : α ≠ δ n := fun h => hβ z hz (h ▸ hzα)
  have hb₃T : x₃ 0 ∉ T := fun h => hb₃i (hL.stage_subset i₃ hi₃.le h)
  have hγα₀ : α₀ ≠ γ := by
    intro h
    obtain ⟨z₀, hz₀, hz₀α⟩ := hαT
    exact hel z₀ (hTL hz₀) _ hb₃L (fun h' => hb₃T (h' ▸ hz₀)) α₀ hz₀α (h ▸ hγ)
  -- the exits of `L m` are determined by their starts
  have eqEnd : ∀ {y y' : ℕ → V} {h h' : ℕ → ι} {M M' : ℕ}, IsExit ends s c α (δ n) (L m) y h M →
      IsExit ends s c α (δ n) (L m) y' h' M' → y 0 = y' 0 → y M = y' M' := fun hE hE' h0 =>
    hE.eq_end_of_eq_start hc hcl ⟨z, hz, hzα⟩ hE' h0
  -- φγ: swap `α`, `γ` outside `L m`
  obtain ⟨hL₁, hst₁⟩ := hL.swap_out' hc hloop hadm.lower hEU hαT hαδ hz hb₃L hzα hγ hα₀α hγα₀
  have hK₁ : KempeClosed ends s c α γ {u | u ∉ L m} := hcl.kempeClosed_compl hz hb₃L hzα hγ
  set c₁ := kempeSwap ends c α γ {u | u ∉ L m} with hc₁def
  have hc₁ : ProperOn ends s c₁ := hc.kempeSwap hK₁
  have hAg₁ : AgreeAt ends s c c₁ (L m) := agreeAt_kempeSwap_of_disjoint hK₁ fun v hv h => h hv
  have hE₁' := hE₁.swap_out hcl hz hzα hb₃L hγ hαβ hγβ
  have hE₃' := hE₃.swap_out hcl hz hzα hb₃L hγ hαβ hγβ
  have hγ₁ : Misses ends s c₁ (x₃ 0) γ := (hAg₁.misses_iff hb₃L γ).mp hγ
  -- σ: swap `γ`, `β` on `P₃`
  have hK₂ : KempeClosed ends s c₁ γ (δ n) (pathSet x₃ m₃) :=
    hE₃'.path.kempeClosed hc₁ hE₃'.one_le (Or.inl hγ₁) hE₃'.last
  set σ := kempeSwap ends c₁ γ (δ n) (pathSet x₃ m₃) with hσdef
  have hσ : ProperOn ends s σ := hc₁.kempeSwap hK₂
  have pathL : ∀ v ∈ L m, v ∈ pathSet x₃ m₃ → v = x₃ 0 := by
    intro v hv hvP
    obtain ⟨l, hl, rfl⟩ := mem_pathSet.mp hvP
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rfl
    · exact absurd hv (hE₃.out l hl0 hl)
  have hx0P : x₃ 0 ∈ pathSet x₃ m₃ := mem_pathSet.mpr ⟨0, Nat.zero_le _, rfl⟩
  have hAg₂ : AgreeAt ends s c₁ σ ((L m).erase (x₃ 0)) := by
    intro i hi v hv hI
    obtain ⟨hvx, hvL⟩ := mem_erase.mp hv
    by_cases hcol : c₁ i = γ ∨ c₁ i = δ n
    · by_cases h1 : (ends i).1 ∈ pathSet x₃ m₃
      · exfalso
        have h2 := (hK₂ i hi hcol).mp h1
        have hvP : v ∈ pathSet x₃ m₃ := by
          rcases hI with h | h
          · exact h ▸ h1
          · exact h ▸ h2
        exact hvx (pathL v hvL hvP)
      · exact (kempeSwap_of_first_notMem h1).symm
    · push Not at hcol
      exact (kempeSwap_eq_of_ne hcol.1 hcol.2).symm
  have hAgIn₂ : AgreeIn ends s c₁ σ (L m) := by
    intro i hi h1 h2
    by_cases hcol : c₁ i = γ ∨ c₁ i = δ n
    · by_cases hP1 : (ends i).1 ∈ pathSet x₃ m₃
      · exfalso
        have hP2 := (hK₂ i hi hcol).mp hP1
        exact hloop i ((pathL _ h1 hP1).trans (pathL _ h2 hP2).symm)
      · exact (kempeSwap_of_first_notMem hP1).symm
    · push Not at hcol
      exact (kempeSwap_eq_of_ne hcol.1 hcol.2).symm
  have agZ : ∀ Z : Finset V, Z ⊆ L m → x₃ 0 ∉ Z → AgreeAt ends s c σ Z := fun Z hZ hxZ =>
    hAg₁.trans hAg₂ Z hZ (fun v hv => mem_erase.mpr ⟨fun h => hxZ (h ▸ hv), hZ hv⟩)
  have hAgT : AgreeAt ends s c σ T := agZ T hTL hb₃T
  have hstσ : stage ends s σ e α₀ δ n = T := stage_eq_of_agree_adm hc hloop hadm.lower hEU hAgT n le_rfl
  have hadmσ : Adm ends s e σ α₀ (n + 1) := hadm.of_agreeAt' hAgT
  have hclT' : Closed ends s σ T := by rw [← hstσ]; exact stage_closed n
  -- the levels up to `i₃` and the step `i₃` under `σ`
  have hLσ : IsLevels ends s σ e α₀ δ n L w i₃ :=
    (hL.trunc hi₃.le).of_agree hc hloop hσ hstσ (agZ _ hLi hb₃i) hαT hαδ hEx
  have hstep : EarStep ends s σ α₀ (δ n) (stage ends s σ e α₀ δ n) (L i₃) (w i₃) := by
    rw [hstσ]
    exact (hL.2 i₃ hi₃).1.of_agree hc hloop hσ (hL.stage_subset i₃ hi₃.le) (stage_closed n)
      hclT' (agZ _ hLi hb₃i) hαT hαδ hEx
  set T' := clo ends s σ W with hT'def
  have hL' : IsLevels ends s σ e α₀ δ n (fun j => if j ≤ i₃ then L j else T') w (i₃ + 1) := by
    refine ⟨by simp only [if_pos (Nat.zero_le _)]; rw [hstσ, hL.1], fun j hj => ?_⟩
    rcases Nat.lt_or_ge j i₃ with hji | hji
    · obtain ⟨hs, he'⟩ := hLσ.2 j hji
      simp only [if_pos hji.le, if_pos (show j + 1 ≤ i₃ by omega)]
      exact ⟨hs, he'⟩
    · obtain rfl : j = i₃ := by omega
      simp only [if_pos le_rfl, if_neg (show ¬ j + 1 ≤ j by omega)]
      exact ⟨hstep, rfl⟩
  -- the layers up to `r₃` are unchanged
  have hlay : layer ends s σ W r₃ = layer ends s c W r₃ := by
    rcases Nat.eq_zero_or_pos r₃ with h0 | hr
    · rw [h0]; rfl
    · have hA : AgreeAt ends s c σ (layer ends s c W (r₃ - 1)) :=
        agZ _ (hWL _) (hb₃min _ (by omega))
      exact layer_congr hA r₃ (by omega)
  have hlayT' : layer ends s c W r₃ ⊆ T' := hlay ▸ layer_subset_clo W r₃
  have hb₃T' : x₃ 0 ∈ T' := hlayT' hb₃
  have hb₁T' : x₁ 0 ∈ T' := hlayT' hb₁
  have hβσ : Misses ends s σ (x₃ 0) (δ n) := by
    rw [misses_kempeSwap_of_mem_iff hK₂ hx0P, Equiv.swap_apply_right]; exact hγ₁
  -- missing colours away from `b₃`
  have hmissσ : ∀ v ∈ L m, v ≠ x₃ 0 → ∀ d, Misses ends s c v d ↔ Misses ends s σ v d := by
    intro v hv hvx d
    have hA : AgreeAt ends s c σ {v} := agZ {v} (by simpa using hv) (by simpa using hvx.symm)
    exact hA.misses_iff (mem_singleton_self v) d
  -- `P₁` avoids `P₃`
  have avoid : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α (δ n) (L m) y h M →
      IsExit ends s c₁ γ (δ n) (L m) y h M → y M ≠ x₃ m₃ → ∀ l ≤ M, y l ∉ pathSet x₃ m₃ := by
    intro y h M hE hE' hne l hl hP
    have h0P := (hE'.path.mem_iff_of_closed hK₂ l hl).mp hP
    exact hne (eqEnd hE hE₃ (pathL _ hE.start h0P))
  have hP₁ : IsChainPath ends s σ γ (δ n) x₁ g₁ m₁ := hE₁'.path.kempeSwap_same _
  have hP₃ : IsChainPath ends s σ γ (δ n) x₃ g₃ m₃ := hE₃'.path.kempeSwap_same _
  have ha₁ : MissAB ends s σ γ (δ n) (x₁ m₁) := hE₁'.last.kempeSwap hK₂
  have ha₃ : MissAB ends s σ γ (δ n) (x₃ m₃) := hE₃'.last.kempeSwap hK₂
  have helT' : Elementary ends s σ T' := by
    have := helLev σ hσ hadmσ _ w hL'
    simpa using this
  have hclT'' : Closed ends s σ T' := clo_closed W
  have outT : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α (δ n) (L m) y h M →
      y M ∉ L m := fun hE => hE.out _ hE.one_le le_rfl
  have hne₃ : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α (δ n) (L m) y h M →
      y M ≠ x₃ 0 := fun hE h => outT hE (h ▸ hb₃L)
  have hb₃m : MissAB ends s σ γ (δ n) (x₃ 0) := Or.inr hβσ
  have hnone : x₁ m₁ ∉ T' ∧ x₃ m₃ ∉ T' := by
    have key : ∀ a, a ∈ T' → a ≠ x₃ 0 → MissAB ends s σ γ (δ n) a →
        x₁ m₁ ∈ T' ∧ x₃ m₃ ∈ T' := by
      intro a ha hax ham
      rcases ham with haγ | haβ
      · have hK : KempeClosed ends s σ γ (δ n) {u | u ∈ T'} :=
          hclT''.kempeClosed ha hb₃T' haγ hβσ
        exact ⟨(hP₁.mem_iff_of_closed hK m₁ le_rfl).mpr hb₁T',
          (hP₃.mem_iff_of_closed hK m₃ le_rfl).mpr hb₃T'⟩
      · exact absurd hβσ (helT' a ha _ hb₃T' hax (δ n) haβ)
    have all2 : x₁ m₁ ∈ T' ∧ x₃ m₃ ∈ T' → False := fun ⟨i1, i3⟩ =>
      not_three_missAB helT' hb₃T' i1 i3 (hne₃ hE₁).symm (hne₃ hE₃).symm h13 hb₃m ha₁ ha₃
    exact ⟨fun h => all2 (key _ h (hne₃ hE₁) ha₁), fun h => all2 (key _ h (hne₃ hE₃) ha₃)⟩
  -- the second vertex of `P₁` lies in `T'`
  have hy₁1 : x₁ 1 ∈ T' := by
    by_contra hout
    have hJ := hE₁.path.joins 1 le_rfl hE₁.one_le
    simp only [Nat.sub_self] at hJ
    have hb : IsBoundary ends T' (g₁ 1) := hJ.symm.isBoundary hb₁T' hout
    have hcolc : c (g₁ 1) = δ n := hE₁.first_colour hcl ⟨z, hz, hzα⟩
    have hcol₁ : c₁ (g₁ 1) = δ n := by
      rw [← hAg₁ _ (hE₁.path.mem 1 le_rfl hE₁.one_le) _ hE₁.start hJ.symm.incident_left]
      exact hcolc
    have hfirst : (ends (g₁ 1)).1 ∉ pathSet x₃ m₃ := by
      rcases hJ with ⟨e1, _⟩ | ⟨e1, _⟩
      · rw [e1]; exact avoid hE₁ hE₁' h13 1 hE₁.one_le
      · rw [e1]; exact avoid hE₁ hE₁' h13 0 (Nat.zero_le _)
    have hcolσ : σ (g₁ 1) = δ n := by rw [hσdef, kempeSwap_of_first_notMem hfirst, hcol₁]
    exact hclT'' _ (hE₁.path.mem 1 le_rfl hE₁.one_le) hb _ hb₃T' (by rw [hcolσ]; exact hβσ)
  obtain ⟨l₁, hl₁, hl₁T, hlast₁, hF₁⟩ := exists_exit_suffix hP₁ hb₁T' hnone.1 ha₁
  obtain ⟨l₃, hl₃, -, -, hF₃⟩ := exists_exit_suffix hP₃ hb₃T' hnone.2 ha₃
  have hl₁1 : 1 ≤ l₁ := by
    by_contra h0
    exact hlast₁ 1 (by omega) hE₁.one_le hy₁1
  have sw : ∀ {x : ℕ → V} {g : ℕ → ι} {M : ℕ}, IsExit ends s σ γ (δ n) T' x g M →
      IsExit ends s σ (δ n) γ T' x g M := fun hF =>
    ⟨hF.one_le, hF.path.symm, hF.start, hF.out, hF.last.symm⟩
  have e₁ : x₁ (l₁ + (m₁ - l₁)) = x₁ m₁ := by rw [show l₁ + (m₁ - l₁) = m₁ by omega]
  have e₃ : x₃ (l₃ + (m₃ - l₃)) = x₃ m₃ := by rw [show l₃ + (m₃ - l₃) = m₃ by omega]
  have outlay : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α (δ n) (L m) y h M →
      ∀ l, 1 ≤ l → l ≤ M → y l ∉ layer ends s c W r₃ := fun hE l h1 h2 hl =>
    hE.out l h1 h2 (hWL r₃ hl)
  refine ⟨σ, hσ, hadmσ, hstσ, hL', hlay, hmissσ, hb₃T', hβσ, _, _, _, _, m₁ - l₁, m₃ - l₃,
    sw hF₁, sw hF₃, e₁, e₃, ?_, ?_⟩
  · simpa using outlay hE₁ l₁ hl₁1 hl₁.le
  · rcases Nat.eq_zero_or_pos l₃ with h0 | hpos
    · left; simp [h0]
    · right; simpa using outlay hE₃ l₃ hpos hl₃.le

end GoldbergSeymour

-- Source module GoldbergSeymour.LevelEarsTransfer
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Ears stay in a region of agreement

`EarsIn.transfer`: let `T` be closed and elementary under `c'`, closed under `c`, `α₀` missing in
`T`, `c` and `c'` agreeing at `T` and inside `Z ⊇ T`, all `α₀`/`d`-ears of `T` under `c` lying in
`Z`, and all exit paths of `T` under `c` starting at the same vertex. Then all ears under `c'` lie
in `Z` too: an ear under `c'` starts with an edge that under `c` starts an ear (inside `Z`, hence
the same path under `c'`) or an exit path; in the latter case `c'` has an exit path (from the
chain of the vertex missing `α₀`) starting where every exit path under `c` starts
(`exitStart_of_earsIn`), i.e. at the start of the ear: impossible (`not_ear_exit`).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {α₀ : Fin k}

set_option maxHeartbeats 800000 in
/-- **Ears stay in a region of agreement.** -/
theorem EarsIn.transfer [Fintype ι] (hc : ProperOn ends s c)
    (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {c' : ι → Fin k} (hc' : ProperOn ends s c') {d : Fin k}
    {T Z : Finset V} (hTZ : T ⊆ Z) (hcl : Closed ends s c T) (hcl' : Closed ends s c' T)
    (hel' : Elementary ends s c' T) {z₀ : V} (hz₀ : z₀ ∈ T) (hz₀α : Misses ends s c z₀ α₀)
    (hαd : α₀ ≠ d) (hAgT : AgreeAt ends s c c' T) (hAgZ : AgreeCols ends s c c' Z α₀ d)
    (hears : EarsIn ends s c α₀ d T Z)
    (huniq : ∀ (y y' : ℕ → V) (h h' : ℕ → ι) (M M' : ℕ), IsExit ends s c α₀ d T y h M →
      IsExit ends s c α₀ d T y' h' M' → y 0 = y' 0) :
    EarsIn ends s c' α₀ d T Z := by
  intro D Dg MD hD hMD1 hD0 hDM hDint l hl
  rcases Nat.lt_or_ge MD 2 with hlt | hge
  · obtain rfl : MD = 1 := by omega
    rcases Nat.lt_or_ge l 1 with h0 | h1
    · obtain rfl : l = 0 := by omega
      exact hTZ hD0
    · obtain rfl : l = 1 := by omega
      exact hTZ hDM
  have hz₀α' : Misses ends s c' z₀ α₀ := (hAgT.misses_iff hz₀ α₀).mp hz₀α
  have hJ1 := hD.joins 1 le_rfl hMD1
  simp only [Nat.sub_self] at hJ1
  have hb1 : IsBoundary ends T (Dg 1) := hJ1.symm.isBoundary hD0 (hDint 1 (by omega) (by omega))
  have hmem := hD.mem 1 le_rfl hMD1
  have hcol' : c' (Dg 1) = d := by
    rcases hD.col 1 le_rfl hMD1 with h' | h'
    · exact absurd (h' ▸ hz₀α') (hcl' _ hmem hb1 z₀ hz₀)
    · exact h'
  have hcol : c (Dg 1) = d := by
    rw [hAgT _ hmem _ hD0 hJ1.symm.incident_left]; exact hcol'
  have hαX : ∀ i ∈ s, IsBoundary ends T i → c i ≠ α₀ := fun i hi hb hci =>
    hcl i hi hb z₀ hz₀ (hci ▸ hz₀α)
  obtain ⟨x, g, M', hQ, hM'1, hx0, hg1, hcase⟩ :=
    exit_or_return (c := c) hc hloop hαd hαX hD0 hmem hb1 hJ1.symm.incident_left hcol
  rcases hcase with ⟨hxT, hxint⟩ | hE
  · -- the ear under `c` lies in `Z` and is the same path under `c'`
    have hZ := hears x g M' hQ hM'1 (hx0 ▸ hD0) hxT hxint
    have hQ' : IsChainPath ends s c' α₀ d x g M' := hQ.of_agreeCols hAgZ hZ
    have agree := hD.agree_of_first hc' hQ' hx0.symm (fun _ _ => hg1.symm)
    have hMM : MD = M' := by
      rcases Nat.lt_trichotomy MD M' with h | h | h
      · exact absurd ((agree MD le_rfl h.le).1 ▸ hDM) (hxint MD (by omega) h)
      · exact h
      · exact absurd ((agree M' h.le le_rfl).1.symm ▸ hxT) (hDint M' (by omega) h)
    subst hMM
    rw [(agree l hl hl).1]; exact hZ l hl
  · -- an exit path under `c` from the start of the ear
    exfalso
    -- `d` is missing nowhere in `T` under `c'`
    have hdT : ∀ v ∈ T, ¬ Misses ends s c' v d := fun v hv hm =>
      hcl' _ hmem hb1 v hv (by rw [hcol']; exact hm)
    -- the chain of `z₀` under `c'` leaves `T`: an exit path under `c'`
    obtain ⟨i₀, hi₀, hI₀, hc₀⟩ : ∃ i ∈ s, Incident ends i z₀ ∧ c' i = d := by
      have h := hdT z₀ hz₀
      unfold Misses at h
      push Not at h
      exact h
    obtain ⟨w', hw'z, hw'm, hrz⟩ :=
      exists_other_end hc' hloop hαd (Or.inl hz₀α') hi₀ hI₀ (Or.inr hc₀)
    have hw'T : w' ∉ T := by
      intro hw'
      rcases hw'm with h | h
      · exact hel' w' hw' z₀ hz₀ hw'z α₀ h hz₀α'
      · exact hdT w' hw' h
    obtain ⟨y, h, M, hF, -⟩ := exists_exit_of_reachable hrz.symm hz₀ hw'T hw'm
    obtain ⟨y₁, h₁, M₁, hF₁, hy₁⟩ :=
      exitStart_of_earsIn hc hloop hc' hcl hcl' ⟨z₀, hz₀, hz₀α⟩ hαd hAgT hAgZ hears y h M hF
    have hstart : y 0 = D 0 := by
      rw [← hy₁, huniq _ _ _ _ _ _ hF₁ hE, hx0]
    exact not_ear_exit hc' hcl' ⟨z₀, hz₀, hz₀α'⟩ hD hge hD0 hDM hDint hF hstart

end GoldbergSeymour

-- Source module GoldbergSeymour.LevelA3Iter
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's iteration (Lemma 4.5) for levels

`LevelA3State` is `A3State` with the rung `T = clo (insert (w j) (L j))` (level `j + 1` over
stage `n`) in place of a stage: a colouring `c` under which `L 0, …, L j` are still levels and
the step `j` is still an ear step, a prefix `S` of `T` (a layer of `insert (w j) (L j)`), the
current colour `α`, and Jing's claim (a_i): when `α = δ n`, the `α₀`/`δ n`-ears of stage `n` lie
in a set avoided by the rest of the `π`/`α` chain. One step (`LevelA3State.step`) keeps the
stage-`n` exit start in all three cases of Jing (`α' = δ n`, `α = δ n`, neither), hence the
levels, and strictly enlarges the prefix; so no state exists (`LevelA3State.false`).
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}

/-- The level `j + 1` built from levels `L 0, …, L j` and an ear step at `j`. -/
theorem IsLevels.succ {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
    {L : ℕ → Finset V} {w : ℕ → V} {j : ℕ} (hL : IsLevels ends s c e α₀ δ n L w j)
    (hs : EarStep ends s c α₀ (δ n) (stage ends s c e α₀ δ n) (L j) (w j)) :
    IsLevels ends s c e α₀ δ n
      (fun t => if t ≤ j then L t else clo ends s c (insert (w j) (L j))) w (j + 1) := by
  refine ⟨by simp only [if_pos (Nat.zero_le _)]; exact hL.1, fun t ht => ?_⟩
  rcases Nat.lt_or_ge t j with htj | htj
  · obtain ⟨h1, h2⟩ := hL.2 t htj
    simp only [if_pos htj.le, if_pos (show t + 1 ≤ j by omega)]
    exact ⟨h1, h2⟩
  · obtain rfl : t = j := by omega
    simp only [if_pos le_rfl, if_neg (show ¬ t + 1 ≤ t by omega)]
    exact ⟨hs, by simp⟩

/-- The invariants of Jing's recursion (Lemma 4.5) on a level. -/
structure LevelA3State (ends : ι → V × V) (s : Finset ι) (e : ι) (α₀ : Fin k) (δ : ℕ → Fin k)
    (n : ℕ) (L : ℕ → Finset V) (w : ℕ → V) (j : ℕ) (z : V) (π : Fin k) (F₁ F₂ : Finset ι)
    (a₁ a₂ u v : V) (c : ι → Fin k) (S : Finset V) (α : Fin k) : Prop where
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
  col : ∀ i ∈ F₁ ∪ F₂, i ∈ s → Allowed ends s c S α (c i)
  uMiss : ∃ a, Allowed ends s c S α a ∧ Misses ends s c u a
  vMiss : ∃ b, Allowed ends s c S α b ∧ Misses ends s c v b
  chainE : ∃ (p : ℕ → V) (q : ℕ → ι) (M lx : ℕ), IsChainPath ends s c π α p q M ∧ 1 ≤ M ∧
    p 0 = z ∧ MissAB ends s c π α (p M) ∧ (∀ l, lx < l → l ≤ M → p l ∉ S) ∧
    (∀ i ∈ F₁ ∪ F₂, i ∈ s → c i = α → ∃ l, lx < l ∧ l ≤ M ∧ q l = i) ∧
    (α = δ n → ∃ Z : Finset V, stage ends s c e α₀ δ n ⊆ Z ∧
      EarsIn ends s c α₀ (δ n) (stage ends s c e α₀ δ n) Z ∧ ∀ l, lx < l → l ≤ M → p l ∉ Z)

variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {j : ℕ}
  {z : V} {π : Fin k} {F₁ F₂ : Finset ι} {a₁ a₂ u v : V}

set_option maxHeartbeats 3000000 in
/-- **One step of Jing's recursion on a level.** -/
theorem LevelA3State.step [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hEUn : ExitUniq ends s e k n) (hαδ : α₀ ≠ δ n) (hπα₀ : π ≠ α₀) (hπδ : π ≠ δ n)
    (helSt : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) →
      Elementary ends s c' (stage ends s c' e α₀ δ n))
    (helLev : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) → ∀ L',
      IsLevels ends s c' e α₀ δ n L' w (j + 1) → Elementary ends s c' (L' (j + 1)))
    (huv : u ≠ v) (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : LevelA3State ends s e α₀ δ n L w j z π F₁ F₂ a₁ a₂ u v c S α) :
    ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
      LevelA3State ends s e α₀ δ n L w j z π F₁ F₂ a₁ a₂ u v c' S' α' ∧ S ⊂ S' := by
  obtain ⟨hc, hadm, ⟨z₀, hz₀, hz₀α⟩, hlev, hstep, ⟨r, hSeq⟩, hzS, hzπ, hπα, hαα₀, ha₁, ha₂,
    huS, hvS, hcol, ⟨a, ha, hua⟩, ⟨b, hb, hvb⟩,
    ⟨p, q, M, lx, hP, hM, hp0, hpM, havoid, hFe, hearsI⟩⟩ := h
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
  obtain ⟨huT, hvT, hnoα, ⟨i₁, hi₁F, hi₁s, hb₁, hc₁⟩, ⟨i₂, hi₂F, hi₂s, hb₂, hc₂⟩⟩ :=
    two_alpha_boundary hcl hel hST ha₁ ha₂ hR₁ hR₂ hcol huS hvS huv ha hb hua hvb
  have hne12 : i₁ ≠ i₂ := fun h12 =>
    Finset.disjoint_left.mp hdisj hi₁F (h12 ▸ hi₂F)
  obtain ⟨l₁, hl₁, hl₁M, hq₁⟩ := hFe i₁ (mem_union_left _ hi₁F) hi₁s hc₁
  obtain ⟨l₂, hl₂, hl₂M, hq₂⟩ := hFe i₂ (mem_union_right _ hi₂F) hi₂s hc₂
  obtain ⟨Lx, hlxL, hLM, hpLT, -, hE⟩ :=
    exists_exit_after hel hP hM (hp0 ▸ hzT) (hp0 ▸ hzπ) hpM hnoα hl₁ hl₁M hl₂ hl₂M
      (hq₁ ▸ hb₁) (hq₂ ▸ hb₂) (by rw [hq₁, hq₂]; exact hne12)
  have hx'S : p Lx ∉ S := havoid Lx hlxL hLM.le
  have hzx' : z ≠ p Lx := fun h' => hx'S (h' ▸ hzS)
  obtain ⟨α', hα'⟩ := exists_misses hdeg s c (p Lx)
  have hα'π : α' ≠ π := fun h' => hel _ hpLT z hzT hzx'.symm α' hα' (h' ▸ hzπ)
  have hα'α : α' ≠ α := fun h' => hnoα _ hpLT (h' ▸ hα')
  have hα'α₀ : α' ≠ α₀ := fun h' =>
    hel _ hpLT z₀ (hST (hT₀S hz₀)) (fun h'' => hx'S (h'' ▸ hT₀S hz₀)) α' hα' (h' ▸ hz₀α)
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
  -- the rank of the new exit vertex
  have hexr : ∃ m, p Lx ∈ layer ends s c W m := ⟨_, hpLT⟩
  obtain ⟨r', hr', hmin⟩ :
      ∃ r', p Lx ∈ layer ends s c W r' ∧ ∀ m < r', p Lx ∉ layer ends s c W m :=
    ⟨Nat.find hexr, Nat.find_spec hexr, fun m hm => Nat.find_min hexr hm⟩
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
          rcases hpath with h' | h' | ⟨hE1, -⟩
          · rcases hcolI with h'' | h''
            · exact hπα₀ (h'.symm.trans h'')
            · exact hπδ (h'.symm.trans h'')
          · rcases hcolI with h'' | h''
            · exact hα'α₀ (h'.symm.trans h'')
            · exact hA (h'.symm.trans h'')
          · obtain ⟨l, hl, hl'⟩ := mem_pathSet.mp hE1
            exact hZav (Lx + l) (by omega) (by omega) (by rw [show p (Lx + l) = _ from hl']; exact h1)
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
  have hcolF : ∀ i ∈ F₁ ∪ F₂, i ∈ s → c i ≠ α' := by
    intro i hiF hi hci
    rcases hcol i hiF hi with h' | ⟨w, hw, hwd⟩
    · exact hα'α (hci.symm.trans h')
    · exact hel w (hST hw) (p Lx) hpLT (fun h' => hx'S (h' ▸ hw)) α' (hci ▸ hwd) hα'
  have hmissT : ∀ x d, Misses ends s c x d → Allowed ends s c S α d →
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
  -- the uniqueness of the stage-`n` exit start under `c`
  have huniqc : ∀ (y y' : ℕ → V) (h h' : ℕ → ι) (N N' : ℕ),
      IsExit ends s c α₀ (δ n) T₀ y h N → IsExit ends s c α₀ (δ n) T₀ y' h' N' → y 0 = y' 0 :=
    fun y y' h h' N N' hF hF' => exit_start_eq hc hEUn hadm.lower ⟨z₀, hz₀, hz₀α⟩ hF hF'
  refine ⟨c₃, S', α', ⟨hc₃p, hadm₃, ⟨z₀, by rw [hst₃]; exact hz₀, hz₀α₃⟩, hlev₃, hstep₃,
    ⟨r', rfl⟩, hSS' hzS, (hAt.misses_iff hzE π).mp hzπ, hα'π.symm, hα'α₀, hSS' ha₁, hSS' ha₂,
    fun h' => huT (hS'T h'), fun h' => hvT (hS'T h'), ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hiF hi
    apply hallowed
    rcases hcol₃ i with h' | h' | h'
    · rcases hcol₂ i with h'' | h'' | h'' | h''
      · exact Or.inl (by rw [h', h'']; exact hcol i hiF hi)
      · exact Or.inr (Or.inl (h'.trans h''))
      · exact Or.inr (Or.inr (Or.inl (h'.trans h'')))
      · exact Or.inr (Or.inr (Or.inr (h'.trans h'')))
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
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
      refine ⟨T, by rw [hst₃]; exact hT₀T, ?_, fun l hl hlM h' => haft₂ l (by omega) hlM h'⟩
      rw [hst₃]
      have hears : EarsIn ends s c α₀ (δ n) T₀ T :=
        earsIn_of_closed hT₀T hcl (hT₀T hz₀) hpLT hz₀α (hA ▸ hα')
      have hel₃ : Elementary ends s c₃ T₀ := by
        have := helSt c₃ hc₃p hadm₃
        rwa [hst₃] at this
      exact EarsIn.transfer hc hloop hc₃p hT₀T hclT₀ hclT₀' hel₃ hz₀ hz₀α hαδ hAgT₀
        (hIn.cols _ _) hears huniqc
  · exact (Finset.ssubset_iff_of_subset hSS').mpr ⟨p Lx, hx'S', hx'S⟩

/-- **No state exists** (Jing's Lemma 4.5 (III) with (II), on a level). -/
theorem LevelA3State.false [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hEUn : ExitUniq ends s e k n) (hαδ : α₀ ≠ δ n) (hπα₀ : π ≠ α₀) (hπδ : π ≠ δ n)
    (helSt : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) →
      Elementary ends s c' (stage ends s c' e α₀ δ n))
    (helLev : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) → ∀ L',
      IsLevels ends s c' e α₀ δ n L' w (j + 1) → Elementary ends s c' (L' (j + 1)))
    (huv : u ≠ v) (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : LevelA3State ends s e α₀ δ n L w j z π F₁ F₂ a₁ a₂ u v c S α) : False := by
  suffices key : ∀ N, ∀ (c : ι → Fin k) (S : Finset V) (α : Fin k),
      Fintype.card V - S.card ≤ N →
      ¬ LevelA3State ends s e α₀ δ n L w j z π F₁ F₂ a₁ a₂ u v c S α from
    key _ c S α le_rfl h
  intro N
  induction N with
  | zero =>
    intro c S α hN hS
    obtain ⟨c', S', α', hS', hlt⟩ :=
      hS.step hloop hdeg hEU hEUn hαδ hπα₀ hπδ helSt helLev huv hR₁ hR₂ hdisj
    have h1 := Finset.card_lt_card hlt
    have h2 := Finset.card_le_univ S'
    omega
  | succ N ih =>
    intro c S α hN hS
    obtain ⟨c', S', α', hS', hlt⟩ :=
      hS.step hloop hdeg hEU hEUn hαδ hπα₀ hπδ helSt helLev huv hR₁ hR₂ hdisj
    have h1 := Finset.card_lt_card hlt
    exact ih c' S' α' (by omega) hS'

end GoldbergSeymour

-- Source module GoldbergSeymour.LevelA3Init
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The first state of Jing's recursion on a level (Lemma 4.5, `φ₁`)

`LevelA3State.init`: `T` is closed and elementary under `c` and contains the level
`clo (insert (w j) (L j))`; `E` is an `α'`/`β`-exit path of `T` from `x = E 0`, which misses `α'`
and enters exactly at the layer `r` of `insert (w j) (L j)` (so `x ∉ L j`). With Jing's
hypothesis "if `β = δ n` then `P_ex` meets no `α₀`/`δ n`-ear of stage `n`", the three swaps of
`A3State.init` give a `LevelA3State`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {j : ℕ}
  {z : V} {π : Fin k} {F₁ F₂ : Finset ι} {a₁ a₂ u v : V}

set_option maxHeartbeats 3000000 in
/-- **The first state on a level** (Jing, `φ₁`). -/
theorem LevelA3State.init [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hEU : ∀ i < n, ExitUniq ends s e k i) (hEUn : ExitUniq ends s e k n) (hαδ : α₀ ≠ δ n)
    (hπα₀ : π ≠ α₀) (hπδ : π ≠ δ n)
    (helSt : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) →
      Elementary ends s c' (stage ends s c' e α₀ δ n))
    {c : ι → Fin k} (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ (n + 1))
    {z₀ : V} (hz₀ : z₀ ∈ stage ends s c e α₀ δ n) (hz₀α : Misses ends s c z₀ α₀)
    (hlev : IsLevels ends s c e α₀ δ n L w j)
    (hstep : EarStep ends s c α₀ (δ n) (stage ends s c e α₀ δ n) (L j) (w j))
    {T : Finset V} (hcl : Closed ends s c T) (hel : Elementary ends s c T)
    (hWT : clo ends s c (insert (w j) (L j)) ⊆ T)
    {α' β : Fin k} {E : ℕ → V} {Eg : ℕ → ι} {ME : ℕ} (hE : IsExit ends s c α' β T E Eg ME)
    (hα' : Misses ends s c (E 0) α') (hnoβ : ∀ w ∈ T, ¬ Misses ends s c w β)
    (hxj : E 0 ∉ L j) {r : ℕ} (hxr : E 0 ∈ layer ends s c (insert (w j) (L j)) r)
    (hxmin : ∀ m < r, E 0 ∉ layer ends s c (insert (w j) (L j)) m)
    (hzS : z ∈ layer ends s c (insert (w j) (L j)) r) (hzπ : Misses ends s c z π)
    (hπα' : π ≠ α')
    (ha₁ : a₁ ∈ layer ends s c (insert (w j) (L j)) r)
    (ha₂ : a₂ ∈ layer ends s c (insert (w j) (L j)) r)
    (huT : u ∉ T) (hvT : v ∉ T)
    (hcolF : ∀ i ∈ F₁ ∪ F₂, i ∈ s →
      Allowed ends s c (layer ends s c (insert (w j) (L j)) r) β (c i))
    (hinF : ∀ i ∈ F₁ ∪ F₂, i ∈ s → (ends i).1 ∈ T → (ends i).2 ∈ T → c i ≠ α')
    (houtF : ∀ i ∈ F₁ ∪ F₂, i ∈ s → ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) → c i ≠ π)
    (huMiss : ∃ a, Allowed ends s c (layer ends s c (insert (w j) (L j)) r) β a ∧
      Misses ends s c u a)
    (hvMiss : ∃ b, Allowed ends s c (layer ends s c (insert (w j) (L j)) r) β b ∧
      Misses ends s c v b)
    (hPex : β = δ n → ∃ Z : Finset V, stage ends s c e α₀ δ n ⊆ Z ∧
      EarsIn ends s c α₀ (δ n) (stage ends s c e α₀ δ n) Z ∧
      ∀ l, 1 ≤ l → l ≤ ME → E l ∉ Z) :
    ∃ (c' : ι → Fin k) (S : Finset V) (α : Fin k),
      LevelA3State ends s e α₀ δ n L w j z π F₁ F₂ a₁ a₂ u v c' S α := by
  set W := insert (w j) (L j) with hWdef
  set S₀ := layer ends s c W r with hS₀def
  set T₀ := stage ends s c e α₀ δ n with hT₀def
  have hS₀T : S₀ ⊆ T := (layer_subset_clo W r).trans hWT
  have hLjS₀ : L j ⊆ S₀ := (subset_insert _ _).trans (subset_layer W r)
  have hT₀Lj : T₀ ⊆ L j := hlev.stage_subset j le_rfl
  have hT₀T : T₀ ⊆ T := (hT₀Lj.trans hLjS₀).trans hS₀T
  have hxT : E 0 ∈ T := hE.start
  have hzT : z ∈ T := hS₀T hzS
  have hα'β : α' ≠ β := fun h' => hnoβ _ hxT (h' ▸ hα')
  have hπβ : π ≠ β := fun h' => hnoβ _ hzT (h' ▸ hzπ)
  have hxT₀ : E 0 ∉ T₀ := fun h => hxj (hT₀Lj h)
  have hα'α₀ : α' ≠ α₀ := fun h' =>
    hel _ hxT z₀ (hT₀T hz₀) (fun h'' => hxT₀ (h'' ▸ hz₀)) α' hα' (h' ▸ hz₀α)
  have hβα₀ : β ≠ α₀ := fun h' => hnoβ z₀ (hT₀T hz₀) (h' ▸ hz₀α)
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
    hxsame₂, hchg₂⟩ :=
    exit_swap_two hc₀ hloop hcl₀ hel₀ hzT hzπ₀ hπβ hα'β hπα'.symm hnoβ₀ hE₀ hα'₀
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
  have hsame : ∀ w ∈ T, ∀ d, d ≠ α' → d ≠ β →
      (Misses ends s c₃ w d ↔ Misses ends s c w d) := fun w hw d h1 h2 =>
    (hA₃.misses_iff hw d).symm.trans (hsame₂ w hw d h1 h2)
  have hAt : AgreeAt ends s c c₃ (T.erase (E 0)) :=
    (hA₀.trans hAt₂ _ (erase_subset _ _) Subset.rfl).trans hA₃ _ Subset.rfl (erase_subset _ _)
  have hIn : AgreeIn ends s c c₃ T := (hA₀.agreeIn.trans hIn₂).trans hA₃.agreeIn
  have hxβ₃ : Misses ends s c₃ (E 0) β := (hA₃.misses_iff hxT β).mp hxβ₂
  -- the prefix is unchanged
  have hS : layer ends s c₃ W r = S₀ := by
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0; rfl
    · have hr : AgreeAt ends s c c₃ (layer ends s c W (r - 1)) :=
        hAt.mono fun w hw => mem_erase.mpr ⟨fun h' => hxmin (r - 1) (by omega) (h' ▸ hw),
          hS₀T (layer_mono W (Nat.sub_le r 1) hw)⟩
      exact layer_congr hr r (by omega)
  -- the stage, the admissibility and the levels under `c₃`
  have hLjE : L j ⊆ T.erase (E 0) := fun w hw =>
    mem_erase.mpr ⟨fun h' => hxj (h' ▸ hw), hS₀T (hLjS₀ hw)⟩
  have hAgT₀ : AgreeAt ends s c c₃ T₀ := hAt.mono (hT₀Lj.trans hLjE)
  have hAgLj : AgreeAt ends s c c₃ (L j) := hAt.mono hLjE
  have hst₃ : stage ends s c₃ e α₀ δ n = T₀ :=
    stage_eq_of_agree_adm hc hloop hadm.lower hEU hAgT₀ n le_rfl
  have hadm₃ : Adm ends s e c₃ α₀ (n + 1) := hadm.of_agreeAt' hAgT₀
  have hclT₀ : Closed ends s c T₀ := stage_closed n
  have hclT₀' : Closed ends s c₃ T₀ := by rw [← hst₃]; exact stage_closed n
  have hz₀α₃ : Misses ends s c₃ z₀ α₀ := (hAgT₀.misses_iff hz₀ α₀).mp hz₀α
  have hEx : ∀ (y : ℕ → V) (h : ℕ → ι) (M' : ℕ), IsExit ends s c₃ α₀ (δ n) T₀ y h M' →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ), IsExit ends s c α₀ (δ n) T₀ y₁ h₁ M₁ ∧
        y₁ 0 = y 0 := by
    by_cases hA : α' = δ n
    · have hears : EarsIn ends s c α₀ (δ n) T₀ T :=
        earsIn_of_closed hT₀T hcl (hT₀T hz₀) hxT hz₀α (hA ▸ hα')
      exact exitStart_of_earsIn hc hloop hc₃p hclT₀ hclT₀' ⟨z₀, hz₀, hz₀α⟩ hαδ hAgT₀
        (hIn.cols _ _) hears
    -- the first swap does not touch `α₀`, `δ n`
    have hS₀ : SameOn ends s c c₀ α₀ (δ n) :=
      sameOn_kempeSwap _ hα'α₀.symm hπα₀.symm (fun h => hA h.symm) hπδ.symm
    by_cases hB : β = δ n
    · obtain ⟨Z, -, hearsZ, hZav⟩ := hPex hB
      have hcols : AgreeCols ends s c c₃ Z α₀ (δ n) := by
        intro i hi h1 h2 hcolI
        have h0 : c₀ i = c i := (hS₀ i hi (by tauto)).symm
        have h20 : c₂ i = c₀ i := by
          by_contra hne
          obtain ⟨hc1, -, hpath⟩ := hchg₂ i hi hne
          rw [h0] at hc1 hpath
          rcases hpath with h' | h' | ⟨hE1, hE2⟩
          · rcases hcolI with h'' | h''
            · exact hπα₀ (h'.symm.trans h'')
            · exact hπδ (h'.symm.trans h'')
          · rcases hcolI with h'' | h''
            · exact hα'α₀ (h'.symm.trans h'')
            · exact hA (h'.symm.trans h'')
          · obtain ⟨l, hl, hl'⟩ := mem_pathSet.mp hE1
            obtain ⟨l', hl'M, hl''⟩ := mem_pathSet.mp hE2
            rcases Nat.eq_zero_or_pos l with rfl | hl0
            · rcases Nat.eq_zero_or_pos l' with rfl | hl0'
              · exact hloop i (hl'.symm.trans hl'')
              · exact hZav l' hl0' hl'M (by rw [hl'']; exact h2)
            · exact hZav l hl0 hl (by rw [hl']; exact h1)
        have h32 : c₃ i = c₂ i := by
          by_contra hne
          obtain ⟨hc2, -⟩ := hchg₃ i hi hne
          rw [h20, h0] at hc2
          rcases hc2 with h' | h' <;> rcases hcolI with h'' | h''
          · exact hπα₀ (h'.symm.trans h'')
          · exact hπδ (h'.symm.trans h'')
          · exact hα'α₀ (h'.symm.trans h'')
          · exact hA (h'.symm.trans h'')
        exact (h32.trans (h20.trans h0)).symm
      exact exitStart_of_earsIn hc hloop hc₃p hclT₀ hclT₀' ⟨z₀, hz₀, hz₀α⟩ hαδ hAgT₀ hcols hearsZ
    · have hS₂ : SameOn ends s c₀ c₂ α₀ (δ n) := by
        intro i hi hcolI
        by_contra hne
        obtain ⟨hc1, hc2, -⟩ := hchg₂ i hi (Ne.symm hne)
        have bad : ∀ x : Fin k, (x = π ∨ x = α' ∨ x = β) → x ≠ α₀ ∧ x ≠ δ n := by
          rintro x (rfl | rfl | rfl)
          · exact ⟨hπα₀, hπδ⟩
          · exact ⟨hα'α₀, hA⟩
          · exact ⟨hβα₀, hB⟩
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
      exact fun y h M' hF => ⟨y, h, M', hF.of_sameOn ((hS₀.trans hS₂).trans hS₃).symm, rfl⟩
  have hlev₃ : IsLevels ends s c₃ e α₀ δ n L w j :=
    hlev.of_agree hc hloop hc₃p hst₃ hAgLj ⟨z₀, hz₀, hz₀α⟩ hαδ hEx
  have hstep₃ : EarStep ends s c₃ α₀ (δ n) (stage ends s c₃ e α₀ δ n) (L j) (w j) := by
    rw [hst₃]
    exact hstep.of_agree hc hloop hc₃p hT₀Lj hclT₀ hclT₀' hAgLj ⟨z₀, hz₀, hz₀α⟩ hαδ hEx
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
  have hmissT : ∀ x d, Misses ends s c x d → Allowed ends s c S₀ β d →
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
  have huniqc : ∀ (y y' : ℕ → V) (h h' : ℕ → ι) (N N' : ℕ),
      IsExit ends s c α₀ (δ n) T₀ y h N → IsExit ends s c α₀ (δ n) T₀ y' h' N' → y 0 = y' 0 :=
    fun y y' h h' N N' hF hF' => exit_start_eq hc hEUn hadm.lower ⟨z₀, hz₀, hz₀α⟩ hF hF'
  refine ⟨c₃, layer ends s c₃ W r, α', ⟨hc₃p, hadm₃, ⟨z₀, by rw [hst₃]; exact hz₀, hz₀α₃⟩,
    hlev₃, hstep₃, ⟨r, rfl⟩, hS ▸ hzS, (hsame z hzT _ hπα' hπβ).mpr hzπ, hπα', hα'α₀,
    hS ▸ ha₁, hS ▸ ha₂, hS ▸ fun h' => huT (hS₀T h'), hS ▸ fun h' => hvT (hS₀T h'),
    ?_, ?_, ?_, ?_⟩⟩
  · rw [hS]
    intro i hiF hi
    apply hallowed
    rcases hcol₃ i with h3 | h3 | h3
    · rcases hcol₂ i with h2 | h2 | h2 | h2
      · rcases kempeSwap_col_cases (ends := ends) (c := c) (a := α') (b := π)
          (C := {w | w ∉ T}) i with h0 | h0 | h0
        · have h0' : c₀ i = c i := h0
          exact Or.inl (by rw [h3, h2, h0']; exact hcolF i hiF hi)
        · exact Or.inr (Or.inr (Or.inl (h3.trans (h2.trans h0))))
        · exact Or.inr (Or.inl (h3.trans (h2.trans h0)))
      · exact Or.inr (Or.inl (h3.trans h2))
      · exact Or.inr (Or.inr (Or.inl (h3.trans h2)))
      · exact Or.inr (Or.inr (Or.inr (h3.trans h2)))
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inl h3))
  · rw [hS]
    obtain ⟨a, ha, hua⟩ := huMiss
    exact hmissT u a hua ha
  · rw [hS]
    obtain ⟨b, hb, hvb⟩ := hvMiss
    exact hmissT v b hvb hb
  · refine ⟨p₂, q₂, M₂, L₂ - 1, hP₂, hM₂, hp₂0, hend₂, fun l hl hlM h' =>
      haft₂ l (by omega) hlM (hS₀T (hS ▸ h')), ?_, ?_⟩
    · intro i hiF hi hci
      have hπT : c₂ i = π → (ends i).1 ∈ T := by
        intro hπ
        by_contra h1
        have h0 : c₀ i = α' := hπout₂ i hi hπ h1
        have hcπ : c i = π :=
          kempeSwap_eq_left_of_mem (show (ends i).1 ∈ {w | w ∉ T} from h1) h0
        exact houtF i hiF hi (fun h12 => h1 h12.1) hcπ
      have hnin : ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) := by
        rintro ⟨h1, h2⟩
        exact hinF i hiF hi h1 h2 ((hIn i hi h1 h2).trans hci)
      obtain ⟨l, hl, hlM, hql⟩ := he₃ i hi hci hπT hnin
      exact ⟨l, by omega, hlM, hql⟩
    · intro hA
      refine ⟨T, by rw [hst₃]; exact hT₀T, ?_, fun l hl hlM h' => haft₂ l (by omega) hlM h'⟩
      rw [hst₃]
      have hears : EarsIn ends s c α₀ (δ n) T₀ T :=
        earsIn_of_closed hT₀T hcl (hT₀T hz₀) hxT hz₀α (hA ▸ hα')
      have hel₃ : Elementary ends s c₃ T₀ := by
        have := helSt c₃ hc₃p hadm₃
        rwa [hst₃] at this
      exact EarsIn.transfer hc hloop hc₃p hT₀T hclT₀ hclT₀' hel₃ hz₀ hz₀α hαδ hAgT₀
        (hIn.cols _ _) hears huniqc

end GoldbergSeymour
