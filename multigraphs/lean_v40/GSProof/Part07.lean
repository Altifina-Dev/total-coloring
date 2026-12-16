-- Adapted for Lean 4.34.1 from Juan Pablo Traverso Gianini's Apache-2.0 proofs.
-- See LICENSE. Imports narrowed, modules grouped, exposure markers removed.
-- jtraverso/shannon-edge-colouring d590cfeb50d88710b454905f896aab928fcb5156
-- jtraverso/goldberg-seymour 76b97d2544ab1d30f00833e99270c19f964055df
import GSProof.Part06

-- Source module GoldbergSeymour.HierCase3
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's Case 3: `pb q + 2 ≤ j ≤ P - 1`

The top is a path from `y j` on and `f j` does not join `y j` to `y (j - 1)`. Jing's notation
`φ(T(y) − T_{n,q})` is the set of colours of the edges of `T(y)` outside `T_{n,q}`; so his
conditions "`α ∉ φ(T(y_t) − T_{n,q})`" are our conditions that the top edges `f i`, `i ≤ t`, are
not coloured `α` (the hypotheses `hun` of the swap lemmas).

* `AState.case3_high`: a colour missing at `y P` and at `y i`, `j ≤ i < P`, gives Case 1
  (Claim 5.11 along the path from `y j`, then `case1_final`).
* `AState.case3_final`: Jing's Cases 3.1 and 3.2.
* `AState.claim514`: Jing's Claim 5.14 (with `T′` = `graft_contra` and `swap_far`).
* `AState.claim513_one`, `AState.claim513_two`: Jing's Claim 5.13, Cases I and II.
* `AState.case3`: Case 3.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

/-! ### Small facts about states -/

/-- A colour missing at a top vertex before `y P` is not `α₀`. -/
theorem AState.ne_α₀_of_top (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {t : ℕ}
    (ht : 1 ≤ t) (htP : t < P) {β : Fin k} (hβ : Misses ends s c (y t) β) : β ≠ α₀ := by
  obtain ⟨z₀, hz₀, hz₀α⟩ := S.base.exαL
  intro h
  exact S.only_at ht htP hβ z₀ (base_subset_TV _ hz₀) (h ▸ hz₀α)

/-- A colour reserved for two dangerous colours is reserved for one. -/
theorem AState.reserved_eq (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {x d d' : Fin k}
    (hd : Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d)
    (hd' : Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d')
    (hx : x ∈ Γ q d) (hx' : x ∈ Γ q d') : d = d' := by
  by_contra hne
  exact Finset.disjoint_left.mp (S.hier.top.gdisj d d' hd hd' hne) hx hx'

/-- A colour missing nowhere in `U_q` is reserved for no dangerous colour. -/
theorem AState.not_reserved (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {x : Fin k}
    (hxU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v x) {d : Fin k}
    (hd : Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d) : x ∉ Γ q d := by
  intro hx
  obtain ⟨-, -, v, hv, hmv⟩ := S.hier.top.gsub d hd x hx
  exact hxU v hv hmv

/-- A colour reserved for a dangerous colour `d` does not colour the top edges before the first
vertex missing `d`. -/
theorem AState.unused_of_reserved (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    {x d : Fin k} (hd : Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d)
    (hx : x ∈ Γ q d) {t : ℕ} (hdt : ∀ v ∈ TV (L m) y t, ¬ Misses ends s c v d) :
    ∀ i, pb q < i → i ≤ t + 1 → i ≤ P → c (f i) ≠ x := by
  intro i h1 h2 h3 hcx
  obtain ⟨v, hv, hmv⟩ := S.hier.top.use i h1 h3 d hd (by rw [hcx]; exact hx)
  exact hdt v (TV_mono (by omega) hv) hmv

/-- A swap keeping the missing colours before `y P` keeps the dangerous colours. -/
theorem dang_of_swap {c' : ι → Fin k} {X Y : Finset V} (hXY : X ⊆ Y)
    (hm : ∀ v ∈ Y, ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) {Dn : Finset (Fin k)}
    {d : Fin k} : Dang ends s c' Dn X d ↔ Dang ends s c Dn X d :=
  dang_congr fun v hv => hm v (hXY hv)

/-- The colours `x` for which `Γ`-condition (Definition 5 (i)) relative to `TV t` holds. -/
def ResOK (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (Dn : Finset (Fin k))
    (B : Finset V) (y : ℕ → V) (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k)) (q t : ℕ)
    (x : Fin k) : Prop :=
  ∀ d, Dang ends s c Dn (TV B y (pb q)) d → x ∈ Γ q d → ∃ v ∈ TV B y t, Misses ends s c v d

theorem ResOK.mono {Dn : Finset (Fin k)} {B : Finset V} {t t' : ℕ} {x : Fin k}
    (h : ResOK ends s c Dn B y pb Γ q t x) (htt' : t ≤ t') : ResOK ends s c Dn B y pb Γ q t' x :=
  fun d hd hx => by
    obtain ⟨v, hv, hmv⟩ := h d hd hx
    exact ⟨v, TV_mono htt' hv, hmv⟩

theorem ResOK.of_swap {c' : ι → Fin k} {Dn : Finset (Fin k)} {B : Finset V} {t T : ℕ}
    {x : Fin k} (h : ResOK ends s c Dn B y pb Γ q t x) (hqT : pb q ≤ T) (htT : t ≤ T)
    (hm : ∀ v ∈ TV B y T, ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) :
    ResOK ends s c' Dn B y pb Γ q t x := fun d hd hx => by
  obtain ⟨v, hv, hmv⟩ := h d ((dang_of_swap (TV_mono hqT) hm).mp hd) hx
  exact ⟨v, hv, (hm v (TV_mono htT hv) d).mpr hmv⟩

/-- **Jing's Case 3 with a common colour at `y i`, `j ≤ i < P`**: Claim 5.11 along the path from
`y j`, then the end of Case 1. -/
theorem AState.case3_high (G : GSCtx ends s e k n) {M j d : ℕ}
    (hI : ∀ j' ≤ q, StmtI ends s e k n M j') (hmM : m ≤ M) (hIH : AIH ends s e k n M q j d)
    (hBL : ∀ c' : ι → Fin k, Base ends s c' e α₀ γ δ n L w m → Elementary ends s c' (L m))
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) (hP : P = pb q + d)
    (hj : pb q + 2 ≤ j) (hjP : j < P) (hpath : PathTop ends y f j P) {i : ℕ} (hji : j ≤ i)
    (hiP : i < P) {β : Fin k} (hβi : Misses ends s c (y i) β) (hβP : Misses ends s c (y P) β) :
    False := by
  have hPIH := hIH.prefixIH (Γ := Γ) hmM hBL hP (by omega) hjP.le hpath
  have hβ0 := S.ne_α₀_of_top (by omega) hiP hβi
  obtain ⟨c₂, β', S₂, hβ'0, hβ'1, hβ'P⟩ :=
    AState.claim511 G hI hmM hPIH (j₀ := j) hpath (P - 1 - i) c β i rfl S hβ0 (by omega) hji
      hiP hβi hβP
  exact S₂.case1_final G hIH hmM (hBL c₂ S₂.base) hP (by omega) hjP.le hpath (by omega)
    (hpath P hjP le_rfl) hβ'0 hβ'1 hβ'P

/-- The conclusion of `case3_high`, for every colouring of the tree. -/
def C3High (ends : ι → V × V) (s : Finset ι) (e : ι) (n : ℕ) (α₀ γ : Fin k) (δ : ℕ → Fin k)
    (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ) (y : ℕ → V) (f : ℕ → ι) (pb : ℕ → ℕ)
    (Γ : ℕ → Fin k → Finset (Fin k)) (q P j : ℕ) : Prop :=
  ∀ c' : ι → Fin k, AState ends s e n c' α₀ γ δ L w m y f pb Γ q P → ∀ i, j ≤ i → i < P →
    ∀ β, Misses ends s c' (y i) β → Misses ends s c' (y P) β → False

set_option maxHeartbeats 8000000 in
/-- **Jing's Cases 3.1 and 3.2**: `α` is missing at `y P` and in `T(y_{j-1})`, unused on the top
edges up to `y j`, not dangerous, with Definition 5 (i) relative to `T(y_{j-1})`. (Also the end of
Case 2.3, with `j = P - 1`.) -/
theorem AState.case3_final (G : GSCtx ends s e k n) {M j : ℕ}
    (hI : ∀ j' ≤ q, StmtI ends s e k n M j') (hmM : m ≤ M)
    (hPIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P)
    (hHigh : C3High ends s e n α₀ γ δ L w m y f pb Γ q P j)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) (hj : pb q + 1 ≤ j) (hjP : j < P)
    {α : Fin k} (hyα : Misses ends s c (y P) α) {vα : V} (hvα : vα ∈ TV (L m) y (j - 1))
    (hmα : Misses ends s c vα α) (hα0 : α ≠ α₀)
    (hndα : ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) α)
    (hαu : ResOK ends s c ((range (n + 1)).image δ) (L m) y pb Γ q (j - 1) α)
    (hunα : ∀ i, pb q < i → 2 ≤ i → i ≤ j → c (f i) ≠ α) : False := by
  set Dn := (range (n + 1)).image δ with hDn
  have hlt := S.lt
  have hyj : y j ∈ TV (L m) y (P - 1) := mem_TV_self (by omega) (by omega)
  have hyjj : y j ∈ TV (L m) y j := mem_TV_self (by omega) le_rfl
  have hvαP : vα ∈ TV (L m) y (P - 1) := TV_mono (by omega) hvα
  have hvαj : vα ∈ TV (L m) y j := TV_mono (by omega) hvα
  obtain ⟨θ, hθ⟩ := exists_misses G.hdeg s c (y j)
  have honlyθ := S.only_at (by omega) hjP hθ
  have hθ0 : θ ≠ α₀ := S.ne_α₀_of_top (by omega) hjP hθ
  have hθα : α ≠ θ := fun h => honlyθ vα (TV_mono (by omega) hvα) (h ▸ hmα)
  have hθU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v θ := fun v hv =>
    honlyθ v (TV_mono (by omega) hv)
  have hunθ : ∀ i, pb q < i → 2 ≤ i → i ≤ j → c (f i) ≠ θ := fun i _ h2 h3 =>
    S.not_col_of_only (by omega) hjP hθ h2 h3
  by_cases hdθ : Dang ends s c Dn (TV (L m) y (pb q)) θ
  · -- Case 3.2: `θ = δ_k` dangerous; swap `α` with `x ∈ Γ_q^k`, then `x` with `θ`
    obtain ⟨x, hx⟩ : (Γ q θ).Nonempty := by
      rw [← Finset.card_pos, S.hier.top.gcard θ hdθ]; omega
    obtain ⟨hx0, -, vx, hvx, hmx⟩ := S.hier.top.gsub θ hdθ x hx
    have hvxP : vx ∈ TV (L m) y (P - 1) := TV_mono (by omega) hvx
    have hαx : α ≠ x := by
      rintro rfl
      obtain ⟨v, hv, hmv⟩ := hαu θ hdθ hx
      exact honlyθ v (TV_mono (by omega) hv) hmv
    have hunx : ∀ i, pb q < i → i ≤ j → c (f i) ≠ x := fun i h1 h2 =>
      S.unused_of_reserved hdθ hx (t := j - 1) honlyθ i h1 (by omega) (by omega)
    have hxres : ∀ d, Dang ends s c Dn (TV (L m) y (pb q)) d → x ∈ Γ q d →
        ∃ v ∈ TV (L m) y j, Misses ends s c v d := fun d hd hxd => by
      rw [S.reserved_eq hd hdθ hxd hx]; exact ⟨y j, hyjj, hθ⟩
    obtain ⟨c₁, S₁, hm₁, hyx, hk₁, -⟩ := S.swap_gen_at G hI hmM hPIH hαx hyα hα0 hx0
      (i₀ := j) (by omega) hjP.le hvαj (TV_mono (by omega) hvx) hvαP hvxP hmα hmx
      (fun i h1 h2 h3 => ⟨hunα i h1 h2 h3, hunx i h1 h3⟩)
      (fun _ z hz d hd hzd => by
        rcases hz with rfl | rfl
        · exact (hαu d hd hzd).imp fun v ⟨hv, hmv⟩ => ⟨TV_mono (by omega) hv, hmv⟩
        · exact hxres d hd hzd)
      (fun _ h => absurd hvx h)
    have hU1 : ∀ v ∈ TV (L m) y (pb q), ∀ d, Misses ends s c₁ v d ↔ Misses ends s c v d :=
      fun v hv => hm₁ v (TV_mono (by omega) hv)
    have hdθ₁ := (dang_congr hU1).mpr hdθ
    have hkf : ∀ i, pb q < i → 2 ≤ i → i ≤ j → c₁ (f i) = c (f i) := fun i h1 h2 h3 =>
      hk₁ _ (hunα i h1 h2 h3) (hunx i h1 h3)
    have hxθ : x ≠ θ := fun h => hθU vx hvx (h ▸ hmx)
    obtain ⟨c₂, S₂, hm₂, hyθ, -, -⟩ := S₁.swap_gen_at G hI hmM hPIH hxθ hyx hx0 hθ0
      (i₀ := j) (by omega) hjP.le (TV_mono (by omega) hvx) hyjj hvxP hyj
      ((hm₁ vx hvxP x).mpr hmx) ((hm₁ (y j) hyj θ).mpr hθ)
      (fun i h1 h2 h3 => by
        rw [hkf i h1 h2 h3]; exact ⟨hunx i h1 h3, hunθ i h1 h2 h3⟩)
      (fun _ z hz d hd hzd => by
        rcases hz with rfl | rfl
        · rw [S₁.reserved_eq hd hdθ₁ hzd hx]; exact ⟨y j, hyjj, (hm₁ (y j) hyj _).mpr hθ⟩
        · exact absurd hzd (S₁.not_reserved (fun v hv h => hθU v hv ((hU1 v hv z).mp h)) hd))
      (fun h _ => absurd hvx h)
    exact hHigh c₂ S₂ j le_rfl hjP θ ((hm₂ (y j) hyj θ).mpr ((hm₁ (y j) hyj θ).mpr hθ)) hyθ
  · -- Case 3.1: `θ` not dangerous; swap `α` with `θ`
    obtain ⟨c₁, S₁, hm₁, hyθ, -, -⟩ := S.swap_gen_at G hI hmM hPIH hθα hyα hα0 hθ0
      (i₀ := j) (by omega) hjP.le hvαj hyjj hvαP hyj hmα hθ
      (fun i h1 h2 h3 => ⟨hunα i h1 h2 h3, hunθ i h1 h2 h3⟩)
      (fun _ z hz d hd hzd => by
        rcases hz with rfl | rfl
        · exact (hαu d hd hzd).imp fun v ⟨hv, hmv⟩ => ⟨TV_mono (by omega) hv, hmv⟩
        · exact absurd hzd (S.not_reserved hθU hd))
      (fun _ _ => ⟨hndα, hdθ⟩)
    exact hHigh c₁ S₁ j le_rfl hjP θ ((hm₁ (y j) hyj θ).mpr hθ) hyθ

end GoldbergSeymour

-- Source module GoldbergSeymour.HierCase3B
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's Claims 5.13, 5.14 and Case 3

* `AState.claim514`: a colour `α` missing at `y P` and in `T(y_{j-2})`, not dangerous, with
  Definition 5 (i) relative to `T(y_{j-2})`, is impossible: take a free colour `β` of
  `T(y_{j-2})` unused on the top edges up to `y j` (Claim 5.5); if `β` is missing at `y P` use
  Cases 3.1/3.2 with `β`; else the `α`/`β`-chain of `y P` either meets `T(y_{j-1})` (`T′`,
  `graft_contra`) or not (`swap_far`, then Cases 3.1/3.2 with `β`).
* `AState.claim513_one`: Claim 5.13, Case I (`α` missing at `y (j - 1)`).
* `AState.claim513_two`: Claim 5.13, Case II (`α` missing in `T(y_{j-2})`).
* `AState.case3`: Jing's Case 3.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

set_option maxHeartbeats 8000000 in
/-- **Jing's Claim 5.14.** -/
theorem AState.claim514 (G : GSCtx ends s e k n) {M j d : ℕ}
    (hI : ∀ j' ≤ q, StmtI ends s e k n M j') (hmM : m ≤ M) (hIH : AIH ends s e k n M q j d)
    (hBL : ∀ c' : ι → Fin k, Base ends s c' e α₀ γ δ n L w m → Elementary ends s c' (L m))
    (hPIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P)
    (hHigh : C3High ends s e n α₀ γ δ L w m y f pb Γ q P j)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) (hj : pb q + 2 ≤ j) (hjP : j < P)
    {α : Fin k} (hyα : Misses ends s c (y P) α) {vα : V} (hvα : vα ∈ TV (L m) y (j - 2))
    (hmα : Misses ends s c vα α) (hα0 : α ≠ α₀)
    (hndα : ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) α)
    (hαu : ResOK ends s c ((range (n + 1)).image δ) (L m) y pb Γ q (j - 2) α) : False := by
  have hlt := S.lt
  have helj : Elementary ends s c (TV (L m) y (j - 2)) := fun x hx z hz =>
    S.el x (TV_mono (by omega) hx) z (TV_mono (by omega) hz)
  obtain ⟨β, ⟨vβ, hvβ, hmβ⟩, hβ0, hβF, hunβ, hndβ, hβu⟩ := exists_free_colour_hier G S.base
    S.hier (t := j - 2) (by omega) (by omega) helj {α, c (f (j - 1)), c (f j)}
    (Finset.card_le_three.trans (by norm_num))
  simp only [mem_insert, mem_singleton, not_or] at hβF
  obtain ⟨hβα, hβ1, hβ2⟩ := hβF
  have hunβ' : ∀ i, pb q < i → 2 ≤ i → i ≤ j → c (f i) ≠ β := by
    intro i h1 _ h3
    rcases Nat.lt_or_ge i (j - 1) with h | h
    · exact hunβ i h1 (by omega)
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · rw [← h']; exact fun h'' => hβ1 h''.symm
      · obtain rfl : i = j := by omega
        exact fun h'' => hβ2 h''.symm
  by_cases hyβ : Misses ends s c (y P) β
  · exact S.case3_final G hI hmM hPIH hHigh (by omega) hjP hyβ (TV_mono (by omega) hvβ) hmβ hβ0
      hndβ (ResOK.mono hβu (by omega)) hunβ'
  have hαβ : α ≠ β := fun h => hβα h.symm
  by_cases hreach : ∃ z ∈ TV (L m) y (j - 1), (kempeGraph ends s c α β).Reachable (y P) z
  · obtain ⟨z, hz, hr⟩ := hreach
    exact S.graft_contra hIH hmM (hBL c S.base) hj hjP.le hyα ⟨vα, hvα, hmα⟩ ⟨vβ, hvβ, hmβ⟩
      hαu hβu hz hr
  push Not at hreach
  obtain ⟨c', S', hm', hyβ', hkeep⟩ := S.swap_far G hj hjP.le hαβ hyα hyβ hα0 hβ0
    ⟨vα, hvα, hmα⟩ ⟨vβ, hvβ, hmβ⟩ hndα hndβ hαu hβu hreach
  have hTP : TV (L m) y (j - 2) ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  refine S'.case3_final G hI hmM hPIH hHigh (by omega) hjP hyβ' (TV_mono (by omega) hvβ)
    ((hm' vβ (hTP hvβ) β).mpr hmβ) hβ0
    (fun h => hndβ ((dang_of_swap (TV_mono (by omega)) hm').mp h))
    ((ResOK.of_swap hβu (T := P - 1) (by omega) (by omega) hm').mono (by omega))
    (fun i h1 h2 h3 => ?_)
  have hci : c' (f i) = c (f i) := by
    obtain ⟨hmem, u, hu, hJ⟩ := S.hier.joins_all (by omega : 1 ≤ i) (by omega)
    exact hkeep _ hmem u (TV_mono (by omega) hu) hJ.incident_right
  rw [hci]; exact hunβ' i h1 h2 h3

set_option maxHeartbeats 8000000 in
/-- **Jing's Claim 5.13, Case I**: a colour missing at `y P` and at `y (j - 1)`. -/
theorem AState.claim513_one (G : GSCtx ends s e k n) {M j d : ℕ}
    (hI : ∀ j' ≤ q, StmtI ends s e k n M j') (hmM : m ≤ M) (hIH : AIH ends s e k n M q j d)
    (hBL : ∀ c' : ι → Fin k, Base ends s c' e α₀ γ δ n L w m → Elementary ends s c' (L m))
    (hPIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P)
    (hHigh : C3High ends s e n α₀ γ δ L w m y f pb Γ q P j)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) (hj : pb q + 2 ≤ j) (hjP : j < P)
    {α : Fin k} (hα0 : α ≠ α₀) (hyα : Misses ends s c (y P) α)
    (hαj : Misses ends s c (y (j - 1)) α) : False := by
  set Dn := (range (n + 1)).image δ with hDn
  have hlt := S.lt
  have hyj1 : y (j - 1) ∈ TV (L m) y (P - 1) := mem_TV_self (by omega) (by omega)
  have hyj1j : y (j - 1) ∈ TV (L m) y (j - 1) := mem_TV_self (by omega) le_rfl
  have honlyα := S.only_at (t := j - 1) (by omega) (by omega) hαj
  rw [show j - 1 - 1 = j - 2 by omega] at honlyα
  have hαU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v α := fun v hv =>
    honlyα v (TV_mono (by omega) hv)
  have hunα : ∀ i, pb q < i → 2 ≤ i → i ≤ j - 1 → c (f i) ≠ α := fun i _ h2 h3 =>
    S.not_col_of_only (by omega) (by omega) hαj h2 h3
  have helj : Elementary ends s c (TV (L m) y (j - 2)) := fun x hx z hz =>
    S.el x (TV_mono (by omega) hx) z (TV_mono (by omega) hz)
  obtain ⟨β, ⟨vβ, hvβ, hmβ⟩, hβ0, hβF, hunβ, hndβ, hβu⟩ := exists_free_colour_hier G S.base
    S.hier (t := j - 2) (by omega) (by omega) helj {α, c (f (j - 1))}
    (Finset.card_le_two.trans (by norm_num))
  simp only [mem_insert, mem_singleton, not_or] at hβF
  obtain ⟨-, hβ1⟩ := hβF
  have hunβ' : ∀ i, pb q < i → 2 ≤ i → i ≤ j - 1 → c (f i) ≠ β := by
    intro i h1 _ h3
    rcases Nat.lt_or_ge i (j - 1) with h | h
    · exact hunβ i h1 (by omega)
    · obtain rfl : i = j - 1 := by omega
      exact fun h'' => hβ1 h''.symm
  have hαβ : α ≠ β := fun h => honlyα vβ hvβ (h ▸ hmβ)
  have hvβP : vβ ∈ TV (L m) y (P - 1) := TV_mono (by omega) hvβ
  have hvβj : vβ ∈ TV (L m) y (j - 1) := TV_mono (by omega) hvβ
  by_cases hαD : α ∈ Dn
  · -- `α = δ_k` dangerous: swap `α` with `x ∈ Γ_q^k`, then `x` with `β`
    have hdα : Dang ends s c Dn (TV (L m) y (pb q)) α := ⟨hαD, hαU⟩
    obtain ⟨x, hx⟩ : (Γ q α).Nonempty := by
      rw [← Finset.card_pos, S.hier.top.gcard α hdα]; omega
    obtain ⟨hx0, -, vx, hvx, hmx⟩ := S.hier.top.gsub α hdα x hx
    have hvxP : vx ∈ TV (L m) y (P - 1) := TV_mono (by omega) hvx
    have hαx : α ≠ x := fun h => hαU vx hvx (h ▸ hmx)
    have hunx : ∀ i, pb q < i → i ≤ j - 1 → c (f i) ≠ x := fun i h1 h2 =>
      S.unused_of_reserved hdα hx (t := j - 2) honlyα i h1 (by omega) (by omega)
    obtain ⟨c₁, S₁, hm₁, hyx, hk₁, -⟩ := S.swap_gen_at G hI hmM hPIH hαx hyα hα0 hx0
      (i₀ := j - 1) (by omega) (by omega) hyj1j (TV_mono (by omega) hvx) hyj1 hvxP hαj hmx
      (fun i h1 h2 h3 => ⟨hunα i h1 h2 h3, hunx i h1 h3⟩)
      (fun _ z hz d hd hzd => by
        rcases hz with rfl | rfl
        · exact absurd hzd (S.not_reserved hαU hd)
        · rw [S.reserved_eq hd hdα hzd hx]; exact ⟨_, hyj1j, hαj⟩)
      (fun _ h => absurd hvx h)
    have hU1 : ∀ v ∈ TV (L m) y (pb q), ∀ d, Misses ends s c₁ v d ↔ Misses ends s c v d :=
      fun v hv => hm₁ v (TV_mono (by omega) hv)
    have hdα₁ := (dang_congr hU1).mpr hdα
    have hkf : ∀ i, pb q < i → 2 ≤ i → i ≤ j - 1 → c₁ (f i) = c (f i) := fun i h1 h2 h3 =>
      hk₁ _ (hunα i h1 h2 h3) (hunx i h1 h3)
    have hxβ : x ≠ β := by
      rintro rfl
      obtain ⟨v, hv, hmv⟩ := hβu α hdα hx
      exact honlyα v hv hmv
    have hβu₁ := ResOK.of_swap hβu (T := P - 1) (by omega) (by omega) hm₁
    obtain ⟨c₂, S₂, hm₂, hyβ, -, -⟩ := S₁.swap_gen_at G hI hmM hPIH hxβ hyx hx0 hβ0
      (i₀ := j - 1) (by omega) (by omega) (TV_mono (by omega) hvx) hvβj hvxP hvβP
      ((hm₁ vx hvxP x).mpr hmx) ((hm₁ vβ hvβP β).mpr hmβ)
      (fun i h1 h2 h3 => by rw [hkf i h1 h2 h3]; exact ⟨hunx i h1 h3, hunβ' i h1 h2 h3⟩)
      (fun _ z hz d hd hzd => by
        rcases hz with rfl | rfl
        · rw [S₁.reserved_eq hd hdα₁ hzd hx]; exact ⟨_, hyj1j, (hm₁ _ hyj1 _).mpr hαj⟩
        · exact (hβu₁ d hd hzd).imp fun v ⟨hv, hmv⟩ => ⟨TV_mono (by omega) hv, hmv⟩)
      (fun h _ => absurd hvx h)
    have hm₂₀ : ∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c₂ v d ↔ Misses ends s c v d :=
      fun v hv d => (hm₂ v hv d).trans (hm₁ v hv d)
    exact S₂.claim514 G hI hmM hIH hBL hPIH hHigh hj hjP hyβ hvβ ((hm₂₀ vβ hvβP β).mpr hmβ)
      hβ0 (fun h => hndβ ((dang_of_swap (TV_mono (by omega)) hm₂₀).mp h))
      (ResOK.of_swap hβu (T := P - 1) (by omega) (by omega) hm₂₀)
  · -- `α` not dangerous: swap `α` with `β`
    obtain ⟨c₁, S₁, hm₁, hyβ, -, -⟩ := S.swap_gen_at G hI hmM hPIH hαβ hyα hα0 hβ0
      (i₀ := j - 1) (by omega) (by omega) hyj1j hvβj hyj1 hvβP hαj hmβ
      (fun i h1 h2 h3 => ⟨hunα i h1 h2 h3, hunβ' i h1 h2 h3⟩)
      (fun _ z hz d hd hzd => by
        rcases hz with rfl | rfl
        · exact absurd hzd (S.not_reserved hαU hd)
        · exact (hβu d hd hzd).imp fun v ⟨hv, hmv⟩ => ⟨TV_mono (by omega) hv, hmv⟩)
      (fun _ _ => ⟨fun h => hαD h.1, hndβ⟩)
    exact S₁.claim514 G hI hmM hIH hBL hPIH hHigh hj hjP hyβ hvβ ((hm₁ vβ hvβP β).mpr hmβ)
      hβ0 (fun h => hndβ ((dang_of_swap (TV_mono (by omega)) hm₁).mp h))
      (ResOK.of_swap hβu (T := P - 1) (by omega) (by omega) hm₁)

set_option maxHeartbeats 8000000 in
/-- **Jing's Claim 5.13, Case II**: a colour missing at `y P` and in `T(y_{j-2})`. -/
theorem AState.claim513_two (G : GSCtx ends s e k n) {M j d : ℕ}
    (hI : ∀ j' ≤ q, StmtI ends s e k n M j') (hmM : m ≤ M) (hIH : AIH ends s e k n M q j d)
    (hBL : ∀ c' : ι → Fin k, Base ends s c' e α₀ γ δ n L w m → Elementary ends s c' (L m))
    (hPIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P)
    (hHigh : C3High ends s e n α₀ γ δ L w m y f pb Γ q P j)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) (hj : pb q + 2 ≤ j) (hjP : j < P)
    (hpath : PathTop ends y f j P)
    {α : Fin k} (hα0 : α ≠ α₀) (hyα : Misses ends s c (y P) α) {v : V}
    (hv : v ∈ TV (L m) y (j - 2)) (hmv : Misses ends s c v α) : False := by
  set Dn := (range (n + 1)).image δ with hDn
  have hlt := S.lt
  have hvP : v ∈ TV (L m) y (P - 1) := TV_mono (by omega) hv
  by_cases hdα : Dang ends s c Dn (TV (L m) y (pb q)) α
  · -- `α = δ_m` dangerous, missing at a top vertex `y t`: swap `α` with `x ∈ Γ_q^m`
    have hvU : v ∉ TV (L m) y (pb q) := fun h => hdα.2 v h hmv
    obtain ⟨t, ht, htj, rfl⟩ := top_index_at S.hier.low hv hvU
    have honlyα := S.only_at (t := t) (by omega) (by omega) hmv
    have hαU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v α := hdα.2
    obtain ⟨x, hx⟩ : (Γ q α).Nonempty := by
      rw [← Finset.card_pos, S.hier.top.gcard α hdα]; omega
    obtain ⟨hx0, -, vx, hvx, hmx⟩ := S.hier.top.gsub α hdα x hx
    have hvxP : vx ∈ TV (L m) y (P - 1) := TV_mono (by omega) hvx
    have hαx : α ≠ x := fun h => hαU vx hvx (h ▸ hmx)
    have hytt : y t ∈ TV (L m) y t := mem_TV_self (by omega) le_rfl
    obtain ⟨c₁, S₁, hm₁, hyx, -, -⟩ := S.swap_gen_at G hI hmM hPIH hαx hyα hα0 hx0
      (i₀ := t) (by omega) (by omega) hytt (TV_mono (by omega) hvx) hvP hvxP hmv hmx
      (fun i h1 h2 h3 => ⟨S.not_col_of_only (by omega) (by omega) hmv h2 h3,
        S.unused_of_reserved hdα hx (t := t - 1) honlyα i h1 (by omega) (by omega)⟩)
      (fun _ z hz d hd hzd => by
        rcases hz with rfl | rfl
        · exact absurd hzd (S.not_reserved hαU hd)
        · rw [S.reserved_eq hd hdα hzd hx]; exact ⟨_, hytt, hmv⟩)
      (fun _ h => absurd hvx h)
    have hU1 : ∀ v ∈ TV (L m) y (pb q), ∀ d, Misses ends s c₁ v d ↔ Misses ends s c v d :=
      fun v hv => hm₁ v (TV_mono (by omega) hv)
    have hdα₁ := (dang_congr hU1).mpr hdα
    have hmx₁ : Misses ends s c₁ vx x := (hm₁ vx hvxP x).mpr hmx
    exact S₁.claim514 G hI hmM hIH hBL hPIH hHigh hj hjP hyx (TV_mono (by omega) hvx) hmx₁ hx0
      (fun h => h.2 vx hvx hmx₁)
      (fun d hd hzd => by
        rw [S₁.reserved_eq hd hdα₁ hzd hx]
        exact ⟨y t, mem_TV_self (by omega) htj, (hm₁ _ hvP _).mpr hmv⟩)
  by_cases hαu : ResOK ends s c Dn (L m) y pb Γ q (j - 2) α
  · exact S.claim514 G hI hmM hIH hBL hPIH hHigh hj hjP hyα hv hmv hα0 hdα hαu
  -- `α = γ_{m1}` with `δ_m` dangerous and not missing in `T(y_{j-2})`
  obtain ⟨d, hd, hαd, hdj⟩ : ∃ d, Dang ends s c Dn (TV (L m) y (pb q)) d ∧ α ∈ Γ q d ∧
      ∀ v ∈ TV (L m) y (j - 2), ¬ Misses ends s c v d := by
    unfold ResOK at hαu
    push Not at hαu
    exact hαu
  obtain ⟨-, -, vU, hvU, hmvU⟩ := S.hier.top.gsub d hd α hαd
  have hvUP : vU ∈ TV (L m) y (P - 1) := TV_mono (by omega) hvU
  have hαd' : α ≠ d := fun h => hd.2 vU hvU (h ▸ hmvU)
  by_cases hdP : ∃ v ∈ TV (L m) y (P - 1), Misses ends s c v d
  · -- `δ_m` missing at a top vertex `y k'`, `k' ≥ j - 1`: swap `α` with `δ_m`
    obtain ⟨vd, hvd, hmd⟩ := hdP
    have hvdU : vd ∉ TV (L m) y (pb q) := fun h => hd.2 vd h hmd
    obtain ⟨k', hk', hk'P, rfl⟩ := top_index_at S.hier.low hvd hvdU
    have hk'P' : k' ≤ P - 1 := S.top_le hvd (by omega) (by omega) rfl
    have hk'j : j - 1 ≤ k' := by
      by_contra h
      exact hdj _ (mem_TV_self (by omega) (by omega)) hmd
    have honlyd := S.only_at (t := k') (by omega) (by omega) hmd
    have hd0 : d ≠ α₀ := S.ne_α₀_of_top (by omega) (by omega) hmd
    have hykk : y k' ∈ TV (L m) y k' := mem_TV_self (by omega) le_rfl
    obtain ⟨c₁, S₁, hm₁, hyd, -, -⟩ := S.swap_gen_at G hI hmM hPIH hαd' hyα hα0 hd0
      (i₀ := k') (by omega) (by omega) (TV_mono (by omega) hvU) hykk hvUP hvd hmvU hmd
      (fun i h1 h2 h3 => ⟨S.unused_of_reserved hd hαd (t := k' - 1) honlyd i h1 (by omega)
        (by omega), S.not_col_of_only (by omega) (by omega) hmd h2 h3⟩)
      (fun _ z hz d' hd' hzd => by
        rcases hz with rfl | rfl
        · rw [S.reserved_eq hd' hd hzd hαd]; exact ⟨_, hykk, hmd⟩
        · exact absurd hzd (S.not_reserved hd.2 hd'))
      (fun h _ => absurd hvU h)
    have hd₁ : Misses ends s c₁ (y k') d := (hm₁ _ hvd d).mpr hmd
    rcases Nat.eq_or_lt_of_le hk'j with h | h
    · rw [← h] at hd₁
      exact S₁.claim513_one G hI hmM hIH hBL hPIH hHigh hj hjP hd0 hyd hd₁
    · exact hHigh c₁ S₁ k' (by omega) (by omega) d hd₁ hyd
  · -- `δ_m` missing nowhere before `y P`: swap `α` with a colour `θ` of `y (P - 1)`
    push Not at hdP
    have hJP : Joins ends (f P) (y P) (y (P - 1)) := hpath P hjP le_rfl
    have hfP : f P ∈ s := (S.hier.joins_all (by omega) le_rfl).1
    obtain ⟨θ, hθ⟩ := exists_misses G.hdeg s c (y (P - 1))
    have hθ0 := S.ne_α₀_of_top (by omega) (by omega) hθ
    have honlyθ := S.only_at (t := P - 1) (by omega) (by omega) hθ
    have hαθ : α ≠ θ := fun h => honlyθ vU (TV_mono (by omega) hvU) (h ▸ hmvU)
    have hyP1 : y (P - 1) ∈ TV (L m) y (P - 1) := mem_TV_self (by omega) le_rfl
    obtain ⟨c₁, S₁, hm₁, hyθ, -, -⟩ := S.swap_gen_at G hI hmM hPIH hαθ hyα hα0 hθ0
      (i₀ := P) (by omega) le_rfl (TV_mono (by omega) hvU) (TV_mono (by omega) hyP1) hvUP hyP1
      hmvU hθ
      (fun i h1 h2 h3 => by
        refine ⟨S.unused_of_reserved hd hαd (t := P - 1) hdP i h1 (by omega) h3, ?_⟩
        rcases Nat.lt_or_ge i P with h | h
        · exact S.not_col_of_only (by omega) (by omega) hθ h2 (by omega)
        · obtain rfl : i = P := by omega
          exact fun h' => hθ (f i) hfP hJP.incident_right h')
      (fun h => absurd h (lt_irrefl P))
      (fun h _ => absurd hvU h)
    exact hHigh c₁ S₁ (P - 1) (by omega) (by omega) θ ((hm₁ _ hyP1 θ).mpr hθ) hyθ

/-- **Jing's Case 3.** -/
theorem AState.case3 (G : GSCtx ends s e k n) {M j d : ℕ}
    (hI : ∀ j' ≤ q, StmtI ends s e k n M j') (hmM : m ≤ M) (hIH : AIH ends s e k n M q j d)
    (hBL : ∀ c' : ι → Fin k, Base ends s c' e α₀ γ δ n L w m → Elementary ends s c' (L m))
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) (hP : P = pb q + d)
    (hj : pb q + 2 ≤ j) (hjP : j < P) (hpath : PathTop ends y f j P) {α : Fin k}
    (hα0 : α ≠ α₀) {v : V} (hv : v ∈ TV (L m) y (P - 1)) (hmv : Misses ends s c v α)
    (hyα : Misses ends s c (y P) α) : False := by
  have hPIH := hIH.prefixIH (Γ := Γ) hmM hBL hP (by omega) hjP.le hpath
  have hHigh : C3High ends s e n α₀ γ δ L w m y f pb Γ q P j :=
    fun c' S' i hji hiP β hβi hβP =>
      S'.case3_high G hI hmM hIH hBL hP hj hjP hpath hji hiP hβi hβP
  by_cases hv2 : v ∈ TV (L m) y (j - 2)
  · exact S.claim513_two G hI hmM hIH hBL hPIH hHigh hj hjP hpath hα0 hyα hv2 hmv
  by_cases hv1 : v = y (j - 1)
  · subst hv1
    exact S.claim513_one G hI hmM hIH hBL hPIH hHigh hj hjP hα0 hyα hmv
  rcases mem_TV.mp hv with hL | ⟨i, hi1, hiP, rfl⟩
  · exact hv2 (base_subset_TV _ hL)
  · have hij : j ≤ i := by
      by_contra h
      rcases Nat.lt_or_ge i (j - 1) with h' | h'
      · exact hv2 (mem_TV_self hi1 (by omega))
      · exact hv1 (by rw [show i = j - 1 by omega])
    exact hHigh c S i hij (by omega) α hmv hyα

end GoldbergSeymour

-- Source module GoldbergSeymour.HierCaseA2
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's Case 2.1.1 (ii) (for any common colour)

`AState.caseA2`: a colour `a ≠ α₀` is missing at `y (P - 1)` and `y P`, the last edge `f P`
does not join them, its colour `θ` is not missing at `y (P - 1)` but is reserved for a dangerous
colour `d₀` missing at `y (P - 1)`. Following Jing:

1. with `x₂` the other colour reserved for `d₀`, `φ / P_{y_p}(a, x₂)` makes `x₂` missing at `y P`;
2. with a free colour `β` (Claim 5.5), `π / P_{y_p}(x₂, β)` makes `β` missing at `y P`;
3. `π₁ / P_{y_p}(β, θ)` recolours `f P` with `β` and makes `θ` missing at `y P`;
4. then `T⁻` (without `y (P - 1)`) is a hierarchy with fewer top vertices, hence elementary, but
   `θ` is missing at `y P` and at a vertex of `U_q`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

set_option maxHeartbeats 32000000 in
/-- **Jing's Case 2.1.1 (ii).** -/
theorem AState.caseA2 (G : GSCtx ends s e k n) {M d : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M) (hIH : AIH ends s e k n M q P d)
    (hBE : BaseElem ends s e k n M) (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (h2 : pb q + 2 ≤ P) (hnotj : ¬ Joins ends (f P) (y P) (y (P - 1)))
    (hθ1 : ¬ Misses ends s c (y (P - 1)) (c (f P))) {d₀ : Fin k}
    (hd₀ : Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d₀)
    (hθd : c (f P) ∈ Γ q d₀) (hd₀y : Misses ends s c (y (P - 1)) d₀)
    {a : Fin k} (ha0 : a ≠ α₀) (ha1 : Misses ends s c (y (P - 1)) a)
    (ha2 : Misses ends s c (y P) a) : False := by
  set Dn := (range (n + 1)).image δ with hDn
  set U := TV (L m) y (pb q) with hU
  set θ := c (f P) with hθdef
  have hIH' := hIH.prefixIH_short (α₀ := α₀) (γ := γ) (δ := δ) (L := L) (w := w) (pb := pb) (Γ := Γ) hBE
    hmM y f
  have hyP1 : y (P - 1) ∈ TV (L m) y (P - 1) := mem_TV_self (by omega) le_rfl
  have hUP : U ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have hU2 : U ⊆ TV (L m) y (P - 2) := TV_mono (by omega)
  have h21 : TV (L m) y (P - 2) ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have honly : ∀ {b : Fin k}, Misses ends s c (y (P - 1)) b →
      ∀ v ∈ TV (L m) y (P - 2), ¬ Misses ends s c v b := by
    intro b hb v hv
    have h' := S.only_at (t := P - 1) (by omega) (by omega) hb
    rw [show P - 1 - 1 = P - 2 by omega] at h'
    exact h' v hv
  have hfPmem : f P ∈ s := (S.hier.joins_all (by omega) le_rfl).1
  obtain ⟨uP, -, hJP⟩ := (S.hier.joins_all (by omega) le_rfl).2
  obtain ⟨hθ0, -, w1, hw1U, hw1θ⟩ := S.hier.top.gsub d₀ hd₀ θ hθd
  obtain ⟨x2, hx2, hx2θ⟩ := Finset.exists_mem_ne
    (show 1 < (Γ q d₀).card by rw [S.hier.top.gcard d₀ hd₀]; omega) θ
  obtain ⟨hx20, -, w2, hw2U, hw2x⟩ := S.hier.top.gsub d₀ hd₀ x2 hx2
  have hunΓ : ∀ z ∈ Γ q d₀, ∀ j, pb q < j → j ≤ P - 1 → c (f j) ≠ z := by
    intro z hz j h1 h3 hcz
    obtain ⟨v, hv, hmv⟩ := S.hier.top.use j h1 (by omega) d₀ hd₀ (by rw [hcz]; exact hz)
    exact honly hd₀y v (TV_mono (by omega) hv) hmv
  have hunA : ∀ j, pb q < j → 2 ≤ j → j ≤ P - 1 → c (f j) ≠ a := fun j h1 h2' h3 =>
    S.not_col_of_only (t := P - 1) (by omega) (by omega) ha1 h2' h3
  have haU : ∀ v ∈ U, ¬ Misses ends s c v a := fun v hv => honly ha1 v (hU2 hv)
  have hθa : θ ≠ a := fun h => haU w1 hw1U (h ▸ hw1θ)
  obtain ⟨vb, hvb, hvbI⟩ := S.first_end
  have hf1mem : f 1 ∈ s := (S.hier.joins_all le_rfl (by omega)).1
  -- Step 1: `x₂` at `y P`
  obtain ⟨c₁, S₁, hm₁, hyx₁, hk₁, hkL₁, -⟩ := S.swap_to_reserved G hI hmM hIH' ha0
    (t := P - 1) (T := P - 1) (by omega) le_rfl (by omega) ha1 ha2 hunA hd₀ hx2
    ⟨y (P - 1), hyP1, hd₀y⟩ (hunΓ x2 hx2)
  have hfP1 : c₁ (f P) = θ := hk₁ (f P) hθa (fun h => hx2θ h.symm)
  have htop₁ : ∀ j, pb q < j → j ≤ P - 1 → c₁ (f j) = c (f j) := by
    intro j h1 h3
    rcases Nat.lt_or_ge j 2 with hj | hj
    · obtain rfl : j = 1 := by omega
      exact hkL₁ (f 1) hf1mem vb hvb hvbI
    · exact hk₁ (f j) (hunA j h1 hj h3) (hunΓ x2 hx2 j h1 h3)
  have hd₀₁ : Dang ends s c₁ Dn U d₀ :=
    (dang_congr (fun v hv => hm₁ v (hUP hv))).mpr hd₀
  -- Step 2: a free colour `β`
  have hel₁ : Elementary ends s c₁ (TV (L m) y (P - 2)) := fun x hx z hz =>
    S₁.el x (h21 hx) z (h21 hz)
  obtain ⟨β, ⟨uβ, huβ, huββ₁⟩, hβ0, hβF, hβun, -, hβres⟩ :=
    exists_free_colour_hier G S₁.base S₁.hier (t := P - 2) (by omega) (by omega) hel₁
      {c (f (P - 1)), θ, x2, a} (Finset.card_le_four.trans (by omega))
  have hβ1 : β ≠ c (f (P - 1)) := fun h => hβF (by simp [h])
  have hβθ : β ≠ θ := fun h => hβF (by simp [h])
  have hβx2 : β ≠ x2 := fun h => hβF (by simp [h])
  have hunβ : ∀ j, pb q < j → j ≤ P - 1 → c (f j) ≠ β := by
    intro j h1 h3
    rcases Nat.eq_or_lt_of_le h3 with h' | hlt
    · rw [h']; exact fun h => hβ1 h.symm
    · rw [← htop₁ j h1 h3]; exact hβun j h1 (by omega)
  have huββ : Misses ends s c uβ β := (hm₁ uβ (h21 huβ) β).mp huββ₁
  have hβy1 : ¬ Misses ends s c (y (P - 1)) β := fun h => honly h uβ huβ huββ
  -- the reservation of `β` (transported from `c₁`)
  have hβres' : ∀ (c' : ι → Fin k),
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) →
      ∀ d', Dang ends s c' Dn U d' → β ∈ Γ q d' →
        ∃ v ∈ TV (L m) y (P - 2), Misses ends s c' v d' := by
    intro c' hc' d' hd' hβd
    have hd'₁ : Dang ends s c₁ Dn U d' := (dang_congr (fun v hv d =>
      (hm₁ v (hUP hv) d).trans (hc' v (hUP hv) d).symm)).mpr hd'
    obtain ⟨v, hv, hmv⟩ := hβres d' hd'₁ hβd
    exact ⟨v, hv, (hc' v (h21 hv) d').mpr ((hm₁ v (h21 hv) d').mp hmv)⟩
  -- Step 2: `β` at `y P`
  obtain ⟨c₂, S₂, hm₂, hyβ₂, hk₂⟩ : ∃ c₂ : ι → Fin k,
      AState ends s e n c₂ α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c₂ v d ↔ Misses ends s c₁ v d) ∧
      Misses ends s c₂ (y P) β ∧ (∀ i, c₁ i ≠ x2 → c₁ i ≠ β → c₂ i = c₁ i) := by
    have hun₂ : ∀ j, pb q < j → j ≤ P - 1 → c₁ (f j) ≠ x2 ∧ c₁ (f j) ≠ β := fun j h1 h3 =>
      ⟨by rw [htop₁ j h1 h3]; exact hunΓ x2 hx2 j h1 h3,
        by rw [htop₁ j h1 h3]; exact hunβ j h1 h3⟩
    by_cases huβU : uβ ∈ U
    · obtain ⟨c₂, S₂, hm₂, hyβ₂, hk₂, -, -⟩ := S₁.swap_last_low G hI hmM (Ne.symm hβx2) hyx₁
        hw2U huβU ((hm₁ w2 (hUP hw2U) x2).mpr hw2x) huββ₁ hx20 hβ0 (i₀ := P - 1) (by omega)
        (by omega) (fun i h1 h3 => Or.inl (hun₂ i h1 h3))
        (fun _ x hx d' hd' hxΓ => by
          rcases hx with rfl | rfl
          · by_cases hdd : d' = d₀
            · rw [hdd]; exact ⟨y (P - 1), hyP1, (hm₁ _ hyP1 d₀).mpr hd₀y⟩
            · exact absurd hx2 (Finset.disjoint_left.mp
                (S₁.hier.top.gdisj d' d₀ hd' hd₀₁ hdd) hxΓ)
          · obtain ⟨v, hv, hmv⟩ := hβres d' hd' hxΓ
            exact ⟨v, h21 hv, hmv⟩)
      exact ⟨c₂, S₂, hm₂, hyβ₂, hk₂⟩
    · obtain ⟨t', ht'1, ht'P, hyt'⟩ : ∃ t', 1 ≤ t' ∧ t' ≤ P - 2 ∧ y t' = uβ := by
        rcases mem_TV.mp huβ with h' | h'
        · exact absurd (base_subset_TV _ h') huβU
        · exact h'
      have ht'q : pb q < t' := by
        by_contra hle
        push Not at hle
        exact huβU (hyt' ▸ mem_TV_self ht'1 hle)
      obtain ⟨c₂, S₂, hm₂, hyβ₂, hk₂, -, -⟩ := S₁.swap_from_reserved G hI hmM hIH' hd₀₁ hx2
        hyx₁ (t := t') (T := P - 1) ht'q (by omega) (by omega) (hyt' ▸ huββ₁)
        ⟨y (P - 1), hyP1, (hm₁ _ hyP1 d₀).mpr hd₀y⟩ (fun j h1 h3 => (hun₂ j h1 h3).1)
        (fun j h1 _ h3 => (hun₂ j h1 h3).2)
      exact ⟨c₂, S₂, hm₂, hyβ₂, hk₂⟩
  have hfP2 : c₂ (f P) = θ := (hk₂ (f P) (by rw [hfP1]; exact fun h => hx2θ h.symm)
    (by rw [hfP1]; exact fun h => hβθ h.symm)).trans hfP1
  have hm₂c : ∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c₂ v d ↔ Misses ends s c v d :=
    fun v hv d => (hm₂ v hv d).trans (hm₁ v hv d)
  have htop₂ : ∀ j, pb q < j → j ≤ P - 1 → c₂ (f j) = c (f j) := by
    intro j h1 h3
    rw [hk₂ (f j) (by rw [htop₁ j h1 h3]; exact hunΓ x2 hx2 j h1 h3)
      (by rw [htop₁ j h1 h3]; exact hunβ j h1 h3), htop₁ j h1 h3]
  have hd₀₂ : Dang ends s c₂ Dn U d₀ := (dang_congr (fun v hv => hm₂c v (hUP hv))).mpr hd₀
  -- Step 3: `θ` at `y P`, `f P` recoloured
  obtain ⟨c₃, S₃, hm₃, hyθ₃, hst₃⟩ : ∃ c₃ : ι → Fin k,
      AState ends s e n c₃ α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c₃ v d ↔ Misses ends s c₂ v d) ∧
      Misses ends s c₃ (y P) θ ∧
      (∀ i, c₃ i = c₂ i ∨ ((c₂ i = β ∨ c₂ i = θ) ∧ (c₃ i = β ∨ c₃ i = θ))) := by
    have hun₃ : ∀ j, pb q < j → j ≤ P - 1 → c₂ (f j) ≠ β ∧ c₂ (f j) ≠ θ := fun j h1 h3 =>
      ⟨by rw [htop₂ j h1 h3]; exact hunβ j h1 h3,
        by rw [htop₂ j h1 h3]; exact hunΓ θ hθd j h1 h3⟩
    have huββ₂ : Misses ends s c₂ uβ β := (hm₂c uβ (h21 huβ) β).mpr huββ
    have hw1θ₂ : Misses ends s c₂ w1 θ := (hm₂c w1 (hUP hw1U) θ).mpr hw1θ
    by_cases huβU : uβ ∈ U
    · obtain ⟨c₃, S₃, hm₃, hyθ₃, -, -, hst₃⟩ := S₂.swap_last_low G hI hmM hβθ hyβ₂ huβU hw1U
        huββ₂ hw1θ₂ hβ0 hθ0 (i₀ := P - 1) (by omega) (by omega)
        (fun i h1 h3 => Or.inl (hun₃ i h1 h3))
        (fun _ x hx d' hd' hxΓ => by
          rcases hx with rfl | rfl
          · obtain ⟨v, hv, hmv⟩ := hβres' c₂ hm₂c d' hd' hxΓ
            exact ⟨v, h21 hv, hmv⟩
          · by_cases hdd : d' = d₀
            · rw [hdd]; exact ⟨y (P - 1), hyP1, (hm₂c _ hyP1 d₀).mpr hd₀y⟩
            · exact absurd hθd (Finset.disjoint_left.mp
                (S₂.hier.top.gdisj d' d₀ hd' hd₀₂ hdd) hxΓ))
      exact ⟨c₃, S₃, hm₃, hyθ₃, hst₃⟩
    · obtain ⟨t', ht'1, ht'P, hyt'⟩ : ∃ t', 1 ≤ t' ∧ t' ≤ P - 2 ∧ y t' = uβ := by
        rcases mem_TV.mp huβ with h' | h'
        · exact absurd (base_subset_TV _ h') huβU
        · exact h'
      have ht'q : pb q < t' := by
        by_contra hle
        push Not at hle
        exact huβU (hyt' ▸ mem_TV_self ht'1 hle)
      obtain ⟨c₃, S₃, hm₃, hyθ₃, -, -, hst₃⟩ := S₂.swap_to_reserved G hI hmM hIH' hβ0
        (t := t') (T := P - 1) ht'q (by omega) (by omega) (hyt' ▸ huββ₂) hyβ₂
        (fun j h1 _ h3 => (hun₃ j h1 h3).1) hd₀₂ hθd
        ⟨y (P - 1), hyP1, (hm₂c _ hyP1 d₀).mpr hd₀y⟩ (fun j h1 h3 => (hun₃ j h1 h3).2)
      exact ⟨c₃, S₃, hm₃, hyθ₃, hst₃⟩
  have hfP3 : c₃ (f P) = β := by
    have hne : c₃ (f P) ≠ θ := hyθ₃ (f P) hfPmem hJP.incident_left
    rcases hst₃ (f P) with h' | ⟨-, h' | h'⟩
    · exact absurd (h'.trans hfP2) hne
    · exact h'
    · exact absurd h' hne
  have hm₃c : ∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c₃ v d ↔ Misses ends s c v d :=
    fun v hv d => (hm₃ v hv d).trans (hm₂c v hv d)
  -- Step 4: `T⁻` under `c₃`
  have hl := S₃.lastTwo h2 hnotj (by rw [hfP3, hm₃c _ hyP1]; exact hβy1)
    (fun d' hd' hβd => by
      rw [hfP3] at hβd
      obtain ⟨v, hv, hmv⟩ := hβres' c₃ hm₃c d' hd' hβd
      intro hmy
      have hvy : v ≠ y (P - 1) := fun h => S.hier.new_all (show 1 ≤ P - 1 by omega)
        (by omega) (by rw [show P - 1 - 1 = P - 2 by omega]; exact h ▸ hv)
      exact S.el v (h21 hv) (y (P - 1)) hyP1 hvy d' ((hm₃c v (h21 hv) d').mp hmv)
        ((hm₃c _ hyP1 d').mp hmy))
  have hel := S₃.minus_elem hIH hBE hmM hl
  rw [TV_dropY_last (by omega)] at hel
  have hyPw : y P ≠ w1 := fun h =>
    S.hier.new_all (by omega) le_rfl (h ▸ hUP hw1U)
  exact hel (y P) (mem_insert_self _ _) w1 (mem_insert_of_mem (hU2 hw1U)) hyPw θ hyθ₃
    ((hm₃c w1 (hUP hw1U) θ).mpr hw1θ)

end GoldbergSeymour

-- Source module GoldbergSeymour.HierCase2B
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's Case 2 when the common colour is missing at `y (P - 1)`

* `AState.caseA`: the colour `θ` of `f P` is not missing at `y (P - 1)` (Cases 2.1.1, 2.2.1):
  `case_star` or `caseA2`.
* `AState.caseB`: `θ` is missing at `y (P - 1)` (Cases 2.1.2, 2.2.2): with an intermediate colour
  `z` (reserved for the common colour `a` or for `θ` if one of them is dangerous, a free colour
  otherwise), the swaps `φ / P_{y_p}(a, z)` and `π / P_{y_p}(z, θ)` make `θ` the common colour
  and recolour `f P` with `z`, which is not missing at `y (P - 1)`: back to `caseA`.
* `AState.case2_last`: hence no colour `≠ α₀` is missing at both `y (P - 1)` and `y P`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

/-- **Cases 2.1.1 and 2.2.1.** -/
theorem AState.caseA (G : GSCtx ends s e k n) {M d : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M) (hIH : AIH ends s e k n M q P d)
    (hBE : BaseElem ends s e k n M) (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (h2 : pb q + 2 ≤ P) (hnotj : ¬ Joins ends (f P) (y P) (y (P - 1)))
    (hθ1 : ¬ Misses ends s c (y (P - 1)) (c (f P))) {a : Fin k} (ha0 : a ≠ α₀)
    (ha1 : Misses ends s c (y (P - 1)) a) (ha2 : Misses ends s c (y P) a) : False := by
  by_cases hres : ∀ d', Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d' →
      c (f P) ∈ Γ q d' → ¬ Misses ends s c (y (P - 1)) d'
  · exact S.case_star G hI hmM hIH hBE h2 hnotj hθ1 hres ha0 ha1 ha2
  · push Not at hres
    obtain ⟨d₀, hd₀, hθd, hd₀y⟩ := hres
    exact S.caseA2 G hI hmM hIH hBE h2 hnotj hθ1 hd₀ hθd hd₀y ha0 ha1 ha2

set_option maxHeartbeats 16000000 in
/-- **Cases 2.1.2 and 2.2.2.** -/
theorem AState.caseB (G : GSCtx ends s e k n) {M d : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M) (hIH : AIH ends s e k n M q P d)
    (hBE : BaseElem ends s e k n M) (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (h2 : pb q + 2 ≤ P) (hnotj : ¬ Joins ends (f P) (y P) (y (P - 1)))
    (hθ1 : Misses ends s c (y (P - 1)) (c (f P))) {a : Fin k} (ha0 : a ≠ α₀)
    (ha1 : Misses ends s c (y (P - 1)) a) (ha2 : Misses ends s c (y P) a) : False := by
  set Dn := (range (n + 1)).image δ with hDn
  set U := TV (L m) y (pb q) with hU
  set θ := c (f P) with hθdef
  have hIH' := hIH.prefixIH_short (α₀ := α₀) (γ := γ) (δ := δ) (L := L) (w := w) (pb := pb)
    (Γ := Γ) hBE hmM y f
  have hyP1 : y (P - 1) ∈ TV (L m) y (P - 1) := mem_TV_self (by omega) le_rfl
  have hUP : U ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have h21 : TV (L m) y (P - 2) ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have hy1U : y (P - 1) ∉ U := fun h => S.hier.new_all (show 1 ≤ P - 1 by omega) (by omega)
    (TV_mono (by omega) h)
  have honly : ∀ {b : Fin k}, Misses ends s c (y (P - 1)) b →
      ∀ v ∈ TV (L m) y (P - 2), ¬ Misses ends s c v b := by
    intro b hb v hv
    have h' := S.only_at (t := P - 1) (by omega) (by omega) hb
    rw [show P - 1 - 1 = P - 2 by omega] at h'
    exact h' v hv
  have hU2 : U ⊆ TV (L m) y (P - 2) := TV_mono (by omega)
  have hfPmem : f P ∈ s := (S.hier.joins_all (by omega) le_rfl).1
  obtain ⟨uP, -, hJP⟩ := (S.hier.joins_all (by omega) le_rfl).2
  obtain ⟨z₀, hz₀, hz₀α⟩ := S.base.exαL
  have hθ0 : θ ≠ α₀ := fun h => honly hθ1 z₀ (hU2 (base_subset_TV _ hz₀)) (h ▸ hz₀α)
  have hθa : θ ≠ a := fun h => ha2 (f P) hfPmem hJP.incident_left h
  have hunA : ∀ j, pb q < j → 2 ≤ j → j ≤ P - 1 → c (f j) ≠ a := fun j h1 h2' h3 =>
    S.not_col_of_only (t := P - 1) (by omega) (by omega) ha1 h2' h3
  have hunθ : ∀ j, pb q < j → 2 ≤ j → j ≤ P - 1 → c (f j) ≠ θ := fun j h1 h2' h3 =>
    S.not_col_of_only (t := P - 1) (by omega) (by omega) hθ1 h2' h3
  have haU : ∀ v ∈ U, ¬ Misses ends s c v a := fun v hv => honly ha1 v (hU2 hv)
  have hθU : ∀ v ∈ U, ¬ Misses ends s c v θ := fun v hv => honly hθ1 v (hU2 hv)
  -- the intermediate colour
  obtain ⟨z, wz, hwz, hwzz, hz0, hza, hzθ, hzy1, hunz, hΓz, hndz⟩ : ∃ (z : Fin k) (wz : V),
      wz ∈ TV (L m) y (P - 2) ∧ Misses ends s c wz z ∧ z ≠ α₀ ∧ z ≠ a ∧ z ≠ θ ∧
      ¬ Misses ends s c (y (P - 1)) z ∧
      (∀ j, pb q < j → 2 ≤ j → j ≤ P - 1 → c (f j) ≠ z) ∧
      (∀ d', Dang ends s c Dn U d' → z ∈ Γ q d' →
        ∃ v ∈ TV (L m) y (P - 1), Misses ends s c v d') ∧
      (wz ∉ U → ¬ Dang ends s c Dn U a ∧ ¬ Dang ends s c Dn U z ∧ ¬ Dang ends s c Dn U θ) := by
    -- a reserved colour for a dangerous colour `d₁ ∈ {a, θ}` missing at `y (P - 1)`
    have hres : ∀ d₁, Dang ends s c Dn U d₁ → Misses ends s c (y (P - 1)) d₁ →
        ∃ (z : Fin k) (wz : V),
        wz ∈ TV (L m) y (P - 2) ∧ Misses ends s c wz z ∧ z ≠ α₀ ∧ z ≠ a ∧ z ≠ θ ∧
        ¬ Misses ends s c (y (P - 1)) z ∧
        (∀ j, pb q < j → 2 ≤ j → j ≤ P - 1 → c (f j) ≠ z) ∧
        (∀ d', Dang ends s c Dn U d' → z ∈ Γ q d' →
          ∃ v ∈ TV (L m) y (P - 1), Misses ends s c v d') ∧
        (wz ∉ U → ¬ Dang ends s c Dn U a ∧ ¬ Dang ends s c Dn U z ∧
          ¬ Dang ends s c Dn U θ) := by
      intro d₁ hd₁ hd₁y
      obtain ⟨z, hz⟩ : (Γ q d₁).Nonempty := by
        rw [← Finset.card_pos, S.hier.top.gcard d₁ hd₁]; omega
      obtain ⟨hz0, -, wz, hwzU, hwzz⟩ := S.hier.top.gsub d₁ hd₁ z hz
      refine ⟨z, wz, hU2 hwzU, hwzz, hz0, fun h => haU wz hwzU (h ▸ hwzz),
        fun h => hθU wz hwzU (h ▸ hwzz), fun h => honly h wz (hU2 hwzU) hwzz,
        fun j h1 _ h3 hcz => ?_, fun d' hd' hzd' => ?_, fun h => absurd hwzU h⟩
      · obtain ⟨v, hv, hmv⟩ := S.hier.top.use j h1 (by omega) d₁ hd₁ (by rw [hcz]; exact hz)
        exact honly hd₁y v (TV_mono (by omega) hv) hmv
      · by_cases hdd : d' = d₁
        · rw [hdd]; exact ⟨y (P - 1), hyP1, hd₁y⟩
        · exact absurd hz (Finset.disjoint_left.mp (S.hier.top.gdisj d' d₁ hd' hd₁ hdd) hzd')
    by_cases hda : Dang ends s c Dn U a
    · exact hres a hda ha1
    by_cases hdθ : Dang ends s c Dn U θ
    · exact hres θ hdθ hθ1
    -- a free colour
    have hel : Elementary ends s c (TV (L m) y (P - 2)) := fun x hx z' hz' =>
      S.el x (h21 hx) z' (h21 hz')
    obtain ⟨β, ⟨uβ, huβ, huββ⟩, hβ0, hβF, hβun, hβnd, hβres⟩ :=
      exists_free_colour_hier G S.base S.hier (t := P - 2) (by omega) (by omega) hel
        {c (f (P - 1)), θ, a} (Finset.card_le_three.trans (by omega))
    have hβ1 : β ≠ c (f (P - 1)) := fun h => hβF (by simp [h])
    refine ⟨β, uβ, huβ, huββ, hβ0, fun h => hβF (by simp [h]), fun h => hβF (by simp [h]),
      fun h => honly h uβ huβ huββ, fun j h1 _ h3 => ?_, fun d' hd' hβd => ?_,
      fun _ => ⟨hda, hβnd, hdθ⟩⟩
    · rcases Nat.eq_or_lt_of_le h3 with h' | hlt
      · rw [h']; exact fun h => hβ1 h.symm
      · exact hβun j h1 (by omega)
    · obtain ⟨v, hv, hmv⟩ := hβres d' hd' hβd
      exact ⟨v, h21 hv, hmv⟩
  -- first swap: `z` at `y P`
  obtain ⟨c₁, S₁, hm₁, hyz₁, hk₁, -⟩ := S.swap_gen G hI hmM hIH' (Ne.symm hza) ha2 ha0 hz0
    hyP1 (h21 hwz) ha1 hwzz (fun j h1 h2' h3 => ⟨hunA j h1 h2' h3, hunz j h1 h2' h3⟩)
    (fun x hx d' hd' hxd => by
      rcases hx with rfl | rfl
      · obtain ⟨-, -, v, hv, hmv⟩ := S.hier.top.gsub d' hd' x hxd
        exact absurd hmv (haU v hv)
      · exact hΓz d' hd' hxd)
    (fun _ hwU => ⟨(hndz hwU).1, (hndz hwU).2.1⟩)
  have hfP1 : c₁ (f P) = θ := hk₁ (f P) hθa (fun h => hzθ h.symm)
  have htop₁ : ∀ j, pb q < j → 2 ≤ j → j ≤ P - 1 → c₁ (f j) = c (f j) := fun j h1 h2' h3 =>
    hk₁ (f j) (hunA j h1 h2' h3) (hunz j h1 h2' h3)
  have hdang₁ : ∀ d', Dang ends s c₁ Dn U d' ↔ Dang ends s c Dn U d' := fun d' =>
    dang_congr (fun v hv => hm₁ v (hUP hv))
  -- second swap: `θ` at `y P`, `f P` recoloured with `z`
  obtain ⟨c₂, S₂, hm₂, hyθ₂, -, hst₂⟩ := S₁.swap_gen G hI hmM hIH' hzθ hyz₁ hz0 hθ0
    (h21 hwz) hyP1 ((hm₁ wz (h21 hwz) z).mpr hwzz) ((hm₁ _ hyP1 θ).mpr hθ1)
    (fun j h1 h2' h3 => by
      rw [htop₁ j h1 h2' h3]; exact ⟨hunz j h1 h2' h3, hunθ j h1 h2' h3⟩)
    (fun x hx d' hd' hxd => by
      have hd'c := (hdang₁ d').mp hd'
      rcases hx with rfl | rfl
      · obtain ⟨v, hv, hmv⟩ := hΓz d' hd'c hxd
        exact ⟨v, hv, (hm₁ v hv d').mpr hmv⟩
      · obtain ⟨-, -, v, hv, hmv⟩ := S.hier.top.gsub d' hd'c _ hxd
        exact absurd hmv (hθU v hv))
    (fun hwU _ => ⟨fun h => (hndz hwU).2.1 ((hdang₁ z).mp h),
      fun h => (hndz hwU).2.2 ((hdang₁ θ).mp h)⟩)
  have hfP2 : c₂ (f P) = z := by
    have hne : c₂ (f P) ≠ θ := hyθ₂ (f P) hfPmem hJP.incident_left
    rcases hst₂ (f P) with h' | ⟨-, h' | h'⟩
    · exact absurd (h'.trans hfP1) hne
    · exact h'
    · exact absurd h' hne
  have hm₂c : ∀ v ∈ TV (L m) y (P - 1), ∀ d', Misses ends s c₂ v d' ↔ Misses ends s c v d' :=
    fun v hv d' => (hm₂ v hv d').trans (hm₁ v hv d')
  exact S₂.caseA G hI hmM hIH hBE h2 hnotj
    (by rw [hfP2, hm₂c _ hyP1]; exact hzy1) hθ0 ((hm₂c _ hyP1 θ).mpr hθ1) hyθ₂

/-- **No colour `≠ α₀` is missing at both `y (P - 1)` and `y P`** (Case 2, `v = y (P - 1)`). -/
theorem AState.case2_last (G : GSCtx ends s e k n) {M d : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M) (hIH : AIH ends s e k n M q P d)
    (hBE : BaseElem ends s e k n M) (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (h2 : pb q + 2 ≤ P) (hnotj : ¬ Joins ends (f P) (y P) (y (P - 1))) {a : Fin k}
    (ha0 : a ≠ α₀) (ha1 : Misses ends s c (y (P - 1)) a) (ha2 : Misses ends s c (y P) a) :
    False := by
  by_cases hθ1 : Misses ends s c (y (P - 1)) (c (f P))
  · exact S.caseB G hI hmM hIH hBE h2 hnotj hθ1 ha0 ha1 ha2
  · exact S.caseA G hI hmM hIH hBE h2 hnotj hθ1 ha0 ha1 ha2

end GoldbergSeymour

-- Source module GoldbergSeymour.HierCase23
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's Case 2.3 and Statement A

* `AState.claim512`: Jing's Claim 5.12 (path index `j = P`, a colour `α` missing at `y P` and in
  `T(y_{P-2})`, not dangerous). A free colour `β` of `T(y_{P-2})` unused on the top edges is
  brought to `y P` (directly if `α` is unused on the top edges, else by `T′` / `swap_far`), and
  then Jing's Cases 2.3.1 and 2.3.2 are `case3_final` with `j = P - 1`, ending in `case2_last`.
* `AState.case23`: Case 2.3 (also for a dangerous `α`).
* `caseRest`: Jing's Cases 2 and 3; `stmtA_of_prev`: Statement A for `q` levels.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}

set_option maxHeartbeats 8000000 in
/-- **Jing's Claim 5.12 and Cases 2.3.1, 2.3.2.** -/
theorem AState.claim512 (G : GSCtx ends s e k n) {M d : ℕ}
    (hI : ∀ j' ≤ q, StmtI ends s e k n M j') (hmM : m ≤ M) (hIH : AIH ends s e k n M q P d)
    (hBE : BaseElem ends s e k n M) (hPIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) (h2 : pb q + 2 ≤ P)
    (hnotj : ¬ Joins ends (f P) (y P) (y (P - 1))) {α : Fin k} (hα0 : α ≠ α₀)
    (hyα : Misses ends s c (y P) α) {v : V} (hv : v ∈ TV (L m) y (P - 2))
    (hmv : Misses ends s c v α)
    (hndα : ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) α) : False := by
  have hlt := S.lt
  -- the end: Cases 2.3.1 and 2.3.2 are Cases 3.1 and 3.2 with `j = P - 1`
  have hHigh : C3High ends s e n α₀ γ δ L w m y f pb Γ q P (P - 1) := by
    intro c' S' i hi hiP β hβi hβP
    obtain rfl : i = P - 1 := by omega
    exact S'.case2_last G hI hmM hIH hBE h2 hnotj (S'.ne_α₀_of_top (by omega) hiP hβi) hβi hβP
  have fin : ∀ (c' : ι → Fin k), AState ends s e n c' α₀ γ δ L w m y f pb Γ q P →
      ∀ β, Misses ends s c' (y P) β → ∀ vβ ∈ TV (L m) y (P - 2), Misses ends s c' vβ β →
      β ≠ α₀ → ¬ Dang ends s c' ((range (n + 1)).image δ) (TV (L m) y (pb q)) β →
      ResOK ends s c' ((range (n + 1)).image δ) (L m) y pb Γ q (P - 2) β →
      (∀ i, pb q < i → 2 ≤ i → i ≤ P - 1 → c' (f i) ≠ β) → False :=
    fun c' S' β hyβ vβ hvβ hmβ hβ0 hndβ hβu hunβ =>
      S'.case3_final G hI hmM hPIH hHigh (by omega) (by omega) hyβ (TV_mono (by omega) hvβ) hmβ
        hβ0 hndβ (hβu.mono (by omega)) hunβ
  have helP : Elementary ends s c (TV (L m) y (P - 2)) := fun x hx z hz =>
    S.el x (TV_mono (by omega) hx) z (TV_mono (by omega) hz)
  obtain ⟨β, ⟨vβ, hvβ, hmβ⟩, hβ0, hβF, hunβ, hndβ, hβu⟩ := exists_free_colour_hier G S.base
    S.hier (t := P - 2) (by omega) (by omega) helP {α, c (f (P - 1)), c (f P)}
    (Finset.card_le_three.trans (by norm_num))
  simp only [mem_insert, mem_singleton, not_or] at hβF
  obtain ⟨hβα, hβ1, hβ2⟩ := hβF
  have hunβ' : ∀ i, pb q < i → 2 ≤ i → i ≤ P → c (f i) ≠ β := by
    intro i h1 _ h3
    rcases Nat.lt_or_ge i (P - 1) with h | h
    · exact hunβ i h1 (by omega)
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · rw [← h']; exact fun h'' => hβ1 h''.symm
      · obtain rfl : i = P := by omega
        exact fun h'' => hβ2 h''.symm
  by_cases hyβ : Misses ends s c (y P) β
  · exact fin c S β hyβ vβ hvβ hmβ hβ0 hndβ hβu fun i h1 h2 h3 => hunβ' i h1 h2 (by omega)
  have hαβ : α ≠ β := fun h => hβα h.symm
  have hvP : v ∈ TV (L m) y (P - 1) := TV_mono (by omega) hv
  have hvβP : vβ ∈ TV (L m) y (P - 1) := TV_mono (by omega) hvβ
  obtain ⟨hfP, uP, -, hJP⟩ := S.hier.joins_all (by omega : 1 ≤ P) le_rfl
  by_cases hunα : ∀ i, pb q < i → 2 ≤ i → i ≤ P → c (f i) ≠ α
  · -- `α` unused on the top edges: swap `α` and `β` directly
    obtain ⟨c₁, S₁, hm₁, hyβ₁, hk₁, -⟩ := S.swap_gen_at G hI hmM hPIH hαβ hyα hα0 hβ0
      (i₀ := P) (by omega) le_rfl (TV_mono (by omega) hv) (TV_mono (by omega) hvβ) hvP hvβP
      hmv hmβ (fun i h1 h2 h3 => ⟨hunα i h1 h2 h3, hunβ' i h1 h2 h3⟩)
      (fun h => absurd h (lt_irrefl P)) (fun _ _ => ⟨hndα, hndβ⟩)
    refine fin c₁ S₁ β hyβ₁ vβ hvβ ((hm₁ vβ hvβP β).mpr hmβ) hβ0
      (fun h => hndβ ((dang_of_swap (TV_mono (by omega)) hm₁).mp h))
      (ResOK.of_swap hβu (T := P - 1) (by omega) (by omega) hm₁) (fun i h1 h2 h3 => ?_)
    rw [hk₁ _ (hunα i h1 h2 (by omega)) (hunβ' i h1 h2 (by omega))]
    exact hunβ' i h1 h2 (by omega)
  -- `α` colours a top edge `f i`, `i < P`: Definition 5 (i) for `α` relative to `T(y_{P-2})`
  push Not at hunα
  obtain ⟨i, hi1, hi2, hiP, hci⟩ := hunα
  have hiP' : i ≠ P := by
    rintro rfl
    exact hyα _ hfP hJP.incident_left hci
  have hαu : ResOK ends s c ((range (n + 1)).image δ) (L m) y pb Γ q (P - 2) α := by
    intro d hd hαd
    obtain ⟨u, hu, hmu⟩ := S.hier.top.use i hi1 hiP d hd (by rw [hci]; exact hαd)
    exact ⟨u, TV_mono (by omega) hu, hmu⟩
  by_cases hreach : ∃ z ∈ TV (L m) y (P - 1), (kempeGraph ends s c α β).Reachable (y P) z
  · obtain ⟨z, hz, hr⟩ := hreach
    exact S.graft_contra hIH hmM (hBE c α₀ γ δ L w m hmM S.base) h2 le_rfl hyα ⟨v, hv, hmv⟩
      ⟨vβ, hvβ, hmβ⟩ hαu hβu hz hr
  push Not at hreach
  obtain ⟨c', S', hm', hyβ', hkeep⟩ := S.swap_far G h2 le_rfl hαβ hyα hyβ hα0 hβ0
    ⟨v, hv, hmv⟩ ⟨vβ, hvβ, hmβ⟩ hndα hndβ hαu hβu hreach
  refine fin c' S' β hyβ' vβ hvβ ((hm' vβ hvβP β).mpr hmβ) hβ0
    (fun h => hndβ ((dang_of_swap (TV_mono (by omega)) hm').mp h))
    (ResOK.of_swap hβu (T := P - 1) (by omega) (by omega) hm') (fun i h1 h2 h3 => ?_)
  have hci' : c' (f i) = c (f i) := by
    obtain ⟨hmem, -, -, -⟩ := S.hier.joins_all (by omega : 1 ≤ i) (by omega)
    obtain ⟨-, u, hu, hJ⟩ := S.hier.joins_all (by omega : 1 ≤ i) (by omega)
    exact hkeep _ hmem _ (mem_TV_self (by omega) h3) hJ.incident_left
  rw [hci']; exact hunβ' i h1 h2 (by omega)

set_option maxHeartbeats 8000000 in
/-- **Jing's Case 2.3**: a colour missing at `y P` and in `T(y_{P-2})`. -/
theorem AState.case23 (G : GSCtx ends s e k n) {M d : ℕ}
    (hI : ∀ j' ≤ q, StmtI ends s e k n M j') (hmM : m ≤ M) (hIH : AIH ends s e k n M q P d)
    (hBE : BaseElem ends s e k n M) (hPIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) (h2 : pb q + 2 ≤ P)
    (hnotj : ¬ Joins ends (f P) (y P) (y (P - 1))) {α : Fin k} (hα0 : α ≠ α₀)
    (hyα : Misses ends s c (y P) α) {v : V} (hv : v ∈ TV (L m) y (P - 2))
    (hmv : Misses ends s c v α) : False := by
  set Dn := (range (n + 1)).image δ with hDn
  have hlt := S.lt
  have hvP : v ∈ TV (L m) y (P - 1) := TV_mono (by omega) hv
  by_cases hdα : Dang ends s c Dn (TV (L m) y (pb q)) α
  · -- `α = δ_m`: swap it with `x ∈ Γ_q^m` (missing in `U_q`)
    have hvU : v ∉ TV (L m) y (pb q) := fun h => hdα.2 v h hmv
    obtain ⟨t, ht, htP, rfl⟩ := top_index_at S.hier.low hv hvU
    have honlyα := S.only_at (t := t) (by omega) (by omega) hmv
    have hαU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v α := hdα.2
    obtain ⟨x, hx⟩ : (Γ q α).Nonempty := by
      rw [← Finset.card_pos, S.hier.top.gcard α hdα]; omega
    obtain ⟨hx0, -, vx, hvx, hmx⟩ := S.hier.top.gsub α hdα x hx
    have hvxP : vx ∈ TV (L m) y (P - 1) := TV_mono (by omega) hvx
    have hαx : α ≠ x := fun h => hαU vx hvx (h ▸ hmx)
    have hytt : y t ∈ TV (L m) y t := mem_TV_self (by omega) le_rfl
    obtain ⟨c₁, S₁, hm₁, hyx, -, -⟩ := S.swap_gen_at G hI hmM hPIH hαx hyα hα0 hx0
      (i₀ := t) (by omega) (by omega) hytt (TV_mono (by omega) hvx) hvP hvxP hmv hmx
      (fun i h1 h2 h3 => ⟨S.not_col_of_only (by omega) (by omega) hmv h2 h3,
        S.unused_of_reserved hdα hx (t := t - 1) honlyα i h1 (by omega) (by omega)⟩)
      (fun _ z hz d hd hzd => by
        rcases hz with rfl | rfl
        · exact absurd hzd (S.not_reserved hαU hd)
        · rw [S.reserved_eq hd hdα hzd hx]; exact ⟨_, hytt, hmv⟩)
      (fun _ h => absurd hvx h)
    have hmx₁ : Misses ends s c₁ vx x := (hm₁ vx hvxP x).mpr hmx
    exact S₁.claim512 G hI hmM hIH hBE hPIH h2 hnotj hx0 hyx (TV_mono (by omega) hvx) hmx₁
      (fun h => h.2 vx hvx hmx₁)
  · exact S.claim512 G hI hmM hIH hBE hPIH h2 hnotj hα0 hyα hv hmv hdα

/-- **Jing's Cases 2 and 3.** -/
theorem caseRest (G : GSCtx ends s e k n) {M q : ℕ} (hI : ∀ j' ≤ q, StmtI ends s e k n M j')
    (hBE : BaseElem ends s e k n M) :
    ∀ j d, AIH ends s e k n M q j d → CaseRest ends s e k n M q j d := by
  intro j d hIH c α₀ γ δ L w m y f pb Γ P hmM hBL S hPd hj hjP hpath hnotj α hα0 v hv hmv hyα
  rcases Nat.lt_or_ge j P with hjP' | hjP'
  · exact S.case3 G hI hmM hIH hBL hPd hj hjP' hpath hα0 hv hmv hyα
  obtain rfl : j = P := by omega
  have hPIH := hIH.prefixIH (Γ := Γ) hmM hBL hPd (by omega) le_rfl hpath
  by_cases hv1 : v = y (j - 1)
  · subst hv1
    exact S.case2_last G hI hmM hIH hBE (by omega) hnotj hα0 hmv hyα
  have hv2 : v ∈ TV (L m) y (j - 2) := by
    rcases mem_TV.mp hv with hL | ⟨i, hi1, hiP, rfl⟩
    · exact base_subset_TV _ hL
    · have hi : i ≠ j - 1 := fun h => hv1 (by rw [h])
      exact mem_TV_self hi1 (by omega)
  exact S.case23 G hI hmM hIH hBE hPIH (by omega) hnotj hα0 hyα hv2 hmv

/-- **Statement A for `q` levels**, from Statement I up to `q`, Statement A below `q` and the
elementarity of the base levels. -/
theorem stmtA_of_prev (G : GSCtx ends s e k n) {M q : ℕ}
    (hI : ∀ j' ≤ q, StmtI ends s e k n M j') (hAprev : ∀ q' < q, StmtA ends s e k n M q')
    (hBE : BaseElem ends s e k n M) : StmtA ends s e k n M q :=
  stmtA_of_rest G hI hAprev hBE (caseRest G hI hBE)

end GoldbergSeymour

-- Source module GoldbergSeymour.HierB
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Jing's Statement B: a hierarchy covering the next level

`stmtB`: if every hierarchy over the base colouring `c` is elementary (Statement A for all
numbers of levels), then `clo c (insert (w m) (L m))`, the next level, is elementary.

The hierarchy is built greedily. The reserved sets `Γ^0` are disjoint pairs of colours missing in
`L m` (`exists_disjoint_pairs`; there are enough colours by `Base.card_missSet`). The first
level starts with the connecting edge into `w m` and is closed up to the reserved colours
(`IsLvl.exists_gclosed`). As long as the last level `U_j` is not closed, a boundary edge `g` of a
missing colour has its colour reserved for some `d_k` that is still dangerous; the pair of `d_k`
is replaced by two colours missing at new vertices of `U_j` (there are at least two: `U_j` and
`U_{j-1}` are elementary and of odd size), and a new level starting with `g` is grown. When
`U_j` is closed it is the closure of `insert (w m) (L m)`.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)}

omit [DecidableEq V] [Fintype V] [Fintype ι] in
/-- Pairwise disjoint pairs inside a pool with at least `2 |D|` elements. -/
theorem exists_disjoint_pairs (D : Finset (Fin k)) :
    ∀ pool : Finset (Fin k), 2 * D.card ≤ pool.card →
      ∃ G : Fin k → Finset (Fin k), (∀ d ∈ D, G d ⊆ pool ∧ (G d).card = 2) ∧
        ∀ d ∈ D, ∀ d' ∈ D, d ≠ d' → Disjoint (G d) (G d') := by
  refine Finset.induction_on D ?_ ?_
  · intro pool _
    exact ⟨fun _ => ∅, fun d hd => absurd hd (notMem_empty d),
      fun d hd => absurd hd (notMem_empty d)⟩
  · intro a D ha ih pool h
    rw [card_insert_of_notMem ha] at h
    obtain ⟨pr, hprsub, hprcard⟩ := exists_subset_card_eq (show 2 ≤ pool.card by omega)
    have hcard := card_sdiff_add_card_eq_card hprsub
    obtain ⟨G', hG1, hG2⟩ := ih (pool \ pr) (by omega)
    have hdis : ∀ d ∈ D, Disjoint pr (G' d) := fun d hd =>
      Finset.disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp ((hG1 d hd).1 hx')).2 hx
    refine ⟨fun d => if d = a then pr else G' d, ?_, ?_⟩
    · intro d hd
      dsimp only
      by_cases hda : d = a
      · rw [if_pos hda]; exact ⟨hprsub, hprcard⟩
      · have hdD : d ∈ D := (mem_insert.mp hd).resolve_left hda
        rw [if_neg hda]
        exact ⟨(hG1 d hdD).1.trans sdiff_subset, (hG1 d hdD).2⟩
    · intro d hd d' hd' hne
      dsimp only
      by_cases hda : d = a <;> by_cases hd'a : d' = a
      · exact absurd (hda.trans hd'a.symm) hne
      · rw [if_pos hda, if_neg hd'a]
        exact hdis d' ((mem_insert.mp hd').resolve_left hd'a)
      · rw [if_neg hda, if_pos hd'a]
        exact (hdis d ((mem_insert.mp hd).resolve_left hda)).symm
      · rw [if_neg hda, if_neg hd'a]
        exact hG2 d ((mem_insert.mp hd).resolve_left hda) d'
          ((mem_insert.mp hd').resolve_left hd'a) hne

omit [Fintype ι] in
/-- An elementary set closed for a colour missing in it has odd size. -/
theorem odd_card_of_colClosed (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hc : ProperOn ends s c)
    {X : Finset V} (hel : Elementary ends s c X) {x0 : V} (hx0 : x0 ∈ X) {a : Fin k}
    (ha : Misses ends s c x0 a) (hcl : ∀ g ∈ s, IsBoundary ends X g → c g ≠ a) :
    Odd X.card := by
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
    exact hcl i hi hb hca
  rw [hM, hB, card_singleton, card_empty] at h
  exact ⟨((edgesIn ends s X).filter fun i => c i = a).card, by omega⟩

omit [Fintype ι] in
theorem IsLow.congr_Γ {Dn : Finset (Fin k)} {B : Finset V} {q : ℕ}
    (h : IsLow ends s c α₀ γ Dn B y f pb Γ q) {Γ' : ℕ → Fin k → Finset (Fin k)}
    (hΓ : ∀ i < q, Γ' i = Γ i) : IsLow ends s c α₀ γ Dn B y f pb Γ' q :=
  ⟨h.zero, h.lt, fun j hj => by rw [hΓ j hj]; exact h.lvl j hj,
    fun j hj => by rw [hΓ j hj]; exact h.closed j hj,
    fun j hj => by rw [hΓ j (by omega), hΓ (j + 1) hj]; exact h.fresh j hj⟩

omit [Fintype ι] in
/-- The vertices of a hierarchy lie in the closure of the base with the first tree vertex. -/
theorem IsLow.tv_subset_clo {Dn : Finset (Fin k)} {B : Finset V} {q : ℕ} {δn : Fin k} {wm : V}
    (h : IsLow ends s c α₀ γ Dn B y f pb Γ q) (hF : FirstE c δn wm y f (pb q)) :
    ∀ i ≤ pb q, TV B y i ⊆ clo ends s c (insert wm B) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [TV_zero]
    exact (subset_insert _ _).trans (subset_clo _)
  | succ i ih =>
    intro hi
    have hsub := ih (by omega)
    rw [TV_succ]
    refine insert_subset ?_ hsub
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [(hF (by omega)).1]
      exact subset_clo _ (mem_insert_self _ _)
    · obtain ⟨j, hj, h2, h3⟩ := IsLow.exists_lvl (by omega : 1 ≤ i + 1) q h hi
      have hlvl := h.lvl j hj
      obtain ⟨u, hu, hJ⟩ := hlvl.joins (i + 1) h2 h3
      obtain ⟨v, hv, hmv⟩ := hlvl.taa (i + 1) h2 h3 (by omega)
      rw [Nat.add_sub_cancel] at hu hv
      by_contra hout
      exact clo_closed (insert wm B) (f (i + 1)) (hlvl.mem (i + 1) h2 h3)
        (hJ.symm.isBoundary (hsub hu) hout) v (hsub hv) hmv

set_option maxHeartbeats 4000000 in
/-- **The iteration of Statement B.** -/
theorem stmtB_aux (G : GSCtx ends s e k n) {M : ℕ} (hA : ∀ q, StmtA ends s e k n M q)
    (hmM : m ≤ M) (hB : Base ends s c e α₀ γ δ n L w m)
    (helB : Elementary ends s c (L m)) :
    ∀ (N : ℕ) (y : ℕ → V) (f : ℕ → ι) (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k)) (j : ℕ),
      IsLow ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ (j + 1) →
      FirstE c (δ n) (w m) y f (pb (j + 1)) →
      Fintype.card V - (TV (L m) y (pb (j + 1))).card ≤ N →
      Elementary ends s c (clo ends s c (insert (w m) (L m))) := by
  intro N
  induction N with
  | zero =>
    intro y f pb Γ j hLow hF hN
    -- the tree covers all vertices
    have hall : TV (L m) y (pb (j + 1)) = univ := by
      apply eq_univ_of_card
      have := card_le_univ (TV (L m) y (pb (j + 1)))
      omega
    have hel := hA j c α₀ γ δ L w m y f pb Γ (pb (j + 1)) hmM hB hLow.isHier hF
    rw [hall] at hel
    exact fun x _ z _ => hel x (mem_univ _) z (mem_univ _)
  | succ N ih =>
    intro y f pb Γ j hLow hF hN
    set Dn := (range (n + 1)).image δ with hDn
    set U := TV (L m) y (pb (j + 1)) with hU
    set W := TV (L m) y (pb j) with hW
    have hlt := hLow.lt j (Nat.lt_succ_self j)
    have hWU : W ⊆ U := TV_mono hlt.le
    have hpb1 : 1 ≤ pb (j + 1) := by omega
    have helU : Elementary ends s c U :=
      hA j c α₀ γ δ L w m y f pb Γ (pb (j + 1)) hmM hB hLow.isHier hF
    have hwU : w m ∈ U := by
      rw [← (hF hpb1).1]; exact mem_TV_self le_rfl hpb1
    by_cases hcl : Closed ends s c U
    · -- `U` is the closure
      have h1 : clo ends s c (insert (w m) (L m)) ⊆ U :=
        clo_subset_of_closed hcl (insert_subset hwU (base_subset_TV _))
      exact fun x hx z hz => helU x (h1 hx) z (h1 hz)
    -- a boundary edge with a missing colour
    unfold Closed at hcl
    push Not at hcl
    obtain ⟨g, hg, hbd, v, hv, hmv⟩ := hcl
    obtain ⟨dk, hdk, hcg⟩ := hLow.closed j (Nat.lt_succ_self j) g hg hbd ⟨v, hv, hmv⟩
    have hlvl := hLow.lvl j (Nat.lt_succ_self j)
    -- the previous level is elementary
    have helW : Elementary ends s c W := by
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · have : W = L m := by rw [hW, hj0, hLow.zero, TV_zero]
        rw [this]; exact helB
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have hLowj := hLow.mono (Nat.le_succ (j' + 1))
        exact hA j' c α₀ γ δ L w m y f pb Γ (pb (j' + 1)) hmM hB hLowj.isHier
          (fun h1 => hF hpb1)
    -- parity: at least two new vertices
    obtain ⟨z₀, hz₀, hz₀α⟩ := hB.exαL
    have hz₀W : z₀ ∈ W := base_subset_TV _ hz₀
    have hoddU : Odd U.card := odd_card_of_colClosed G.hloop hB.proper helU (hWU hz₀W) hz₀α
      (hLow.closed_α₀ hB.closed hB.exαL (le_refl (j + 1)))
    have hoddW : Odd W.card := odd_card_of_colClosed G.hloop hB.proper helW hz₀W hz₀α
      (hLow.closed_α₀ hB.closed hB.exαL (Nat.le_succ j))
    have hnewU : y (pb (j + 1)) ∈ U := mem_TV_self hpb1 le_rfl
    have hnewW : y (pb (j + 1)) ∉ W := fun h =>
      hlvl.new (pb (j + 1)) hlt le_rfl (TV_mono (by omega) h)
    have hss : W ⊂ U := ⟨hWU, fun h => hnewW (h hnewU)⟩
    have hcardlt := card_lt_card hss
    have hsd : 1 < (U \ W).card := by
      have h1 := card_sdiff_add_card_eq_card hWU
      obtain ⟨a', ha'⟩ := hoddU
      obtain ⟨b', hb'⟩ := hoddW
      omega
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hsd
    obtain ⟨haU, haW⟩ := mem_sdiff.mp ha
    obtain ⟨hbU, hbW⟩ := mem_sdiff.mp hb
    obtain ⟨xa, hxa⟩ := exists_misses G.hdeg s c a
    obtain ⟨xb, hxb⟩ := exists_misses G.hdeg s c b
    have hxab : xa ≠ xb := fun h => helU a haU b hbU hab xa hxa (h ▸ hxb)
    -- a colour missing at a new vertex is missing nowhere in `W`
    have hnewcol : ∀ x, x = xa ∨ x = xb → (∃ u ∈ U, u ∉ W ∧ Misses ends s c u x) ∧
        ∀ u ∈ W, ¬ Misses ends s c u x := by
      rintro x (rfl | rfl)
      · exact ⟨⟨a, haU, haW, hxa⟩, fun u hu hm =>
          helU u (hWU hu) a haU (fun h => haW (h ▸ hu)) _ hm hxa⟩
      · exact ⟨⟨b, hbU, hbW, hxb⟩, fun u hu hm =>
          helU u (hWU hu) b hbU (fun h => hbW (h ▸ hu)) _ hm hxb⟩
    -- the new reserved sets
    set N₂ : Finset (Fin k) := {xa, xb} with hN₂
    have hN₂mem : ∀ x ∈ N₂, x = xa ∨ x = xb := fun x hx => by
      rw [hN₂, mem_insert, mem_singleton] at hx; exact hx
    set Γ' : ℕ → Fin k → Finset (Fin k) :=
      fun i d => if i = j + 1 then (if d = dk then N₂ else Γ j d) else Γ i d with hΓ'
    have hΓ'lt : ∀ i < j + 1, Γ' i = Γ i := fun i hi => by
      funext d; exact if_neg (by omega)
    have hΓ'dk : Γ' (j + 1) dk = N₂ := (if_pos rfl).trans (if_pos rfl)
    have hΓ'ne : ∀ d, d ≠ dk → Γ' (j + 1) d = Γ j d := fun d hd =>
      (if_pos rfl).trans (if_neg hd)
    have hgsubW : ∀ d, Dang ends s c Dn U d → ∀ x ∈ Γ j d,
        x ≠ α₀ ∧ x ≠ γ ∧ ∃ u ∈ W, Misses ends s c u x :=
      fun d hd x hx => hlvl.gsub d (hd.mono hWU) x hx
    obtain ⟨zγ, hzγ, hzγm⟩ := hB.exγL
    have hzγW : zγ ∈ W := base_subset_TV _ hzγ
    -- the empty level at `U` with the new sets
    have hempty : IsLvl ends s c α₀ γ Dn (L m) y f (pb (j + 1)) (pb (j + 1)) (Γ' (j + 1)) := by
      refine ⟨le_rfl, ?_, ?_, ?_, fun i h1 h2 => absurd h2 (by omega),
        fun i h1 h2 => absurd h2 (by omega), fun i h1 h2 => absurd h2 (by omega),
        fun i h1 h2 => absurd h2 (by omega), fun i h1 h2 => absurd h2 (by omega)⟩
      · intro d hd x hx
        by_cases hddk : d = dk
        · rw [hddk, hΓ'dk] at hx
          obtain ⟨⟨u, huU, huW, hum⟩, hnoW⟩ := hnewcol x (hN₂mem x hx)
          exact ⟨fun h => hnoW z₀ hz₀W (h ▸ hz₀α), fun h => hnoW zγ hzγW (h ▸ hzγm),
            u, huU, hum⟩
        · rw [hΓ'ne d hddk] at hx
          obtain ⟨h1, h2, u, hu, hum⟩ := hgsubW d hd x hx
          exact ⟨h1, h2, u, hWU hu, hum⟩
      · intro d hd
        by_cases hddk : d = dk
        · rw [hddk, hΓ'dk, hN₂]; exact card_pair hxab
        · rw [hΓ'ne d hddk]; exact hlvl.gcard d (hd.mono hWU)
      · intro d d' hd hd' hne
        have hmix : ∀ d'', Dang ends s c Dn U d'' → Disjoint N₂ (Γ j d'') := by
          intro d'' hd''
          refine Finset.disjoint_left.mpr fun x hx hx' => ?_
          obtain ⟨-, -, u, hu, hum⟩ := hgsubW d'' hd'' x hx'
          exact (hnewcol x (hN₂mem x hx)).2 u hu hum
        by_cases hddk : d = dk <;> by_cases hd'dk : d' = dk
        · exact absurd (hddk.trans hd'dk.symm) hne
        · rw [hddk, hΓ'dk, hΓ'ne d' hd'dk]; exact hmix d' hd'
        · rw [hd'dk, hΓ'dk, hΓ'ne d hddk]; exact (hmix d hd).symm
        · rw [hΓ'ne d hddk, hΓ'ne d' hd'dk]
          exact hlvl.gdisj d d' (hd.mono hWU) (hd'.mono hWU) hne
    -- the colour of `g` is not reserved by the new sets
    have hcgnot : ∀ d, Dang ends s c Dn U d → c g ∉ Γ' (j + 1) d := by
      intro d hd hx
      by_cases hddk : d = dk
      · rw [hddk, hΓ'dk] at hx
        obtain ⟨-, -, u, hu, hum⟩ := hgsubW dk hdk (c g) hcg
        exact (hnewcol _ (hN₂mem _ hx)).2 u hu hum
      · rw [hΓ'ne d hddk] at hx
        exact Finset.disjoint_left.mp
          (hlvl.gdisj d dk (hd.mono hWU) (hdk.mono hWU) hddk) hx hcg
    -- the end of `g` outside `U`
    obtain ⟨v', u, hv', hu, hJ⟩ : ∃ v' u, v' ∉ U ∧ u ∈ U ∧ Joins ends g v' u := by
      unfold IsBoundary at hbd
      rcases hbd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨_, _, h2, h1, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨_, _, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
    have hext := hempty.extend hg hv' hu hJ (fun _ => ⟨v, hv, hmv⟩)
      (fun d hd hG => absurd hG (hcgnot d hd))
    obtain ⟨y', f', P', hP', hagree, hlvl', hcl'⟩ :=
      IsLvl.exists_gclosed (Fintype.card V) _ _ (pb (j + 1) + 1) (by omega) (Nat.sub_le _ _)
        hext
    have hy'y : ∀ i ≤ pb (j + 1), y' i = y i := fun i hi =>
      (hagree i (by omega)).1.trans (if_neg (by omega))
    have hf'f : ∀ i ≤ pb (j + 1), f' i = f i := fun i hi =>
      (hagree i (by omega)).2.trans (if_neg (by omega))
    have hy'new : y' (pb (j + 1) + 1) = v' := (hagree (pb (j + 1) + 1) le_rfl).1.trans (if_pos rfl)
    have hTV' : ∀ i ≤ pb (j + 1), TV (L m) y' i = TV (L m) y i := fun i hi =>
      TV_congr fun l _ h2 => hy'y l (by omega)
    -- the new hierarchy
    have hLow' : IsLow ends s c α₀ γ Dn (L m) y' f' pb Γ' (j + 1) :=
      (hLow.congr_Γ hΓ'lt).congr_seq (fun i _ h2 => hy'y i h2) (fun i _ h2 => hf'f i h2)
    have hfresh : ∀ j', j' + 1 = j + 1 → Fresh ends s c Dn (Γ' j') (Γ' (j' + 1))
        (TV (L m) y' (pb j')) (TV (L m) y' (pb (j' + 1))) := by
      intro j' hj'
      obtain rfl : j = j' := by omega
      rw [hTV' (pb j) hlt.le, hTV' (pb (j + 1)) le_rfl, hΓ'lt j (Nat.lt_succ_self j)]
      rintro x ⟨d, hd, hx⟩
      by_cases hddk : d = dk
      · rw [hddk, hΓ'dk] at hx
        exact Or.inr (hnewcol x (hN₂mem x hx)).1
      · rw [hΓ'ne d hddk] at hx
        exact Or.inl ⟨d, hd.mono hWU, hx⟩
    have hHier' : IsHier ends s c α₀ γ Dn (L m) y' f' pb Γ' (j + 1) P' :=
      ⟨hLow', hlvl', hfresh⟩
    have hLow'' := hHier'.isLow_update (by omega) hcl'
    have hF' : FirstE c (δ n) (w m) y' f'
        ((fun i => if i = j + 1 + 1 then P' else pb i) (j + 1 + 1)) := fun _ => by
      obtain ⟨h1, h2⟩ := hF hpb1
      exact ⟨(hy'y 1 hpb1).trans h1, by rw [hf'f 1 hpb1]; exact h2⟩
    refine ih y' f' _ Γ' (j + 1) hLow'' hF' ?_
    -- the tree grew
    have hP'eq : (if j + 1 + 1 = j + 1 + 1 then P' else pb (j + 1 + 1)) = P' := if_pos rfl
    rw [hP'eq]
    have h1 : TV (L m) y' (pb (j + 1) + 1) ⊆ TV (L m) y' P' := TV_mono hP'
    have h2 : (TV (L m) y' (pb (j + 1) + 1)).card = U.card + 1 := by
      rw [TV_succ, hTV' (pb (j + 1)) le_rfl, hy'new, card_insert_of_notMem hv']
    have h3 := card_le_card h1
    have h4 := card_le_univ (TV (L m) y' P')
    omega

set_option maxHeartbeats 2000000 in
/-- **Jing's Statement B**: if all hierarchies over the base colouring are elementary, the next
level `clo (insert (w m) (L m))` is elementary. -/
theorem stmtB (G : GSCtx ends s e k n) {M : ℕ} (hA : ∀ q, StmtA ends s e k n M q)
    (hmM : m ≤ M) (hB : Base ends s c e α₀ γ δ n L w m)
    (helB : Elementary ends s c (L m)) :
    Elementary ends s c (clo ends s c (insert (w m) (L m))) := by
  set Dn := (range (n + 1)).image δ with hDn
  -- the reserved sets of the first level
  have hDcard : Dn.card ≤ n + 1 := by
    have := card_image_le (s := range (n + 1)) (f := δ)
    rwa [card_range] at this
  have hpool : 2 * Dn.card ≤ (((missSet ends s c (L m)).erase α₀).erase γ).card := by
    have h1 := hB.card_missSet G
    have h2 := pred_card_le_card_erase (s := missSet ends s c (L m)) (a := α₀)
    have h3 := pred_card_le_card_erase (s := (missSet ends s c (L m)).erase α₀) (a := γ)
    omega
  obtain ⟨G₀, hG1, hG2⟩ := exists_disjoint_pairs Dn _ hpool
  have hG₀ : ∀ d ∈ Dn, ∀ x ∈ G₀ d, x ≠ α₀ ∧ x ≠ γ ∧ ∃ v ∈ L m, Misses ends s c v x := by
    intro d hd x hx
    have h1 := (hG1 d hd).1 hx
    obtain ⟨h2, h3⟩ := mem_erase.mp h1
    obtain ⟨h4, h5⟩ := mem_erase.mp h3
    exact ⟨h4, h2, mem_missSet.mp h5⟩
  obtain ⟨g, hg, u, hu, hJ, hcg⟩ := hB.first_edge
  -- the empty level over `L m`
  have hempty : IsLvl ends s c α₀ γ Dn (L m) (fun _ => w m) (fun _ => g) 0 0 G₀ := by
    refine ⟨le_rfl, ?_, ?_, ?_, fun i h1 h2 => absurd h2 (by omega),
      fun i h1 h2 => absurd h2 (by omega), fun i h1 h2 => absurd h2 (by omega),
      fun i h1 h2 => absurd h2 (by omega), fun i h1 h2 => absurd h2 (by omega)⟩
    · intro d hd x hx
      obtain ⟨h1, h2, v, hv, hm⟩ := hG₀ d hd.1 x hx
      exact ⟨h1, h2, v, base_subset_TV _ hv, hm⟩
    · exact fun d hd => (hG1 d hd.1).2
    · exact fun d d' hd hd' hne => hG2 d hd.1 d' hd'.1 hne
  have hext := hempty.extend hg (v := w m) (u := u)
    (by rw [TV_zero]; exact hB.w_notMem) (by rw [TV_zero]; exact hu) hJ
    (fun h => absurd h (by omega))
    (fun d hd hG => by
      exfalso
      rw [hcg] at hG
      obtain ⟨-, -, v, hv, hm⟩ := hG₀ d hd.1 _ hG
      exact hB.delta_not_missing v hv hm)
  obtain ⟨y, f, P, hP, hagree, hlvl, hcl⟩ :=
    IsLvl.exists_gclosed (Fintype.card V) _ _ (0 + 1) (by omega) (Nat.sub_le _ _) hext
  have hy1 : y 1 = w m := (hagree 1 (by omega)).1.trans (if_pos rfl)
  have hf1 : f 1 = g := (hagree 1 (by omega)).2.trans (if_pos rfl)
  have hLow0 : IsLow ends s c α₀ γ Dn (L m) y f (fun _ => 0) (fun _ => G₀) 0 :=
    ⟨rfl, fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega),
      fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
  have hHier : IsHier ends s c α₀ γ Dn (L m) y f (fun _ => 0) (fun _ => G₀) 0 P :=
    ⟨hLow0, hlvl, fun j hj => absurd hj (by omega)⟩
  have hLow1 := hHier.isLow_update (by omega) hcl
  exact stmtB_aux G hA hmM hB helB (Fintype.card V) y f _ (fun _ => G₀) 0 hLow1
    (fun _ => ⟨hy1, by rw [hf1]; exact hcg⟩) (Nat.sub_le _ _)

end GoldbergSeymour

-- Source module GoldbergSeymour.HierFinal
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# No bad stage (Jing's Theorem 3.2 (A1))

* `levelsElem`: if stages `1, …, n` are elementary (`NoBad n`), all levels over stage `n` are
  elementary. Induction on the level index `M`: the base level is the stage; for the next level
  over a nondegenerate tower take a base colouring (a reserved colour `γ ≠ α₀` missing at the
  first end of `e`), then Statement I for `U_0` (`stmtI_zero`), Statements A and I for all `q`
  (`stmtA_of_prev`, `stmtI_succ`), and Statement B (`stmtB`); degenerate towers reduce to a
  shorter tower (`levels_elem_of_degenerate`).
* `noBad_all`: every stage is elementary.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι}

/-- **All levels over stage `n` are elementary**, if stages `1, …, n` are. -/
theorem levelsElem (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ} (hNB : NoBad ends s e k n) :
    LevelsElem ends s e k n := by
  have G : GSCtx ends s e k n := ⟨hloop, hdeg, hno, he, hNB⟩
  have key : ∀ M, ∀ (c : ι → Fin k) (α₀ : Fin k) (δ : ℕ → Fin k), ProperOn ends s c →
      Adm ends s e c α₀ (n + 1) → ∀ L w m, m ≤ M → IsLevels ends s c e α₀ δ n L w m →
      Elementary ends s c (L m) := by
    intro M
    induction M with
    | zero =>
      intro c α₀ δ hc hadm L w m hm hL
      obtain rfl : m = 0 := by omega
      rw [hL.1]
      exact elementary_stage hloop hdeg hno he hNB hc hadm.lower le_rfl
    | succ M ih =>
      intro c α₀ δ hc hadm L w m hm hL
      rcases Nat.lt_or_ge m (M + 1) with hm' | hm'
      · exact ih c α₀ δ hc hadm L w m (by omega) hL
      obtain rfl : m = M + 1 := by omega
      obtain ⟨hα, h7⟩ := hadm.resolve_left (by omega)
      have hLM : IsLevels ends s c e α₀ δ n L w M := ⟨hL.1, fun i hi => hL.2 i (by omega)⟩
      obtain ⟨hear, hLeq⟩ := hL.2 M (by omega)
      by_cases hnd : Nondeg ends s c e α₀ δ n
      · obtain ⟨γ, hγ, hγne⟩ := exists_misses_ne hdeg he c (x := (ends e).1) (Or.inl rfl) α₀
        have hB : Base ends s c e α₀ γ δ n L w M := ⟨hc, hα, h7, hLM, hear, hγ, hγne, hnd⟩
        have hBE : BaseElem ends s e k n M := fun c' α₀' γ' δ' L' w' m' hm'' hB' =>
          ih c' α₀' δ' hB'.proper (Adm.of_pos hB'.miss hB'.seven) L' w' m' hm'' hB'.lev
        have hI0 : StmtI ends s e k n M 0 := stmtI_zero G ih
        have hall : ∀ q, (∀ j ≤ q, StmtI ends s e k n M j) ∧
            (∀ q' < q, StmtA ends s e k n M q') := by
          intro q
          induction q with
          | zero =>
            exact ⟨fun j hj => by obtain rfl : j = 0 := by omega
                                  exact hI0,
              fun q' hq' => absurd hq' (Nat.not_lt_zero _)⟩
          | succ q ihq =>
            obtain ⟨hIq, hAq⟩ := ihq
            have hA := stmtA_of_prev G hIq hAq hBE
            refine ⟨fun j hj => ?_, fun q' hq' => ?_⟩
            · rcases Nat.lt_or_ge j (q + 1) with h | h
              · exact hIq j (by omega)
              · obtain rfl : j = q + 1 := by omega
                exact stmtI_succ G (hIq q le_rfl) hA
            · rcases Nat.lt_or_ge q' q with h | h
              · exact hAq q' h
              · obtain rfl : q' = q := by omega
                exact hA
        have hA : ∀ q, StmtA ends s e k n M q := fun q => (hall (q + 1)).2 q (by omega)
        rw [hLeq]
        exact stmtB G hA le_rfl hB (ih c α₀ δ hc hadm L w M le_rfl hLM)
      · unfold Nondeg at hnd
        push Not at hnd
        obtain ⟨i, hi, heq⟩ := hnd
        obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
        exact levels_elem_of_degenerate hNB hc hα h7 (by omega : i ≤ N) heq hL
  intro c α₀ δ hc hα h7 L w m hL
  exact key m c α₀ δ hc (Adm.of_pos hα h7) L w m le_rfl hL

/-- **No bad stage at all** (Jing's Theorem 3.2 (A1) for the Tashkinov series). -/
theorem noBad_all (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) : ∀ n, NoBad ends s e k n := by
  intro n
  induction n with
  | zero => exact fun c α₀ δ hc j h1 hj => absurd hj (by omega)
  | succ n ih => exact noBad_succ_of_levels ih (levelsElem hloop hdeg hno he ih)

end GoldbergSeymour

-- Source module GoldbergSeymour.GSMain
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The Goldberg–Seymour theorem

* `stage_grows`: a stage that is not strongly closed grows for a suitable connecting colour
  (two boundary edges of one colour `β`: by exit uniquenes at most one of them starts an exit
  path, the other one starts an `α₀`/`β`-path back to the stage, whose inner vertices are new).
* `exists_stronglyClosed_stage`: some stage of some tower is strongly closed.
* `colourable`: under `k ≥ Δ + 1` and `ρ ≤ k`, every edge set has a proper `k`-colouring
  (induction on the edges; for a non-extendable colouring take a Tashkinov tree with at least
  seven vertices, then a strongly closed stage, elementary by `noBad_all`, contradicting the
  density lemma).
* `goldberg_seymour_main`, `goldberg_seymour_lower`: the two statements of the challenge.
-/


namespace GoldbergSeymour

open ShannonColouring Finset Classical

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ : Fin k}

omit [Fintype ι] in
theorem IsBoundary.exists_inner {X : Finset V} {i : ι} (h : IsBoundary ends X i) :
    ∃ a ∈ X, Incident ends i a := by
  rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact ⟨_, h1, Or.inl rfl⟩
  · exact ⟨_, h2, Or.inr rfl⟩

/-- **A stage that is not strongly closed grows.** -/
theorem stage_grows (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) (hc : ProperOn ends s c) (hα : MissEnd ends s c e α₀)
    (h7 : 7 ≤ (clo ends s c (endsSet ends e)).card) (δ : ℕ → Fin k) (n : ℕ)
    (hsc : ¬ StronglyClosed ends s c (stage ends s c e α₀ δ n)) :
    ∃ β, ∃ v, v ∉ stage ends s c e α₀ δ n ∧ v ∈ plus ends s c α₀ β (stage ends s c e α₀ δ n) := by
  set X := stage ends s c e α₀ δ n with hX
  have hNB := noBad_all hloop hdeg hno he
  have hcl : Closed ends s c X := stage_closed n
  have hEU : ExitUniq ends s e k n := exitUniq_of_noBad hloop hdeg hno he n (hNB n)
  obtain ⟨z, hz, hzα⟩ := hα.exists_mem (α₀ := α₀) (δ := δ) n
  have hαX : ∀ i ∈ s, IsBoundary ends X i → c i ≠ α₀ := fun i hi hb h =>
    hcl i hi hb z hz (h ▸ hzα)
  -- two boundary edges of one colour
  obtain ⟨β, hβ⟩ : ∃ β, 1 < (s.filter fun i => IsBoundary ends X i ∧ c i = β).card := by
    by_contra h
    push Not at h
    exact hsc ⟨hcl, h⟩
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hβ
  simp only [mem_filter] at hi₁ hi₂
  obtain ⟨hi₁s, hb₁, hc₁⟩ := hi₁
  obtain ⟨hi₂s, hb₂, hc₂⟩ := hi₂
  have hαβ : α₀ ≠ β := fun h => hαX i₁ hi₁s hb₁ (hc₁.trans h.symm)
  -- each of them starts an exit or a return path
  have step : ∀ i, i ∈ s → IsBoundary ends X i → c i = β →
      (∃ v, v ∉ X ∧ v ∈ plus ends s c α₀ β X) ∨
      ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), IsExit ends s c α₀ β X x g m ∧ g 1 = i := by
    intro i his hb hci
    obtain ⟨a, ha, hia⟩ := hb.exists_inner
    obtain ⟨x, g, m, hP, hm1, hx0, hg1, hret | hE⟩ :=
      exit_or_return hc hloop hαβ hαX ha his hb hia hci
    · left
      obtain ⟨hxm, hint⟩ := hret
      have hm2 : 2 ≤ m := by
        by_contra hlt
        obtain rfl : m = 1 := by omega
        have hJ := hP.joins 1 le_rfl le_rfl
        rw [hg1] at hJ
        simp only [Nat.sub_self] at hJ
        rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact h2 (e2 ▸ hx0 ▸ ha)
        · exact h2 (e2 ▸ hxm)
        · exact h1 (e1 ▸ hxm)
        · exact h1 (e1 ▸ hx0 ▸ ha)
      refine ⟨x 1, hint 1 (by omega) (by omega), mem_plus.mpr (Or.inr ?_)⟩
      exact ⟨x, g, m, hP, hx0 ▸ ha, hxm, hint, 1, by omega, by omega, rfl⟩
    · exact Or.inr ⟨x, g, m, hE, hg1⟩
  rcases step i₁ hi₁s hb₁ hc₁ with h | ⟨x₁, g₁, m₁, hE₁, hg₁⟩
  · obtain ⟨v, hv1, hv2⟩ := h
    exact ⟨β, v, hv1, hv2⟩
  rcases step i₂ hi₂s hb₂ hc₂ with h | ⟨x₂, g₂, m₂, hE₂, hg₂⟩
  · obtain ⟨v, hv1, hv2⟩ := h
    exact ⟨β, v, hv1, hv2⟩
  exfalso
  have hend := hEU c α₀ δ hc (Adm.of_pos hα h7) α₀ β ⟨z, hz, hzα⟩ x₁ x₂ g₁ g₂ m₁ m₂ hE₁ hE₂
  obtain ⟨-, hall⟩ := hE₁.eq_of_eq_end hc hE₂ hend
  exact hne (hg₁.symm.trans (((hall 1 hE₁.one_le).2 le_rfl).trans hg₂))

/-- **Some stage is strongly closed**, if non-strongly-closed stages grow. -/
theorem exists_stronglyClosed_stage
    (hgrow : ∀ (δ : ℕ → Fin k) (n : ℕ), ¬ StronglyClosed ends s c (stage ends s c e α₀ δ n) →
      ∃ β, ∃ v, v ∉ stage ends s c e α₀ δ n ∧ v ∈ plus ends s c α₀ β (stage ends s c e α₀ δ n)) :
    ∃ (δ : ℕ → Fin k) (n : ℕ), StronglyClosed ends s c (stage ends s c e α₀ δ n) := by
  by_contra hno
  push Not at hno
  have big : ∀ N, ∃ δ : ℕ → Fin k, N ≤ (stage ends s c e α₀ δ N).card := by
    intro N
    induction N with
    | zero => exact ⟨fun _ => α₀, Nat.zero_le _⟩
    | succ N ih =>
      obtain ⟨δ, hδ⟩ := ih
      obtain ⟨β, v, hv1, hv2⟩ := hgrow δ N (hno δ N)
      refine ⟨Function.update δ N β, ?_⟩
      have hst : stage ends s c e α₀ (Function.update δ N β) N = stage ends s c e α₀ δ N :=
        stage_congr_delta N (fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) β δ)
      have hsub : insert v (stage ends s c e α₀ δ N) ⊆
          stage ends s c e α₀ (Function.update δ N β) (N + 1) := by
        rw [stage_succ, hst, Function.update_self]
        refine (insert_subset hv2 ?_).trans (subset_clo _)
        intro u hu
        exact mem_plus.mpr (Or.inl hu)
      have := card_le_card hsub
      rw [card_insert_of_notMem hv1] at this
      omega
  obtain ⟨δ, hδ⟩ := big (Fintype.card V + 1)
  have := card_le_univ (stage ends s c e α₀ δ (Fintype.card V + 1))
  omega

/-- **Every edge set has a proper `k`-colouring**, under `k ≥ Δ + 1` and `ρ ≤ k`. -/
theorem colourable (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hρ : DensityLe ends k) : ∀ s : Finset ι, ∃ c : ι → Fin k, ProperOn ends s c := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    by_cases hk : 0 < k
    · exact ⟨fun _ => ⟨0, hk⟩, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    · have : IsEmpty ι := ⟨fun i => by have := hdeg (ends i).1; omega⟩
      exact ⟨fun i => isEmptyElim i, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert e s₀ he ih =>
    obtain ⟨c₀, hc₀⟩ := ih
    by_contra hno'
    have hno : NoExt ends s₀ e k := hno'
    obtain ⟨e', he', c', hc', y, f, p, hT, hp⟩ := exists_tt_ge_six hloop hdeg hρ hno he hc₀
    have he's : e' ∉ (insert e s₀).erase e' := Finset.notMem_erase e' _
    have hno₁ : NoExt ends ((insert e s₀).erase e') e' k := noExt_erase hno he'
    have h7 : 7 ≤ (clo ends ((insert e s₀).erase e') c' (endsSet ends e')).card := by
      have hsub : vertsOf y p ⊆ clo ends ((insert e s₀).erase e') c' (endsSet ends e') := by
        intro v hv
        obtain ⟨a, ha, rfl⟩ := mem_vertsOf.mp hv
        exact hT.mem_clo a ha
      have := card_le_card hsub
      rw [hT.card_vertsOf] at this
      omega
    obtain ⟨α₀, hα₀⟩ := exists_misses hdeg ((insert e s₀).erase e') c' (ends e').1
    have hα : MissEnd ends ((insert e s₀).erase e') c' e' α₀ := Or.inl hα₀
    have hNB := noBad_all hloop hdeg hno₁ he's
    obtain ⟨δ, n, hsc⟩ := exists_stronglyClosed_stage (α₀ := α₀)
      (stage_grows hloop hdeg hno₁ he's hc' hα h7)
    have hel := elementary_stage hloop hdeg hno₁ he's (hNB n) hc' (Adm.of_pos hα h7) le_rfl
      (δ := δ)
    have hends := endsSet_subset_stage (ends := ends) (s := (insert e s₀).erase e') (c := c')
      (e := e') (α₀ := α₀) (δ := δ) n
    exact not_elementary_stronglyClosed hloop hρ hc' he's
      ⟨hends (by simp [endsSet]), hends (by simp [endsSet])⟩ hα₀ hel hsc

end GoldbergSeymour

-- Source module GoldbergSeymourSolution
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Proofs of the statements in `GoldbergSeymourChallenge.lean`

The upper bound is `GoldbergSeymour.colourable` (Jing's proof via Tashkinov series and good
hierarchies) applied to the whole edge set; the lower bound is `GoldbergSeymour.lower_bound`
(colour classes are matchings).
-/


namespace GoldbergSeymour

/-- **The Goldberg–Seymour theorem.** If `k ≥ Δ(G) + 1` and `k ≥ ρ(G)`, then the loopless
multigraph has a proper edge colouring with `k` colours. -/
theorem goldberg_seymour {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (ends : ι → V × V) (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (k : ℕ)
    (hΔ : ∀ v, (Finset.univ.filter fun i => (ends i).1 = v ∨ (ends i).2 = v).card + 1 ≤ k)
    (hρ : ∀ U : Finset V, Odd U.card → 3 ≤ U.card →
      2 * (Finset.univ.filter fun i => (ends i).1 ∈ U ∧ (ends i).2 ∈ U).card ≤
        k * (U.card - 1)) :
    ∃ c : ι → Fin k, ∀ i j, i ≠ j →
      (∃ v, ((ends i).1 = v ∨ (ends i).2 = v) ∧ ((ends j).1 = v ∨ (ends j).2 = v)) →
      c i ≠ c j := by
  obtain ⟨c, hc⟩ := colourable (ends := ends) hloop hΔ hρ Finset.univ
  exact ⟨c, fun i j hij h => hc i (Finset.mem_univ _) j (Finset.mem_univ _) hij h⟩

/-- **The lower bound.** A proper edge colouring with `k` colours of a loopless multigraph forces
`k ≥ Δ(G)` and `k ≥ ρ(G)`. -/
theorem goldberg_seymour_lower_bound {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (ends : ι → V × V) (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (k : ℕ) (c : ι → Fin k)
    (hc : ∀ i j, i ≠ j →
      (∃ v, ((ends i).1 = v ∨ (ends i).2 = v) ∧ ((ends j).1 = v ∨ (ends j).2 = v)) →
      c i ≠ c j) :
    (∀ v, (Finset.univ.filter fun i => (ends i).1 = v ∨ (ends i).2 = v).card ≤ k) ∧
    ∀ U : Finset V, Odd U.card → 3 ≤ U.card →
      2 * (Finset.univ.filter fun i => (ends i).1 ∈ U ∧ (ends i).2 ∈ U).card ≤
        k * (U.card - 1) :=
  ⟨(lower_bound hloop hc).1, (lower_bound hloop hc).2⟩

end GoldbergSeymour
