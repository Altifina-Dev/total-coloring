import MultiTotalNext.ProtectExchange

/-! Replace lost incidences at high vertices. The supply r includes one
extra option per demand unit. This covers the rounding to integer block
sizes while keeping the marginal bound q/r. -/

namespace MultiTotal.Protect

open Finset Blocks
open scoped Classical
noncomputable section

private theorem pool_size {a : ℝ} (pos : 0 < a) {k n : ℕ} (size : a + k ≤ (n:ℝ)) :
    ∃ m : ℕ, k*m ≤ n ∧ (0 < k → 0 < m ∧ 1/(m:ℝ) ≤ k/a) := by
  by_cases z : k = 0
  · exact ⟨0,by simp,by omega⟩
  have kp : (0:ℝ) < k := by positivity
  let m := ⌈a/k⌉₊
  have lo : a/k ≤ (m:ℝ) := Nat.le_ceil _
  have hi : (m:ℝ) < a/k + 1 := Nat.ceil_lt_add_one (by positivity)
  have mp := (div_pos pos kp).trans_le lo
  refine ⟨m,?_,fun _ => ⟨by exact_mod_cast mp,?_⟩⟩
  · have h : (k:ℝ)*m ≤ n := by
      nlinarith only [mul_lt_mul_of_pos_right hi kp,div_mul_cancel₀ a kp.ne',size]
    exact_mod_cast h
  · exact (div_le_div_iff₀ mp pos).mpr (by nlinarith only [(div_le_iff₀ kp).mp lo])

variable {I E : Type}

private theorem groups (S : Finset E) (k m : ℕ) (fits : k*m ≤ S.card) :
    ∃ B : Fin k → Finset E, (∀ i, B i ⊆ S ∧ (B i).card = m) ∧
      ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
  have h : Fintype.card (Fin (k) × Fin m) ≤ Fintype.card ↥(S) := by
    simpa using fits
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let f (i : Fin (k)) : Fin m ↪ E :=
    ⟨fun j => (e (i,j)).val, fun _ _ he => congrArg Prod.snd (e.injective (Subtype.ext he))⟩
  refine ⟨fun i => univ.map (f i),?_,?_⟩
  · intro i
    refine ⟨?_,by simp⟩
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    exact (e (i,j)).property
  · intro i j ne
    refine disjoint_left.mpr fun x hx hy => ne ?_
    obtain ⟨u,_,rfl⟩ := mem_map.mp hx
    obtain ⟨l,_,eq⟩ := mem_map.mp hy
    exact congrArg Prod.fst (e.injective (Subtype.ext (show (e (i,u)).val = (e (j,l)).val from eq.symm)))


theorem replacement_pools (S : I → Finset E) (q : I → ℕ) {b : ℝ} (pos : 0 < b)
    (size : ∀ i, b + q i ≤ ((S i).card:ℝ)) :
    ∃ B : Blocks S q 1, ∀ z, 1/((B.pool z).card:ℝ) ≤ q z.1/b := by
  choose m cap fee using fun i => pool_size pos (size i)
  choose U spec sep using fun i => groups (S i) (q i) (m i) (cap i)
  have p (z : Slot q) : 0 < q z.1 := Nat.zero_lt_of_lt z.2.isLt
  have ne (z : Slot q) : 0 < (U z.1 z.2).card := by
    rw [(spec z.1 z.2).2]
    exact (fee z.1 (p z)).1
  let B : Blocks S q 1 := {
    pool := fun z => U z.1 z.2
    ne := fun z => card_pos.mp (ne z)
    fee := fun z => (div_le_one (by exact_mod_cast ne z : (0:ℝ) < (U z.1 z.2).card)).mpr
      (by exact_mod_cast ne z)
    sub := fun z => (spec z.1 z.2).1
    sep := sep }
  refine ⟨B,fun z => ?_⟩
  change 1/((U z.1 z.2).card:ℝ) ≤ _
  rw [(spec z.1 z.2).2]
  exact (fee z.1 (p z)).2

theorem replace (p : ℕ) (C : ℝ) (cp : 1 ≤ C) (M : ℝ) (mp : 12 ≤ M) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, ∀ {I E J : Type} [Fintype I] [Fintype E] [DecidableEq J]
        (S : I → Finset E) (q : I → ℕ) (b : ℝ), 0 < b →
        (∀ i, b + q i ≤ ((S i).card:ℝ)) → (∀ i, q i ≤ d) →
        ∀ (tests : Finset J) (touch : J → Finset I) (w : J → I → E → ℝ)
          (sing : J → Prop) (m : J → ℝ),
        (∀ j ∈ tests, (touch j).card ≤ d^p) →
        (∀ i, (tests.filter fun j => i ∈ touch j).card ≤ d^p) →
        (∀ j ∈ tests, ∀ i ∈ touch j, ∀ e, 0 ≤ w j i e ∧ w j i e ≤ 2) →
        (∀ j ∈ tests, (∑ i ∈ touch j, (q i:ℝ)/b * ∑ e ∈ S i, w j i e) ≤ m j) →
        (∀ j ∈ tests, m j ≤ if sing j then M*(Real.log d)^2 else C*d) →
        ∃ L : I → Finset E, (∀ i, L i ⊆ S i ∧ (L i).card = q i) ∧
          ∀ j ∈ tests, ∑ i ∈ touch j, ∑ e ∈ L i, w j i e ≤ m j + exchangeError M d (sing j) := by
  obtain ⟨D,go⟩ := exchange M mp (p+1) C cp
  refine ⟨max 1 D,?_⟩
  intro d hd I E J _ _ _ S q b pos size small tests touch w sing m count affected wt avg cap
  obtain ⟨dp,large⟩ := max_le_iff.mp hd
  obtain ⟨pools,fee⟩ := replacement_pools S q pos size
  have card (j : J) (h : j ∈ tests) : (slots q (touch j)).card ≤ d^(p+1) := by
    rw [slots,card_sigma,pow_succ]
    simp only [card_univ,Fintype.card_fin]
    calc
      _ ≤ ∑ _i ∈ touch j, d := sum_le_sum fun i _ => small i
      _ = (touch j).card * d := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (count j h)
  have read (z : Slot q) : (tests.filter fun j => z ∈ slots q (touch j)).card ≤ d^(p+1) := by
    apply le_trans _ (Nat.pow_le_pow_right dp (Nat.le_succ p))
    apply le_trans _ (affected z.1)
    exact card_le_card fun _ h => mem_filter.mpr
      ⟨(mem_filter.mp h).1,(mem_sigma.mp (mem_filter.mp h).2).1⟩
  obtain ⟨f,hit,bounds⟩ := go d large pools.law tests (fun j => slots q (touch j))
    (fun j z => w j z.1) sing m card read
    (fun j h _ hs => wt j h _ (mem_sigma.mp hs).1)
    (fun j h => (pools.weighted_cost (price := fun i => q i/b) fee (fun _ => by positivity) (touch j) (w j)
      (fun i hi e => (wt j h i hi e).1)).trans (avg j h)) cap
  refine ⟨chosen q f,pools.count hit,?_⟩
  intro j hj
  rw [pools.actual hit]
  exact bounds j hj

end
end MultiTotal.Protect
