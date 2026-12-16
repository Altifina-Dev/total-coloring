import MultiTotalNext.ProtectBlocks

/-! Simultaneous selection by the undersized cores in Lemma 7.6.
The tests may count both endpoints, with distinct real weights. -/

namespace MultiTotal.Protect

open Finset Blocks Graph
open scoped Classical
noncomputable section

theorem choose (p : ℕ) (C : ℝ) (cp : 1 ≤ C) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀,
      ∀ {V E I J : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq J]
        (G : Graph V E) (S : I → Finset V), (∀ v, G.deg v = d) → G.mu ≤ 2 →
        (∀ i, 49/100*(d:ℝ) ≤ (S i).card) →
        ∀ (tests : Finset J) (touch : J → Finset I) (w : J → I → E → ℝ)
          (sing : J → Prop) (m : J → ℝ),
        (∀ j ∈ tests, (touch j).card ≤ d^p) →
        (∀ i, (tests.filter fun j => i ∈ touch j).card ≤ d^p) →
        (∀ j ∈ tests, ∀ i ∈ touch j, ∀ e, 0 ≤ w j i e ∧ w j i e ≤ 2) →
        (∀ j ∈ tests, (3/(d:ℝ)) * (∑ i ∈ touch j, ∑ e ∈ G.boundary (S i), w j i e) ≤ m j) →
        (∀ j ∈ tests, m j ≤ if sing j then 6 else C*d) →
        ∃ L : I → Finset E, (∀ i, L i ⊆ G.boundary (S i) ∧ (L i).card = quota d (S i)) ∧
          ∀ j ∈ tests, ∑ i ∈ touch j, ∑ e ∈ L i, w j i e ≤ m j + error d (sing j) := by
  obtain ⟨D,go⟩ := simultaneous (p+1) C cp
  refine ⟨max 1 D,?_⟩
  intro d hd V E I J _ _ _ _ G S reg mult size tests touch w sing m count affected wt avg cap
  obtain ⟨dp,large⟩ := max_le_iff.mp hd
  have pos : (0:ℝ) < d := by exact_mod_cast dp
  let q (i : I) := quota d (S i)
  have nonempty (i : I) : 0 < (S i).card := by
    exact_mod_cast (show (0:ℝ) < (S i).card by linarith [size i])
  have small (i : I) : q i ≤ d := by
    have := nonempty i
    unfold q quota
    omega
  choose B spec sep using fun i => quota_blocks reg mult (S i)
  let pools : Blocks (fun i => G.boundary (S i)) q (3/(d:ℝ)) := {
    pool := fun z => B z.1 z.2
    ne := fun z => card_pos.mp (by rw [(spec z.1 z.2).2]; exact nonempty _)
    fee := by
      intro z
      rw [(spec z.1 z.2).2]
      exact (div_le_div_iff₀ (by exact_mod_cast nonempty z.1) pos).mpr (by linarith [size z.1])
    sub := fun z => (spec z.1 z.2).1
    sep := sep }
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
    (fun j h => (pools.cost (by positivity) (touch j) (w j)
      (fun i hi e => (wt j h i hi e).1)).trans (avg j h)) cap
  refine ⟨chosen q f,pools.count hit,?_⟩
  intro j hj
  rw [pools.actual hit]
  exact bounds j hj

end
end MultiTotal.Protect
