import TotalColoring.HostExtracted
import TotalColoring.ActualContacts
import TotalColoring.LargeAssembly

/-! Composition through the replacement host. Both the original
constraint graph and the regular host use the same exterior. -/

namespace TotalColoring

open Extraction Host LargeCore
open scoped Classical

structure Prepared {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (μ w L r ε : ℝ) (σ α : ℕ → ℝ) (K J : ℕ)
    (A P : Finset (Finset V)) (parts : Finset V → Finset (Finset V)) where
  data : Extracted G d μ w L r ε σ α K J A P parts
  contacts : Contacts G d w (exteriorSet G d μ A P parts) (tightFamily G d μ ε A P parts)
  q : ↥P → Finset V × Finset V
  good : ∀ W : P, FinalPair G d μ L r ε σ α J A P parts W.val (q W)
  f : PairFamily G d L (sides A q) (cores G d μ A P parts)
  exterior : ∀ x, f.family.exterior x ↔ x ∈ exteriorSet G d μ A P parts
  rows : f.family.Rows G L d
  realized : f.family.Realized G rows (r ^ 2)

theorem prepare {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d K J : ℕ} {μ w L r ε : ℝ} {σ α : ℕ → ℝ} {A P : Finset (Finset V)}
    {parts : Finset V → Finset (Finset V)}
    (data : Extracted G d μ w L r ε σ α K J A P parts)
    (ready : Ready L d) (reg : G.IsRegularOfDegree d) (scale : 160 * w ≤ μ)
    (small : 8 * ε ≤ μ) (cap : μ ≤ 1 / 10000) (fine : 2 * ε ≤ 100 * w) :
    Nonempty (Prepared G d μ w L r ε σ α K J A P parts) := by
  obtain ⟨q, good, f, exterior, rows, realized⟩ :=
    realize_extracted data ready reg scale small cap
  have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 10000) ready.large
  have contacts := data.contacts hd (by linarith only [small, cap]) reg (by linarith only [cap]) fine
  exact ⟨⟨data, contacts, q, good, f, exterior, rows, realized⟩⟩

theorem exists_prepared {μ w L ε : ℝ} {α : ℕ → ℝ} (hl : 1 ≤ L) (hw : 0 < w)
    (scale : 160 * w ≤ μ) (cap : μ ≤ 1 / 10000) (ep : 0 < ε) (small : 8 * ε ≤ μ)
    (fine : 2 * ε ≤ 100 * w) (positive : ∀ j, 3 ≤ j → 0 < α j) :
    ∃ (K J : ℕ) (σ : ℕ → ℝ) (r : ℝ) (D : ℕ), Scales L ε α σ K J r ∧
      ∀ (d : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        D ≤ d → G.IsRegularOfDegree d →
          ∃ A P parts, Nonempty (Prepared G d μ w L r ε σ α K J A P parts) := by
  obtain ⟨K, J, σ, r, s, get⟩ :=
    exists_extraction hl hw scale (by linarith only [cap]) ep small positive
  obtain ⟨D, ready⟩ := eventually_ready hl
  refine ⟨K, J, σ, r, D, s, ?_⟩
  intro d V _ G _ hd reg
  have large := ready d hd
  obtain ⟨A, P, parts, data⟩ :=
    get d V G (lt_of_lt_of_le (by decide : 0 < 10000) large.large) reg
  exact ⟨A, P, parts, prepare data large reg scale small cap fine⟩

/-- The outstanding construction now starts with the actual regular
replacement host, including the incident edge classes of its blocks. -/
def EarlyAndTight : Prop :=
  ∃ (a : CoreAllowances) (w L ε : ℝ) (α : ℕ → ℝ),
    0 < w ∧ 160 * w ≤ a.μ ∧ 100 ≤ L + 2 ∧ 0 < ε ∧ 8 * ε ≤ a.μ ∧
    a.μ ≤ 1 / 10000 ∧ 2 * ε ≤ 100 * w ∧ (∀ j, 3 ≤ j → 0 < α j) ∧
    ∀ (K J : ℕ) (σ : ℕ → ℝ) (r : ℝ), Scales L ε α σ K J r →
      ∃ D : ℕ, ∀ (d : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        D ≤ d → 2 * d + 1 < Fintype.card V → G.Connected → G.IsRegularOfDegree d →
        ∀ A P parts, Prepared G d a.μ w L r ε σ α K J A P parts →
          Nonempty (BeforeLarge G d a w L J A)

theorem bound_of_prepared (h : EarlyAndTight) : LargeDegreeBound := by
  obtain ⟨a, w, L, ε, α, hw, scale, big, ep, small, cap, fine, pos, build⟩ := h
  refine bound_of_tight ⟨a, w, L, ε, α, hw, scale, big, ep, small, pos, ?_⟩
  intro K J σ r s
  obtain ⟨D, make⟩ := build K J σ r s
  obtain ⟨N, ready⟩ := eventually_ready (show 1 ≤ L by linarith only [big])
  refine ⟨max D N, ?_⟩
  intro d V _ G _ large sparse conn reg A P parts data
  obtain ⟨first, last⟩ := max_le_iff.mp large
  obtain ⟨host⟩ := prepare data (ready d last) reg scale small cap fine
  exact make d V G first sparse conn reg A P parts host

end TotalColoring
