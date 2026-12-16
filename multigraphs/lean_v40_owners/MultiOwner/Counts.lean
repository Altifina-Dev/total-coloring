import MultiOwner.Theorem
import MultiSurvive.Family

/-! The two possible class counts for tight and small parts. An
ordinary core pairs exactly the excess over the palette size.
At a bipartite core all classes are singletons. -/

namespace MultiTotal.Owners

open Finset
open scoped Classical

variable {α g z l ρ ν : ℝ} {d m n : ℕ}

def ClassCount (m n d : ℕ) := n = min m (d+2) ∨ n = m

theorem ClassCount.tight (h : ClassCount m n d)
    (wide : |(m:ℝ) - d| ≤ 2*ρ*d) (nonneg : 0 ≤ ρ) (tiny : ρ ≤ 1/100) :
    (1-2*ρ)*d ≤ (n:ℝ) ∧ 0.48*d ≤ (n:ℝ) := by
  have dn := Nat.cast_nonneg (α := ℝ) d
  have low : (1-2*ρ)*d ≤ (m:ℝ) := by linarith only [(abs_le.mp wide).1]
  have size : (1-2*ρ)*d ≤ (n:ℝ) := by
    rcases h with rfl | rfl
    · rw [Nat.cast_min]
      exact le_min low (by push_cast; linarith only [mul_nonneg nonneg dn])
    · exact low
  exact ⟨size,by linarith only [size,dn,mul_le_mul_of_nonneg_right tiny dn]⟩

theorem ClassCount.small (h : ClassCount m n d) (size : 0.49*d ≤ (m:ℝ)) (high : m ≤ d) :
    0.48*d ≤ (n:ℝ) := by
  have eq : n = m := h.elim (fun a => a.trans (min_eq_left (by omega))) id
  rw [eq]
  linarith only [size,Nat.cast_nonneg (α := ℝ) d]

end MultiTotal.Owners

namespace MultiTotal.Graph.Extraction

open Finset Selection Owners TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ z a ν : ℝ} (X : G.Extraction D n N J α z a β γ)
    (c : Cutoffs N n)

local notation "Z" => X.later.absorb (X.later.tests c)
local notation "P" => X.later.hostParts (X.later.tests c) X.bound X.positive X.first

theorem all_exterior (cost : 3*rate N n ≤ 100*z) :
    ∀ x ∈ (Z).exterior G D, ∀ e, G.Inc x e → e ∈ G.keptEdges (P) := by
  intro x hx e inc
  exact (G.mem_star.mp (show e ∈ G.star (G.keptEdges (P)) x by
    rw [G.kept_exterior (P) ((X.exterior_contacts c cost).2 x hx)]
    exact G.mem_star.mpr ⟨mem_univ _,inc⟩)).1

variable [DecidableEq C]

theorem little_contact (cost : 3*rate N n ≤ 100*z)
    (f : ↥((Z).exterior G D) → C) (exclude : X.Exclusions c ν f)
    (i : ↥X.A ⊕ X.later.idx) (sm : X.smallPart c i)
    (hidden : ¬ Stage.Visible G (P) D i) :
    ∀ u, Bits.reached G.underlying f ((P).part i) u ≤ (0.4+2*ν)*D := by
  rcases i with s | i
  · exact sm.elim
  refine exclude.2.2 i sm.1 ?_
  intro x hx
  exact le_of_not_gt fun h => hidden ⟨x,(X.exterior_contacts c cost).2 _ hx,.inl h.le⟩

theorem tight_contact (f : ↥((Z).exterior G D) → C) (exclude : X.Exclusions c ν f)
    (i : ↥X.A ⊕ X.later.idx) (test : ∀ j, i = .inr j → (Z).tested j)
    (tight : ¬X.smallPart c i) :
    ∀ u, Bits.reached G.underlying f ((P).part i) u ≤ (1-c.lam+2*ν)*D := by
  rcases i with s | i
  · exact exclude.1 s.val s.property
  have t := test _ rfl
  exact exclude.2.1 i t (by_contra fun no => tight ⟨t,no⟩)

end
end MultiTotal.Graph.Extraction
