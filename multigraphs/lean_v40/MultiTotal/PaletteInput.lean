import MultiTotal.PaletteWalks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The precise Overfull Theorem 5.1 input, stated in a separate namespace
so that the reduction can be checked independently of its proof. The
multigraph representation is the one from the pinned Overfull project. -/

namespace MultiTotal.Palette

open Finset Overfull Overfull.V64
open scoped Classical

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]

def PaletteRealization (G : Multigraph V E) (P : V → Finset I) : Prop :=
  ∃ f : E → I, G.Proper f ∧ ∀ x i, i ∈ P x ↔ ∃ e, G.Incident x e ∧ f e = i

def unorderedEnds (G : Overfull.V64.Multigraph V E) (e : E) : Sym2 V := s((G.ends e).1, (G.ends e).2)
noncomputable def copies (G : Multigraph V E) (p : Sym2 V) : Finset E :=
  univ.filter fun e => unorderedEnds G e = p

noncomputable def bundleSupport (G : Multigraph V E) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {p | (copies G p).Nonempty}

omit [Fintype V] in
theorem copies_mk (G : Multigraph V E) (u v : V) : copies G s(u,v) = G.parallelEdges u v := by
  ext e
  rw [copies, Multigraph.parallelEdges, mem_filter, mem_filter, unorderedEnds, Sym2.eq_iff]
  obtain ⟨x,y,h⟩ : ∃ x y, G.ends e = (x,y) := ⟨_,_,rfl⟩
  simp [Multigraph.Joins, h, Prod.mk.injEq]


def properShores : CoreShape V → Prop
  | .ordinary => True
  | .bipartite A B => A.Nonempty ∧ B.Nonempty

def balancedColumns [DecidableEq I] (P : V → Finset I) : CoreShape V → Prop
  | .ordinary => ∀ i, Even ((univ.filter (fun v => i ∈ P v)).card)
  | .bipartite A B => ∀ i, (A.filter (fun v => i ∈ P v)).card = (B.filter (fun v => i ∈ P v)).card

def columnMissing (S : CoreShape V) (P : V → Finset I) (ε : ℝ) : Prop :=
  match S with
  | .ordinary => ∀ i, (Fintype.card V - (univ.filter (fun x => i ∈ P x)).card:ℕ) ≤ ε*S.size
  | .bipartite A B => ∀ i, (A.card - (A.filter (fun x => i ∈ P x)).card:ℕ) ≤ ε*S.size ∧
      (B.card - (B.filter (fun x => i ∈ P x)).card:ℕ) ≤ ε*S.size

def walkDensity {V : Type} [Fintype V] (D : SimpleGraph V) [DecidableRel D.Adj]
    (S : CoreShape V) (a : ℝ) (L : ℕ) : Prop :=
  ∀ x y, S.admissible x y → a*(S.size:ℝ)^(L-1) ≤ (D.finsetWalkLength L x y).card

noncomputable def heavyBundleGraph {V E : Type} [Fintype E] (G : Multigraph V E) (θ : ℝ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | θ ≤ ((copies G e).card : ℝ)}

def MultigraphPrescribedPaletteTheorem : Prop :=
  ∀ b ρ : ℝ, 0 < b → b ≤ 1 → 0 < ρ → ρ ≤ 1 → ∀ L : ℕ, Odd L → 3 ≤ L →
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, 0 < N ∧
      ∀ (r d : ℕ), 0 < r → 0 < d → ∀ (V E : Type) [Fintype V] [Fintype E]
      (G : Multigraph V E) (P : V → Finset (Fin d)) (S : CoreShape V),
      G.MultiplicityLE r → S.fits (bundleSupport G) → N ≤ S.size →
      walkDensity (heavyBundleGraph G (ρ*r)) S b L →
      (∀ x, (P x).card = G.degree x) → (∀ x, (d-(P x).card:ℕ) ≤ ε*r*S.size) →
      balancedColumns P S → columnMissing S P ε → PaletteRealization G P

end MultiTotal.Palette
