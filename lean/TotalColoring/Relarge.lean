import TotalColoring.RelargeInput
import TotalColoring.RetainLarge
import TotalColoring.Prepared

/-! Recover the extraction witness of an unmarked second-family core
and use that same witness for its sizes, degrees and walks. -/

namespace TotalColoring

open Finset Extraction Host
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d K J : ℕ} {a : CoreAllowances} {μ w L r ε : ℝ} {σ α : ℕ → ℝ} {A P : Finset (Finset V)}
    {parts : Finset V → Finset (Finset V)} {U : Finset V} {B : Finset (Finset V)} {ν : ℝ}

theorem Prepared.relarge (data : Prepared G d μ w L r ε σ α K J A P parts)
    (reg : G.IsRegularOfDegree d) (h : RelargeScale a L α) (bound : RelargeBound a J d)
    (W : ↥P) (empty : parts W.val = ∅) (R : Retained G (data.q W).1 (data.q W).2)
    (painted : data.f.family.Painted G d U B ν) :
    Nonempty (R.C.Large painted.paint a L J) := by
  rcases (data.good W).origin with tight | big
  · obtain ⟨S, T, eq, _⟩ := tight
    have mem : S ∈ parts W.val := by simp [eq]
    simp [empty] at mem
  obtain ⟨_, Z, _, H, _, f, n, k, C, X, embed, _, _, _, fst, snd, j, ℓ, _, hi, large⟩ := big
  let i : PairFamily.Index (sides A data.q) := ⟨.inr W, data.q W, Or.inl rfl⟩
  let t : LargeCoreType := ⟨j, ℓ, large.odd, large.minimum, large.maximum⟩
  refine R.large_input reg h bound painted i rfl rfl t hi ?_ ?_ (data.good W).left.size
    (data.good W).right.size (R.large_degree f embed fst snd large)
    (R.large_walks f embed fst snd large)
  · rw [fst, card_map]
    exact large.first
  · rw [snd, card_map]
    exact large.second

end TotalColoring
