import MultiDivision.Merge
import MultiDivision.Feed
import MultiLate.Translate

/-! Join the early matchings to the expansion of any compatible
late painting. All edge labels refer to the original name type. -/

namespace MultiTotal.Bits

open Finset Graph TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E C B : Type} [DecidableEq C] [DecidableEq B]

structure Joined (G : Graph V E) (R D : Finset E) (U : C → Finset E)
    (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ) (θ ν : ℝ)
    (O : Finset V) (L : Finset (Finset V)) (paint : V → Option C)
    (M : (G.spanning D).Painting B) (A : (G.spanning R).Painting (C ⊕ B))
    (f : ↥O → C ⊕ B) : Prop where
  early : ∀ (e : R) c, A.color e = .inl c ↔ e.val ∈ U c
  late : ∀ (e : R) c, A.color e = .inr c ↔ ∃ h : e.val ∈ D, M.color ⟨e.val,h⟩ = c
  original : ∀ x c, A.hit (.inl c) x ↔ (G.star (U c) x).Nonempty
  fresh : ∀ x c, A.hit (.inr c) x ↔ M.hit c x
  labels : Extended H d θ ν O L paint (Function.Embedding.refl V) M f
  free : ∀ x, ¬ A.hit (f x) x.val

theorem join [Fintype C] [DecidableEq E] (G : Graph V E) (R D : Finset E) (U : C → Finset E)
    (sub : ∀ c, U c ⊆ R) (rest : D = R \ univ.biUnion U) (one : ∀ c, G.Matching (U c))
    (sep : Pairwise fun i j => Disjoint (U i) (U j))
    {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ} {θ ν : ℝ}
    {O : Finset V} {L : Finset (Finset V)} {paint : V → Option C}
    {M : (G.spanning D).Painting B} {f : ↥O → C ⊕ B}
    (h : Extended H d θ ν O L paint (Function.Embedding.refl V) M f)
    (clear : ∀ x ∈ O, ∀ c, paint x = some c → ¬(G.star (U c) x).Nonempty) :
    ∃ A, Joined G R D U H d θ ν O L paint M A f := by
  obtain ⟨A,early,late,old,new⟩ := merge G R D U sub rest one sep M
  refine ⟨A,early,late,old,new,h,?_⟩
  intro x
  cases eq : f x with
  | inl c =>
    exact fun hit => clear _ x.property c ((h.agree x c).mp eq) ((old x.val c).mp hit)
  | inr c => exact fun hit => h.free x c eq ((new x.val c).mp hit)

end
end MultiTotal.Bits

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk Bits
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N r p : ℕ} (Q : G.PadGraphs P N d)
    [DecidableRel G.underlying.Adj]

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)
local notation "j" => original G P N d

set_option maxHeartbeats 1500000 in
theorem join_labels {O : Finset V} {W : Finset (Finset V)} {θ ν : ℝ}
    {Z : Fin r → Finset (H₀).EdgeType} {paint : ↥(X) → Option (Fin r)}
    (thin : ∀ c, (H₀).Matching (Z c)) (sep : Pairwise fun i l => Disjoint (Z i) (Z l))
    (outside : ∀ x ∈ O, P.exterior x)
    (label : ∀ x ∈ O, ∀ c, paint ((j) x) = some c → ¬ ((H₀).star (Z c) ((j) x)).Nonempty)
    {M : (G.spanning (translate G P Q (uncolored Z))).Painting (Fin p)}
    {f : ↥O → Fin r ⊕ Fin p}
    (h : Extended G.underlying d θ ν O W (paint ∘ (j)) (Function.Embedding.refl V) M f) :
    ∃ A, Joined G (G.keptEdges P) (translate G P Q (uncolored Z))
      (fun c => translate G P Q (Z c)) G.underlying d θ ν O W (paint ∘ (j)) M A f := by
  refine Bits.join G _ _ _ (fun c => translate_sub G P Q (Z c)) (translate_uncolored G P Q Z)
    (fun c => translate_matching G P Q (thin c)) (translate_pairwise G P Q sep) h ?_
  intro x hx c hc
  rw [← card_pos,translate_exterior G P Q _ (outside x hx),card_pos]
  exact label x hx c hc

end
end MultiTotal.Stage
