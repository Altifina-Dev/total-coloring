import TotalColoring.HostPorts

/-!
# Simultaneous construction of all replacement graphs

Use a distinct new vertex for each filler or connector end. Supply enough
additional long-side vertices to reach the common order, then apply the
padding theorem to each part.
-/

namespace TotalColoring.Host.Parts

open SimpleGraph Finset Extraction
open scoped Classical

noncomputable section

variable {I V : Type} (P : Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev Blank (L : ℝ) (d : ℕ) (i : I) := Fin (sideOrder L d -
  ((P.part i).card + Fintype.card (P.Port G d i)))

abbrev Long (L : ℝ) (d : ℕ) (i : I) :=
  (P.part i) ⊕ P.Port G d i ⊕ P.Blank G L d i

abbrev Short (L : ℝ) (d : ℕ) (i : I) := Fin (sideOrder L d - P.offset G d i)

abbrev Block (L : ℝ) (d : ℕ) (i : I) :=
  P.Long G L d i ⊕ P.Short G L d i

abbrev Rows (L : ℝ) (d : ℕ) := ∀ i, P.Long G L d i → Finset (P.Short G L d i)

variable [Fintype V]

def prescribed (L : ℝ) (d : ℕ) (i : I) : P.Long G L d i → ℕ
  | .inl x => (P.keep G).degree x.val
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

variable {L : ℝ} {d : ℕ}

omit [Fintype V] in
theorem long_size (r : Ready L d) (h : P.Bounds G d L) (i : I) :
    Fintype.card (P.Long G L d i) = sideOrder L d := by
  have room := r.room (h.size i)
  have few := P.ports_few G r.pos i
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  omega

omit [Fintype V] in
theorem short_size (r : Ready L d) (h : P.Bounds G d L) (i : I) :
    Fintype.card (P.Short G L d i) = Fintype.card (P.Long G L d i) - P.offset G d i := by
  rw [P.long_size G r h i, Fintype.card_fin]

theorem prescribed_data (r : Ready L d) (reg : G.IsRegularOfDegree d)
    (h : P.Bounds G d L) (i : I) :
    Data L d (P.offset G d i) (P.prescribed G L d i) := by
  refine ⟨P.long_size G r h i, ?_, ?_⟩
  · intro x
    rcases x with x | p | b
    · exact (P.keep_cap G reg h i x.property).trans (le_add_of_nonneg_right (by norm_num))
    · simp [prescribed]
      positivity
    · simp [prescribed]
      positivity
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← P.load_ports G reg i]
    simp [prescribed, load]
    exact sum_attach (P.part i) (fun x => (P.keep G).degree x)

/-- Every part, including both sides of each paired core, receives a gadget. -/
theorem gadgets (r : Ready L d) (reg : G.IsRegularOfDegree d) (h : P.Bounds G d L) :
    ∃ R : P.Rows G L d, ∀ i, Padding L d (P.prescribed G L d i) (R i) := by
  have one (i : I) := padding r (P.prescribed_data G r reg h i) (P.short_size G r h i)
  exact Classical.axiomOfChoice one

theorem block_size (r : Ready L d) (reg : G.IsRegularOfDegree d)
    (h : P.Bounds G d L) (i : I) :
    (Fintype.card (P.Block G L d i) : ℝ) ≤ 2001 * L * d :=
  (P.prescribed_data G r reg h i).order r (P.short_size G r h i)

end

end TotalColoring.Host.Parts
