import TotalColoring.Extraction
import TotalColoring.SlotsOrdinary

/-! Connect the first family of Section 4 with the ordinary unused-color
assignment of Section 10. The vertex coloring and the bounds on the
boundary edges are inputs. The unused colors may all be replaced. -/

namespace TotalColoring.AssignedCore

open SimpleGraph Finset Overfull Conformability Extraction
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {d : ℕ}
    {P : PartialTotalColoring G (Fin (d + 2))} (C : AssignedCore P)

/-- Remaining local data after extracting S and choosing the vertex colors. -/
def FirstInput (S : Finset V) (r : ℝ) : Prop :=
  C.shape = .ordinary ∧
  (∃ e : C.H ≃g G.induce (S : Set V), ∀ x, (e x).val = C.inclusion x) ∧
  (∀ c, (C.boundaryCount univ c : ℝ) + 5 ≤ 101 * r * d) ∧
  (∀ c, C.vertices univ c ≤ 2) ∧
  (∑ c, C.initialParity c) ≤
    2 * ∑ c, if 0 < C.vertices univ c then C.initialParity c else 0

/-- Under the vertex and boundary conditions the Hall bounds follow from
extraction. No assumption on the colors of the internal edges is needed. -/
theorem first_slots [Fintype V] [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) (exactAt : C.ExactAt)
    {r : ℝ} (a : CoreAllowances) (L : ℝ) (J : ℕ)
    (pos : 0 < r) (scale : 160 * r ≤ a.μ) {S : Finset V}
    (first : FirstCore G d r a.μ S) (input : C.FirstInput S r) :
    ∃ (unused : Fin C.n → Fin (d + 2)) (available : ∀ x, P.Free (C.inclusion x) (unused x)),
      ({ C with unused, available } : AssignedCore P).Estimates a L J := by
  let _ := C.adj
  obtain ⟨ordinary, ⟨e, _⟩, cap, vertex, half⟩ := input
  have eq : C.n = S.card := by
    simpa using Fintype.card_congr e.toEquiv
  have size := abs_le.mp first.size
  rw [← eq] at size
  have degree (x : Fin C.n) : (1 - a.μ) * d ≤ (C.H.degree x : ℝ) := by
    have low := first.inside (e x).val (e x).property
    rw [degreeTo_eq_induce G S (e x), e.degree_eq] at low
    exact low
  obtain ⟨x, _, largest⟩ := exists_max_image univ (fun y => (C.boundaryColors y).card)
    (show (univ : Finset (Fin C.n)).Nonempty from
      univ_nonempty_iff.mpr (by rw [eq]; exact Fin.pos_iff_nonempty.mp (card_pos.mpr first.nonempty)))
  let k := (C.boundaryColors x).card
  have row : (k : ℝ) ≤ a.μ * d := by
    have sum := C.boundary_degree exactAt x
    rw [reg (C.inclusion x)] at sum
    have cast : (C.H.degree x : ℝ) + k = d := by exact_mod_cast sum
    linarith only [cast, degree x]
  obtain ⟨c, _, most⟩ := exists_max_image univ (C.boundaryCount univ) univ_nonempty
  let b := C.boundaryCount univ c
  have col : (b : ℝ) + 5 ≤ 101 * r * d := cap c
  have narrow := mul_le_mul_of_nonneg_right a.small (Nat.cast_nonneg (α := ℝ) d)
  have fine := mul_le_mul_of_nonneg_right (show 101 * r ≤ a.μ by linarith only [pos, scale])
    (Nat.cast_nonneg (α := ℝ) d)
  have rd := mul_nonneg pos.le (Nat.cast_nonneg (α := ℝ) d)
  have room : (k + 1) * (1 + 2 * 1) + (b + 2) < C.n := by
    have strict : ((k : ℝ) + 1) * (1 + 2 * 1) + (b + 2) < C.n := by
      linarith only [row, col, narrow, fine, rd, size.1, Nat.cast_nonneg (α := ℝ) b]
    exact_mod_cast strict
  have enough : C.n ≤ 2 * (d + 2) * 1 := by
    have h : (C.n : ℝ) ≤ 2 * (d + 2 : ℝ) * 1 := by
      linarith only [size.2, fine, narrow, rd, Nat.cast_nonneg (α := ℝ) d]
    exact_mod_cast h
  obtain ⟨u, free, counts⟩ := C.ordinary_assignment reg exactAt ordinary
    (C.fit_of_half_odd half) 1 k b 2 enough (fun y => largest y (mem_univ _))
    (fun z => most z (mem_univ _)) vertex room (budget := 101 * r * d)
    (by norm_num; linarith only [col]) (r * d)
  refine ⟨u, free, .tight r pos.le (by linarith only [pos, scale]) ?_ ?_ degree counts⟩
  · change _ ≤ (C.shape.size : ℝ)
    rw [ordinary]
    simp only [CoreShape.size, Fintype.card_fin]
    linarith only [size.1]
  · change (C.shape.size : ℝ) ≤ _
    rw [ordinary]
    simp only [CoreShape.size, Fintype.card_fin]
    linarith only [size.2]

end TotalColoring.AssignedCore
