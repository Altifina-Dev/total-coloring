import TotalColoring.SlotsFirstPlacement
import TotalColoring.SlotsLayout

/-! The first ordinary piece needs one part in the simultaneous slot
placement. Its slot names are distinct. Any permutation of its slots
then supplies the vertex multiplicity and half-parity inequalities
for the unused-color assignment. -/

namespace TotalColoring.Piece.First

open Conformability SimpleGraph Finset Extraction Tight
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {S : Finset V} {w : ℝ} {B : Paint G d} {C : Piece G}

theorem layout {a : CoreAllowances} {u : ℝ} {p : ℕ}
    (first : C.First B S w) (tight : FirstCore G d w a.μ S)
    (scale : 160 * w ≤ a.μ) (h : PlacementScale d (p + 6) a.μ u w)
    (reg : G.IsRegularOfDegree d) (hd : 100 ≤ d)
    (blank : ∀ e, B.edge (C.inclusion.toLineGraphEmbedding e) = none)
    (empty : ∀ x, B.vertex (C.inclusion x) = none)
    (old : ∀ c, ((S.filter fun v => B.adjacentColor v c).card : ℝ) ≤ (1 - u / 2) * d) :
    Nonempty (C.Layout B a.μ u w (p + 6)
      (fun Q => ∀ {g : V → Fin (d + 2)} (ok : ∀ x, Q.Free x (g x)), (C.assign ok).FirstInput S w)) := by
  obtain ⟨plan⟩ := first.plan reg (by omega) tight scale
  let X := fun _ : Unit => Fin (min C.n (d + 2))
  let F : (Σ i, X i) → Finset V := fun t => plan.groups t.2
  let name : ∀ i, X i → Fin (d + 2) := fun _ => plan.name
  have whole (i : Unit) : part F i = S := by
    ext v
    rw [part, mem_biUnion, ← plan.cover first v]
    simp only [mem_univ, true_and, F]
    rfl
  have image : univ.image (fun x => C.inclusion x) = S := by
    ext v
    rw [mem_image]
    constructor
    · rintro ⟨x, _, rfl⟩
      exact first.mem x
    · intro hv
      obtain ⟨x, eq⟩ := first.covers hv
      exact ⟨x, mem_univ _, eq⟩
  have bounds : B.PartBounds S a.μ u w := by
    refine ⟨?_, first.exposed_total tight reg blank empty, ?_, old⟩
    · intro v hv
      obtain ⟨i, hi⟩ := (plan.cover first v).mpr hv
      exact plan.degree first tight reg blank empty i v hi
    · intro c
      have count := B.incident_card_eq C univ c
      rw [image] at count
      rw [count]
      linarith only [first.boundary c, h.large,
        mul_nonneg h.nonneg (Nat.cast_nonneg (α := ℝ) d)]
  refine ⟨⟨Unit, inferInstance, X, fun _ => inferInstance, F, name, ?_, ?_,
    fun t => plan.small t.2, fun t => plan.indep first t.2, ?_, fun _ => plan.size first tight,
    ?_, ?_, ?_⟩⟩
  · intro v
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨x, eq, _⟩ := plan.mem_groups.mp ht
      exact ⟨x, eq⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨(), plan.group x⟩, plan.mem_groups.mpr ⟨x, rfl, rfl⟩⟩
  · rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩ v hi hj
    exact congrArg (Sigma.mk ()) (plan.apart i j v hi hj)
  · intro t s _ _ _ _ _
    exact Or.inl ⟨Subsingleton.elim t.1 s.1, plan.name.injective⟩
  · intro _ i c
    refine le_trans (b := 1) (card_le_one.mpr ?_) h.positive
    intro x hx y hy
    exact plan.name.injective ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  · intro _ i
    rw [whole]
    exact bounds
  · intro f Q same placed g ok
    apply plan.input (f ()) first same _ ok
    intro x
    exact placed ⟨(), plan.group x⟩ _ (plan.mem_groups.mpr ⟨x, rfl, rfl⟩)

end TotalColoring.Piece.First
