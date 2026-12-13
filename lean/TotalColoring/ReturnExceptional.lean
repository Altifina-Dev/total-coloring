import TotalColoring.KernelInput

/-! Section 7. A live row with a large entry sum on some paired core
is assigned to one such core. Symmetry charges this entire sum to the
actual jump mass of the two parts, since a live row has no extra steps. -/

namespace TotalColoring.Host.Parts

open Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℝ} {d : ℕ}
    (Q : SimpleGraph (P.Vertex G L d)) [DecidableRel Q.Adj]
    [DecidableEq (P.Vertex G L d)] (ε₀ : ℝ)

def exception (x : P.Vertex G L d) : Option (Finset (P.Vertex G L d)) :=
  if h : x ∈ P.liveZone G L d ∧ ∃ i, P.opposite i ≠ i ∧
      ε₀ < ∑ y ∈ P.originalCore G L d i, P.transition G Q x y then
    some (P.originalCore G L d h.2.choose)
  else none

theorem exception_isSome (x : P.Vertex G L d) :
    (P.exception G Q ε₀ x).isSome ↔ x ∈ P.liveZone G L d ∧
      ∃ i, P.opposite i ≠ i ∧ ε₀ < ∑ y ∈ P.originalCore G L d i, P.transition G Q x y := by
  rw [exception]
  split
  next h => exact iff_of_true rfl h
  next h => exact iff_of_false (by simp) h

theorem exception_off {x : P.Vertex G L d} (off : x ∉ P.liveZone G L d) :
    P.exception G Q ε₀ x = none := by
  rw [exception, dite_eq_right (fun h => off h.1)]

theorem exception_some {x : P.Vertex G L d} {S : Finset (P.Vertex G L d)}
    (hs : P.exception G Q ε₀ x = some S) :
    x ∈ P.liveZone G L d ∧ S ∈ P.pairedCores G L d ∧ ε₀ < ∑ y ∈ S, P.transition G Q x y := by
  rw [exception] at hs
  split at hs
  next h =>
    obtain rfl := Option.some.inj hs
    exact ⟨h.1, P.originalCore_mem G L d _ h.2.choose_spec.1, h.2.choose_spec.2⟩
  next => contradiction

theorem exception_none {x : P.Vertex G L d} (live : x ∈ P.liveZone G L d)
    (hn : P.exception G Q ε₀ x = none) (i : I) (paired : P.opposite i ≠ i) :
    ∑ y ∈ P.originalCore G L d i, P.transition G Q x y ≤ ε₀ := by
  by_contra! gt
  have some := (P.exception_isSome G Q ε₀ x).mpr ⟨live, i, paired, gt⟩
  rw [hn] at some
  contradiction

def assigned (S : Finset (P.Vertex G L d)) : Finset (P.Vertex G L d) :=
  univ.filter fun x => P.exception G Q ε₀ x = some S

def assignments : Finset (Finset (P.Vertex G L d)) :=
  (P.pairedCores G L d).image (P.assigned G Q ε₀)

theorem mem_assigned (x : P.Vertex G L d) (S : Finset (P.Vertex G L d)) :
    x ∈ P.assigned G Q ε₀ S ↔ P.exception G Q ε₀ x = some S := by
  rw [assigned, mem_filter, and_iff_right (mem_univ _)]

theorem assigned_mem {S : Finset (P.Vertex G L d)} (hs : S ∈ P.pairedCores G L d) :
    P.assigned G Q ε₀ S ∈ P.assignments G Q ε₀ := mem_image.mpr ⟨S, hs, rfl⟩

theorem assigned_live (S : Finset (P.Vertex G L d)) :
    P.assigned G Q ε₀ S ⊆ P.liveZone G L d :=
  fun x hx => (P.exception_some G Q ε₀ ((P.mem_assigned G Q ε₀ x S).mp hx)).1

theorem assigned_disjoint {S T : Finset (P.Vertex G L d)} (ne : S ≠ T) :
    Disjoint (P.assigned G Q ε₀ S) (P.assigned G Q ε₀ T) := by
  apply disjoint_left.mpr
  intro x hs ht
  exact ne (Option.some.inj (((P.mem_assigned G Q ε₀ x S).mp hs).symm.trans
    ((P.mem_assigned G Q ε₀ x T).mp ht)))

theorem assignments_few (x : P.Vertex G L d) :
    ((P.assignments G Q ε₀).filter fun S => x ∈ S).card ≤ 1 := by
  apply card_le_one.mpr
  intro A ha B hb
  obtain ⟨inA, hitA⟩ := mem_filter.mp ha
  obtain ⟨inB, hitB⟩ := mem_filter.mp hb
  obtain ⟨S, _, rfl⟩ := mem_image.mp inA
  obtain ⟨T, _, rfl⟩ := mem_image.mp inB
  have eq : S = T := by_contra fun ne =>
    disjoint_left.mp (P.assigned_disjoint G Q ε₀ ne) hitA hitB
  rw [eq]

theorem assigned_mass (S : Finset (P.Vertex G L d)) :
    ((P.assigned G Q ε₀ S).card : ℝ) * ε₀ ≤ ∑ y ∈ S, P.jumpRow G Q y := by
  let A := P.assigned G Q ε₀ S
  have law := P.jump_actual_kernel G Q
  calc
    _ = ∑ _x ∈ A, ε₀ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ A, ∑ y ∈ S, P.jumpMatrix G Q y x := by
      apply sum_le_sum
      intro x hx
      obtain ⟨live, _, gt⟩ := P.exception_some G Q ε₀ ((P.mem_assigned G Q ε₀ x S).mp hx)
      refine gt.le.trans_eq (sum_congr rfl ?_)
      intro y _
      rw [transition, Matrix.add_apply, P.extra_live G Q live, add_zero, law.flip x y]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro y _
      exact sum_le_sum_of_subset_of_nonneg (subset_univ A) fun x _ _ => law.nn y x

namespace WalkInput

variable {P G Q ε₀} {R : P.Rows G L d} {N j : ℕ} {γ η : ℝ}
    (h : P.WalkInput G R Q N j γ η)

include h

theorem assigned_card (ep : 0 < ε₀) (S : Finset (P.Vertex G L d)) :
    ((P.assigned G Q ε₀ S).card : ℝ) ≤ 4 * η * d / ε₀ := by
  rw [le_div_iff₀ ep]
  by_cases hit : (P.assigned G Q ε₀ S).Nonempty
  · obtain ⟨x, hx⟩ := hit
    have mem := (P.exception_some G Q ε₀ ((P.mem_assigned G Q ε₀ x S).mp hx)).2.1
    obtain ⟨i, _, rfl⟩ := mem_image.mp mem
    refine (P.assigned_mass G Q ε₀ _).trans ?_
    rw [originalCore, sum_union (P.paired_disjoint G L d i.val i.property)]
    have bound (k : I) (ne : P.opposite k ≠ k) : P.jumpMass G Q k ≤ 2 * η * d :=
      P.jump_total G R Q h.jump h.share_eq h.eighty h.bounds h.eta_pos.le h.room k ne
        (h.sizes.load k ne)
    change P.jumpMass G Q i.val + P.jumpMass G Q (P.opposite i.val) ≤ _
    linarith only [bound i.val i.property, bound _ (P.inv.injective.ne i.property)]
  · rw [not_nonempty_iff_eq_empty.mp hit, card_empty, Nat.cast_zero, zero_mul]
    have pos := h.eta_pos
    positivity

theorem assignments_size (ep : 0 < ε₀) (small : 4 * η ≤ ε₀)
    (S : Finset (P.Vertex G L d)) (hs : S ∈ P.assignments G Q ε₀) : S.card ≤ d := by
  obtain ⟨T, _, rfl⟩ := mem_image.mp hs
  apply (Nat.cast_le (α := ℝ)).mp
  refine (h.assigned_card ep T).trans ((div_le_iff₀ ep).mpr ?_)
  rw [mul_comm (d : ℝ)]
  exact mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)

end WalkInput
end
end TotalColoring.Host.Parts
