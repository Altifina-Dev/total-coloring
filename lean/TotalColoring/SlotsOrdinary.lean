import TotalColoring.SlotsBalance
import Conformability.Hall

/-!
# Unused slots for ordinary cores

Choosing vertex colors from at least half the odd columns suffices even
when some colors go to pairs. For a larger core there are already at most
as many colors as vertices. In either case the remaining slots can be
filled in pairs, and Hall's theorem assigns them under explicit omission
bounds.
-/

namespace TotalColoring.AssignedCore

open SimpleGraph Finset Overfull Conformability
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {P : PartialTotalColoring G (Fin (d + 2))} (C : AssignedCore P)

noncomputable def initialParity (c : Fin (d + 2)) : ℕ :=
  (C.n - C.boundaryCount univ c) % 2

/-- Each chosen color with initially odd support saves two relative to
the naive bound of one extra odd column per vertex. A pair of vertices
using that color still gives the same saving. -/
theorem fit_of_half_odd
    (half : (∑ c, C.initialParity c) ≤
      2 * ∑ c, if 0 < C.vertices univ c then C.initialParity c else 0) :
    (∑ c, C.afterVertex c % 2) ≤ C.n := by
  have point (c : Fin (d + 2)) :
      C.afterVertex c % 2 + 2 * (if 0 < C.vertices univ c then C.initialParity c else 0)
        ≤ C.initialParity c + C.vertices univ c := by
    have count := C.support_identity univ c
    rw [card_univ, Fintype.card_fin] at count
    unfold afterVertex initialParity
    split <;> omega
  have total := sum_le_sum (s := univ) (fun c _ => point c)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, C.sum_vertices, card_univ,
    Fintype.card_fin] at total
  omega

theorem fit_of_order (large : d + 2 ≤ C.n) : (∑ c, C.afterVertex c % 2) ≤ C.n := by
  calc
    _ ≤ ∑ _c : Fin (d + 2), 1 := sum_le_sum fun c _ => by omega
    _ = d + 2 := by simp
    _ ≤ _ := large

/-- Distribute equal-color pairs as evenly as possible. Choosing R = 1
gives the cap of three for a tight ordinary core. -/
theorem unused_plan [Fintype V] [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) (exactAt : C.ExactAt)
    (fit : (∑ c, C.afterVertex c % 2) ≤ C.n)
    (R : ℕ) (room : C.n ≤ 2 * (d + 2) * R) :
    ∃ u : Fin (d + 2) → ℕ, (∑ c, u c) = C.n ∧
      ∀ c, u c ≤ 1 + 2 * R ∧ ∃ p : ℕ, u c = C.afterVertex c % 2 + 2 * p := by
  obtain ⟨k, total⟩ := C.ordinary_pair_count reg exactAt fit
  have rem := Nat.mod_lt k (by omega : 0 < d + 2)
  obtain ⟨S, _, size⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin (d + 2)))) (n := k % (d + 2)) (by simp; omega)
  let p (c : Fin (d + 2)) := k / (d + 2) + if c ∈ S then 1 else 0
  have sum : (∑ c, p c) = k := by
    simp only [p, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      ← card_filter, filter_mem_eq_inter, univ_inter, size]
    rw [add_comm, Nat.mod_add_div]
  have bound (c : Fin (d + 2)) : p c ≤ R := by
    have cap : k ≤ (d + 2) * R := by rw [mul_assoc] at room; omega
    have split := Nat.mod_add_div k (d + 2)
    by_contra fail
    by_cases hc : c ∈ S
    · have h : R ≤ k / (d + 2) := by simp [p, hc] at fail; omega
      have := Nat.mul_le_mul_left (d + 2) h
      have := card_pos.mpr (show S.Nonempty from ⟨c, hc⟩)
      omega
    · have h : R + 1 ≤ k / (d + 2) := by simp [p, hc] at fail; omega
      have := Nat.mul_le_mul_left (d + 2) h
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
  refine ⟨fun c => C.afterVertex c % 2 + 2 * p c, ?_, ?_⟩
  · rw [sum_add_distrib, ← mul_sum, sum]
    exact total
  · intro c
    change C.afterVertex c % 2 + 2 * p c ≤ _ ∧ _
    exact ⟨by have := bound c; omega, p c, rfl⟩

private theorem slot_fiber {q : ℕ} (u : Fin q → ℕ) (c : Fin q) :
    (univ.filter (fun y : Σ i, Fin (u i) => y.1 = c)).card = u c := by
  symm
  calc
    _ = (univ : Finset (Fin (u c))).card := by simp
    _ = _ := by
      apply card_bij (fun i _ => (⟨c, i⟩ : Σ j, Fin (u j)))
      · exact fun i _ => mem_filter.mpr ⟨mem_univ _, rfl⟩
      · intro i _ j _ eq
        exact eq_of_heq (Sigma.mk.inj eq).2
      · rintro ⟨j, i⟩ h
        have eq : j = c := (mem_filter.mp h).2
        subst j
        exact ⟨i, mem_univ _, rfl⟩

/-- Assign the distinguished slots to vertices. The input caps concern
only the already chosen vertex colors and the fixed boundary coloring. -/
theorem place_unused (u : Fin (d + 2) → ℕ) (total : (∑ c, u c) = C.n)
    (M r h : ℕ) (cap : ∀ c, u c ≤ M)
    (row : ∀ x, (C.boundaryColors x).card ≤ r)
    (col : ∀ c, C.boundaryCount univ c + C.vertices univ c ≤ h)
    (room : (r + 1) * M + h < C.n) :
    ∃ unused : Fin C.n → Fin (d + 2), (∀ x, P.Free (C.inclusion x) (unused x)) ∧
      ∀ c, (univ.filter fun x => unused x = c).card = u c := by
  let Y := Σ c, Fin (u c)
  let allowed (x : Fin C.n) := univ.filter fun y : Y => P.Free (C.inclusion x) y.1
  have size : Fintype.card Y = C.n := by
    simpa [Y, Fintype.card_sigma] using total
  have right (y : Y) : (univ.filter fun x => y ∉ allowed x).card ≤ h := by
    have sub : (univ.filter fun x => y ∉ allowed x) ⊆
        (univ.filter fun x => C.hit x y.1) ∪
          (univ.filter fun x => P.vertex (C.inclusion x) = y.1) := by
      intro x hx
      by_cases v : P.vertex (C.inclusion x) = y.1
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, v⟩)
      by_cases e : C.hit x y.1
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, e⟩)
      exact ((mem_filter.mp hx).2 (mem_filter.mpr ⟨mem_univ _, v,
        fun a ha eq => e ⟨a, ha, eq⟩⟩)).elim
    exact (card_le_card sub).trans ((card_union_le _ _).trans (col y.1))
  have left (x : Fin C.n) : Fintype.card Y - (allowed x).card ≤ (r + 1) * M := by
    let bad := insert (P.vertex (C.inclusion x)) (C.boundaryColors x)
    have sub : (allowed x)ᶜ ⊆ univ.filter (fun y : Y => y.1 ∈ bad) := by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra good
      have avoid := not_or.mp (mt mem_insert.mpr good)
      exact (mem_compl.mp hy) (mem_filter.mpr ⟨mem_univ _, Ne.symm avoid.1,
        fun e he eq => avoid.2 (mem_filter.mpr ⟨mem_univ _, e, he, eq⟩)⟩)
    rw [← card_compl]
    apply (card_le_card sub).trans
    rw [← sum_card_fiberwise_eq_card_filter univ bad (fun y : Y => y.1)]
    calc
      _ ≤ ∑ _c ∈ bad, M := sum_le_sum fun c _ => (slot_fiber u c).trans_le (cap c)
      _ = bad.card * M := by simp
      _ ≤ _ := Nat.mul_le_mul_right M ((card_insert_le _ _).trans (Nat.add_le_add_right (row x) 1))
  obtain ⟨f, ok⟩ := hall_of_bounded_omissions allowed ((r + 1) * M) h
    (by rw [size, Fintype.card_fin]) left right (by rwa [size])
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective, by rw [size, Fintype.card_fin]⟩).surjective
  refine ⟨fun x => (f x).1, fun x => (mem_filter.mp (ok x)).2, fun c => ?_⟩
  rw [← slot_fiber u c]
  apply card_bij (fun x _ => f x)
  · exact fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ eq => f.injective eq
  · intro y hy
    obtain ⟨x, rfl⟩ := onto y
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, rfl⟩

/-- Replace any provisional unused colors without changing the boundary
or the vertex coloring. This provides the slot-count input of either
ordinary-core application. -/
theorem ordinary_assignment [Fintype V] [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) (exactAt : C.ExactAt) (ordinary : C.shape = .ordinary)
    (fit : (∑ c, C.afterVertex c % 2) ≤ C.n)
    (R r b v : ℕ) (size : C.n ≤ 2 * (d + 2) * R)
    (row : ∀ x, (C.boundaryColors x).card ≤ r)
    (boundary : ∀ c, C.boundaryCount univ c ≤ b) (vertices : ∀ c, C.vertices univ c ≤ v)
    (room : (r + 1) * (1 + 2 * R) + (b + v) < C.n) {budget : ℝ}
    (cap : (b : ℝ) + v + (1 + 2 * R : ℕ) ≤ budget) (other : ℝ) :
    ∃ (unused : Fin C.n → Fin (d + 2)) (available : ∀ x, P.Free (C.inclusion x) (unused x)),
      ({ C with unused, available } : AssignedCore P).SlotCounts budget other := by
  obtain ⟨u, total, each⟩ := C.unused_plan reg exactAt fit R size
  obtain ⟨unused, available, count⟩ := C.place_unused u total (1 + 2 * R) r (b + v)
    (fun c => (each c).1) row (fun c => Nat.add_le_add (boundary c) (vertices c)) room
  refine ⟨unused, available, ?_⟩
  let D : AssignedCore P := { C with unused, available }
  change D.SlotCounts budget other
  have eq : D.shape = .ordinary := ordinary
  unfold SlotCounts
  rw [eq]
  have mult (c) : D.reserves univ c = u c := count c
  refine ⟨?_, b, v, (1 + 2 * R : ℕ), cap, ?_⟩
  · intro c
    rw [mult]
    exact (each c).2
  · intro c
    rw [mult]
    exact ⟨Nat.cast_le.mpr (boundary c), Nat.cast_le.mpr (vertices c),
      Nat.cast_le.mpr (each c).1⟩

/-- A provisional unused color is always available, before any parity
correction. Thus the assignment theorem can start with just the partial
total coloring on a host of maximum degree at most d. -/
theorem provisional_unused [Fintype V] [DecidableRel G.Adj]
    (Q : PartialTotalColoring G (Fin (d + 2))) (bound : ∀ v, G.degree v ≤ d) :
    ∃ unused : V → Fin (d + 2), ∀ v, Q.Free v (unused v) := by
  have localChoice (v : V) : ∃ c, Q.Free v c := by
    let paint (e : Sym2 V) := if h : e ∈ G.edgeSet then (Q.edge ⟨e, h⟩).getD 0 else 0
    let denied := insert (Q.vertex v) ((G.incidenceFinset v).image paint)
    have small : denied.card ≤ d + 1 := by
      apply (card_insert_le _ _).trans
      exact Nat.add_le_add_right (card_image_le.trans
        ((G.card_incidenceFinset_eq_degree v).trans_le (bound v))) 1
    have room : denied.card < (univ : Finset (Fin (d + 2))).card := by
      rw [card_univ, Fintype.card_fin]
      omega
    obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card room
    refine ⟨c, fun eq => hc (mem_insert.mpr (.inl eq.symm)), ?_⟩
    intro e hv col
    apply hc
    refine mem_insert.mpr (.inr (mem_image.mpr
      ⟨e.val, G.mem_incidenceFinset.mpr ⟨e.property, hv⟩, ?_⟩))
    simp [paint, e.property, col]
  choose unused free using localChoice
  exact ⟨unused, free⟩

end TotalColoring.AssignedCore
