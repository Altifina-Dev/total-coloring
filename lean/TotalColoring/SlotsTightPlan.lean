import TotalColoring.SlotsTightGroups

/-!
# Consequences of any placement of the tight ordinary slots

Every bijection from groups to slots realizes a proper coloring of the
retained graph. Edges between pieces and fixed colors impose further
constraints on that bijection. The multiplicity and parity conclusions
are independent of these constraints.
-/

namespace TotalColoring.Piece

open Finset SimpleGraph Conformability Extraction
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {d : ℕ} {a : CoreAllowances}
  {w : ℝ} {S : Finset V}

structure First (C : Piece G) (B : Paint G d) (S : Finset V) (w : ℝ) where
  shape : C.shape = .ordinary
  equiv : C.H ≃g G.induce (S : Set V)
  maps : ∀ x, (equiv x).val = C.inclusion x
  boundary : ∀ c, (C.boundaryCount B univ c : ℝ) + 5 ≤ 101 * w * d

noncomputable def initial (C : Piece G) (B : Paint G d) (c : Fin (d + 2)) : ℕ :=
  (C.n - C.boundaryCount B univ c) % 2

structure FirstPlan (C : Piece G) (B : Paint G d) where
  group : C.H.Coloring (Fin (min C.n (d + 2)))
  onto : Function.Surjective group
  cap : ∀ i, (univ.filter fun x => group x = i).card ≤ 2
  pairs : (univ.filter fun i => (univ.filter fun x => group x = i).card = 2).card =
    C.n - (d + 2)
  name : Fin (min C.n (d + 2)) ↪ Fin (d + 2)
  half : ∀ f : Fin (d + 2) → ℕ, (∀ i, 0 < f (name i)) →
    (∑ c, C.initial B c) ≤ 2 * ∑ c, if 0 < f c then C.initial B c else 0

variable {B : Paint G d} {C : Piece G}

theorem First.induced (first : C.First B S w) (x y)
    (adj : G.Adj (C.inclusion x) (C.inclusion y)) : C.H.Adj x y := by
  apply first.equiv.map_rel_iff.mp
  change G.Adj (first.equiv x).val (first.equiv y).val
  rwa [first.maps, first.maps]

theorem First.plan [Fintype V] [DecidableRel G.Adj] (first : C.First B S w)
    (reg : G.IsRegularOfDegree d) (hd : 4 ≤ d) (tight : FirstCore G d w a.μ S)
    (scale : 160 * w ≤ a.μ) : Nonempty (C.FirstPlan B) := by
  let _ := C.adj
  have maxdeg (x) : C.H.degree x ≤ d := by
    have sub : (C.H.neighborFinset x).image (fun y => C.inclusion y) ⊆
        G.neighborFinset (C.inclusion x) := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      exact (G.mem_neighborFinset _ _).mpr
        (C.inclusion.toHom.map_adj ((C.H.mem_neighborFinset _ _).mp hy))
    have step := card_le_card sub
    rw [card_image_of_injective _ (show Function.Injective (fun y => C.inclusion y)
      from C.inclusion.injective), C.H.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree,
      reg (C.inclusion x)] at step
    exact step
  have eq : C.n = S.card := by simpa using Fintype.card_congr first.equiv.toEquiv
  have size := abs_le.mp tight.size
  rw [← eq] at size
  have d0 := Nat.cast_nonneg (α := ℝ) d
  have bound := mul_le_mul_of_nonneg_right (scale.trans a.small) d0
  have upper : C.n ≤ 2 * (d + 2) := by
    exact_mod_cast (show (C.n : ℝ) ≤ 2 * ((d : ℝ) + 2) by linarith only [size.2, bound, d0])
  have lower : d + 2 ≤ 2 * C.n := by
    exact_mod_cast (show (d : ℝ) + 2 ≤ 2 * (C.n : ℝ) by
      linarith only [size.1, bound, show (4 : ℝ) ≤ d by exact_mod_cast hd])
  obtain ⟨g, onto, cap, count⟩ := Tight.groups C.H maxdeg upper
  obtain ⟨name, half⟩ := Tight.names (C.initial B) (fun _ => by unfold initial; omega)
    (min_le_right C.n (d + 2)) (by omega)
  exact ⟨⟨g, onto, cap, count, name, half⟩⟩

namespace FirstPlan

variable (p : C.FirstPlan B) (σ : Equiv.Perm (Fin (min C.n (d + 2))))

def color (x : Fin C.n) : Fin (d + 2) := p.name (σ (p.group x))

theorem proper (first : C.First B S w) (x y) (adj : G.Adj (C.inclusion x) (C.inclusion y)) :
    p.color σ x ≠ p.color σ y :=
  fun eq => p.group.valid (first.induced x y adj) (σ.injective (p.name.injective eq))

theorem input (first : C.First B S w)
    {Q : PartialTotalColoring G (Fin (d + 2))} (same : Q.edge = B.edge)
    (placed : ∀ x, Q.vertex (C.inclusion x) = p.color σ x)
    {u : V → Fin (d + 2)} (ok : ∀ x, Q.Free x (u x)) :
    (C.assign ok).FirstInput S w := by
  let D := C.assign ok
  have edges (c) : D.boundaryCount univ c = C.boundaryCount B univ c := by
    unfold AssignedCore.boundaryCount AssignedCore.hit boundaryCount hits
    rw [same]
    rfl
  have parity : D.initialParity = C.initial B := by
    ext c
    unfold AssignedCore.initialParity initial
    rw [edges]
    rfl
  have vertices (c) : D.vertices univ c = (univ.filter fun x => p.color σ x = c).card := by
    change (univ.filter fun x => Q.vertex (C.inclusion x) = c).card = _
    apply congrArg card
    apply filter_congr
    intro x _
    rw [placed]
  refine ⟨first.shape, ⟨first.equiv, first.maps⟩, ?_, ?_, ?_⟩
  · intro c
    rw [edges]
    exact first.boundary c
  · intro c
    rw [vertices]
    by_cases h : ∃ i, p.name (σ i) = c
    · obtain ⟨i, rfl⟩ := h
      apply (card_le_card _).trans (p.cap i)
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, σ.injective (p.name.injective (mem_filter.mp hx).2)⟩
    · have eq : (univ.filter fun x => p.color σ x = c) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x hx => h ⟨p.group x, (mem_filter.mp hx).2⟩
      simp [eq]
  · change (∑ c, D.initialParity c) ≤ 2 * ∑ c, if 0 < D.vertices univ c then D.initialParity c else 0
    rw [parity]
    apply p.half
    intro i
    obtain ⟨x, hx⟩ := p.onto (σ.symm i)
    rw [vertices]
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, by simp [color, hx]⟩⟩

end FirstPlan
end TotalColoring.Piece
