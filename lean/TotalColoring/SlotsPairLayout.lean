import TotalColoring.SlotsLayout
import TotalColoring.SlotsTightPair

/-! A tight bipartite piece contributes two parts to the simultaneous
assignment. The retained graph uses only edges across the two parts. -/

namespace TotalColoring.Piece.TightPair

open Conformability SimpleGraph Finset Overfull Tight
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d p J : ℕ} {a : CoreAllowances}
    {B : Paint G d} {C : Piece G} {w u L : ℝ} (b : C.TightPair B a w p)

def side : Bool → Finset (Fin C.n)
  | false => b.X
  | true => b.Y

structure Contacts (u : ℝ) : Prop where
  total : let _ := C.adj
          ∀ i, ((b.side i).card : ℝ) * d - 100 * w * (d : ℝ)^2 ≤
            ∑ x ∈ b.side i, (C.H.degree x : ℝ)
  old : ∀ i c, ((((b.side i).image fun x => C.inclusion x).filter
    fun v => B.adjacentColor v c).card : ℝ) ≤ (1 - u / 2) * d

omit [Fintype V] in
theorem side_size (i) : |(Fintype.card ↥(b.side i) : ℝ) - d| ≤ 100 * w * d := by
  have cmp : min b.X.card b.Y.card ≤ (b.side i).card ∧
      (b.side i).card ≤ max b.X.card b.Y.card := by
    cases i
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  have low := b.lower.trans (Nat.cast_le.mpr cmp.1)
  have high := (Nat.cast_le.mpr cmp.2).trans b.upper
  rw [Fintype.card_coe]
  exact abs_le.mpr ⟨by linarith only [low], by linarith only [high]⟩

theorem layout [DecidableRel G.Adj] (contact : b.Contacts u)
    (h : PlacementScale d (p + 6) a.μ u w)
    (reg : G.IsRegularOfDegree d) (hd : 100 ≤ d)
    (blank : ∀ e, B.edge (C.inclusion.toLineGraphEmbedding e) = none)
    (empty : ∀ x, B.vertex (C.inclusion x) = none) :
    Nonempty (C.Layout B a.μ u w (p + 6) (fun Q =>
      ∀ {g : V → Fin (d + 2)} (ok : ∀ x, Q.Free x (g x)), (C.assign ok).BipartiteInput a L J)) := by
  obtain ⟨t⟩ := b.plan hd
  have fits : (CoreShape.bipartite b.X b.Y).fits C.H := b.shape ▸ C.fits
  let X : Bool → Type := fun i => ↥(b.side i)
  let F : (Σ i, X i) → Finset V := fun r => {C.inclusion r.2.val}
  let names : ∀ i, X i → Fin (d + 2) := fun i => by
    cases i
    · exact t.left
    · exact t.right
  have separate (i j : Bool) (x : X i) (y : X j) (eq : x.val = y.val) : i = j := by
    cases i <;> cases j
    · rfl
    · exact (disjoint_left.mp fits.1 x.property (eq.symm ▸ y.property)).elim
    · exact (disjoint_left.mp fits.1 y.property (eq ▸ x.property)).elim
    · rfl
  have across (x y) (adj : C.H.Adj x y) (i j) (hx : x ∈ b.side i) (hy : y ∈ b.side j) : i ≠ j := by
    rintro rfl
    rcases fits.2.2 x y adj with m | m
    · cases i
      · exact disjoint_left.mp fits.1 hy m.2
      · exact disjoint_left.mp fits.1 m.1 hx
    · cases i
      · exact disjoint_left.mp fits.1 hx m.1
      · exact disjoint_left.mp fits.1 m.2 hy
  have parts (i) : part F i = (b.side i).image (fun x => C.inclusion x) := by
    ext v
    constructor
    · intro hv
      obtain ⟨x, _, eq⟩ := mem_biUnion.mp hv
      exact mem_image.mpr ⟨x.val, x.property, (mem_singleton.mp eq).symm⟩
    · intro hv
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
      exact mem_biUnion.mpr ⟨⟨x, hx⟩, mem_univ _, mem_singleton_self _⟩
  refine ⟨⟨Bool, inferInstance, X, fun i => inferInstanceAs (Fintype ↥(b.side i)), F, names,
    ?_, ?_, ?_, ?_, ?_, b.side_size, ?_, ?_, ?_⟩⟩
  · intro v
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨r.2.val, (mem_singleton.mp hr).symm⟩
    · rintro ⟨x, rfl⟩
      rcases mem_union.mp (show x ∈ b.X ∪ b.Y by rw [fits.2.1]; exact mem_univ _) with hx | hx
      · exact ⟨⟨false, ⟨x, hx⟩⟩, mem_singleton_self _⟩
      · exact ⟨⟨true, ⟨x, hx⟩⟩, mem_singleton_self _⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ v hx hy
    have eq : x.val = y.val := C.inclusion.injective
      ((mem_singleton.mp hx).symm.trans (mem_singleton.mp hy))
    obtain rfl := separate i j x y eq
    exact congrArg (Sigma.mk i) (Subtype.ext eq)
  · intro r
    simp [F]
  · intro r x y hx hy
    exact fun adj => adj.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
  · rintro ⟨i, x⟩ ⟨j, y⟩ z v hx hy adj
    have ex : z = x.val := C.inclusion.injective (mem_singleton.mp hx)
    have ey : v = y.val := C.inclusion.injective (mem_singleton.mp hy)
    subst z v
    have ne := across _ _ adj i j x.property y.property
    right
    cases i <;> cases j
    · exact (ne rfl).elim
    · exact t.apart
    · exact fun a b => (t.apart b a).symm
    · exact (ne rfl).elim
  · intro _ i
    cases i
    · exact t.capLeft
    · exact t.capRight
  · intro _ i
    rw [parts]
    refine B.partBounds_of_piece C _ reg blank empty (fun x _ => b.degree x)
      (contact.total i) ?_ (contact.old i)
    intro c
    have wd := mul_nonneg b.nonneg (Nat.cast_nonneg (α := ℝ) d)
    have hit : (C.boundaryCount B (b.side i) c : ℝ) + 2 * ((p : ℝ) + 6) + p ≤ w * d := by
      cases i
      · exact b.left c
      · exact b.right c
    linarith only [hit, wd, h.large, Nat.cast_nonneg (α := ℝ) p]
  · intro f Q same placed g ok
    apply t.input (f false) (f true) same _ _ ok
    · exact fun x => placed ⟨false, x⟩ (C.inclusion x.val) (mem_singleton_self _)
    · exact fun y => placed ⟨true, y⟩ (C.inclusion y.val) (mem_singleton_self _)

end TotalColoring.Piece.TightPair
