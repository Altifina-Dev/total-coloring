import TotalColoring.StagesPortsCount
import TotalColoring.StagesIncidence
import TotalColoring.StagesHostSides

/-! Section 5. All selected edges out of a long side that miss the
short side are original edges or port edges. The blank vertices
contribute nothing, even after exchanges in other blocks. -/

namespace TotalColoring.Host.Parts

open Finset SimpleGraph Restore
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype I] [Fintype V] (P : Parts I V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {L : ℝ} {d : ℕ} (R : P.Rows G L d)
    (J : SimpleGraph (P.Vertex G L d))
    (allowed : ∀ x y, J.Adj x y → (P.host G R).Adj x y ∨
      ∃ j, across (P.longSet G L d j) (P.shortSet G L d j) (x, y))

include allowed

theorem outside_base (i : I) (x : P.Vertex G L d) (hx : x ∈ P.longSet G L d i)
    (y : P.Vertex G L d) (adj : J.Adj x y) (miss : y ∉ P.shortSet G L d i) :
    (P.base G L d).Adj x y := by
  have off (j : I) : ¬ across (P.longSet G L d j) (P.shortSet G L d j) (x, y) := by
    rintro (e | e)
    · have eq : i = j := by_contra fun ne =>
        Finset.disjoint_left.mp ((P.apart G L d).left ne) hx e.1
      subst j
      exact miss e.2
    · exact Finset.disjoint_left.mp ((P.apart G L d).sep i j) hx e.1
  rcases allowed x y adj with h | ⟨j, h⟩
  · exact ((P.base G L d).mem_neighborFinset x y).mp
      (P.host_cover G R i x (mem_union_left _ hx) y h (off i)).2
  · exact (off j h).elim

variable [DecidableEq (P.Vertex G L d)]

private theorem outside_real (i : I) (x : P.part i) :
    ((J.neighborFinset (.inl x.val) \ P.shortSet G L d i).card : ℝ) =
      ∑ y : V, if J.Adj (.inl x.val) (.inl y) then (1 : ℝ) else 0 := by
  have hx : Sum.inl x.val ∈ P.longSet G L d i :=
    (P.mem_longSet G i _).mpr ⟨.inl x, rfl⟩
  have eq : J.neighborFinset (.inl x.val) \ P.shortSet G L d i =
      (univ.filter fun y : V => J.Adj (.inl x.val) (.inl y)).map
        (.inl : V ↪ P.Vertex G L d) := by
    ext z
    rw [mem_sdiff, mem_neighborFinset, mem_map]
    constructor
    · rintro ⟨adj, miss⟩
      have base := P.outside_base G R J allowed i _ hx z adj miss
      rcases z with y | w
      · exact ⟨y, mem_filter.mpr ⟨mem_univ _, adj⟩, rfl⟩
      · exact False.elim base
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(mem_filter.mp hy).2, ?_⟩
      intro mem
      obtain ⟨v, eq⟩ := (P.mem_shortSet G i _).mp mem
      exact Sum.inl_ne_inr eq.symm
  rw [eq, card_map, sum_boole]

private theorem outside_port (i : I) (p : P.Port G d i) :
    ((J.neighborFinset (.inr (.inl ⟨i, p⟩)) \ P.shortSet G L d i).card : ℝ) =
      P.portMark G J ⟨i, p⟩ := by
  let x : P.Vertex G L d := .inr (.inl ⟨i, p⟩)
  let y : P.Vertex G L d := .inr (.inl (P.peer G ⟨i, p⟩))
  have hx : x ∈ P.longSet G L d i :=
    (P.mem_longSet G i _).mpr ⟨.inr (.inl p), rfl⟩
  have eq : J.neighborFinset x \ P.shortSet G L d i = ({y} : Finset _).filter (J.Adj x) := by
    ext z
    rw [mem_sdiff, mem_neighborFinset, mem_filter, mem_singleton]
    constructor
    · rintro ⟨adj, miss⟩
      have base := P.outside_base G R J allowed i _ hx z adj miss
      refine ⟨?_, adj⟩
      rcases z with z | q | v
      · exact False.elim base
      · exact congrArg (fun u : P.End G d => (.inr (.inl u) : P.Vertex G L d))
          (Eq.symm base)
      · exact False.elim base
    · rintro ⟨rfl, adj⟩
      refine ⟨adj, ?_⟩
      intro mem
      obtain ⟨v, eq⟩ := (P.mem_shortSet G i _).mp mem
      exact Sum.inl_ne_inr (Sum.inr.inj eq.symm)
  change ((J.neighborFinset x \ P.shortSet G L d i).card : ℝ) =
    if J.Adj x y then 1 else 0
  rw [eq, ← sum_boole, sum_singleton]

private theorem outside_blank (i : I) (b : P.Blank G L d i) :
    ((J.neighborFinset (.inr (.inr (.inl ⟨i, b⟩))) \ P.shortSet G L d i).card : ℝ) = 0 := by
  have hx : Sum.inr (.inr (.inl ⟨i, b⟩)) ∈ P.longSet G L d i :=
    (P.mem_longSet G i _).mpr ⟨.inr (.inr b), rfl⟩
  rw [Nat.cast_eq_zero, card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨adj, miss⟩ := mem_sdiff.mp hy
  exact P.outside_base G R J allowed i _ hx y ((J.mem_neighborFinset _ _).mp adj) miss

theorem outside_eq (i : I) :
    Stages.outside J (P.longSet G L d i) (P.shortSet G L d i) =
      P.boundaryCount G J i + P.portCount G J i := by
  rw [Stages.outside, longSet, sum_map, sum_map, Fintype.sum_sum_type, Fintype.sum_sum_type]
  let f (x : V) := ∑ y : V, if J.Adj (.inl x) (.inl y) then (1 : ℝ) else 0
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Eq.trans ?_ (sum_attach (P.part i) f)
    exact sum_congr rfl fun x _ => P.outside_real G R J allowed i x
  · rw [← add_zero (P.portCount G J i)]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact sum_congr rfl fun p _ => P.outside_port G R J allowed i p
    · exact sum_eq_zero fun b _ => P.outside_blank G R J allowed i b

end
end TotalColoring.Host.Parts
