import MultiTotalNext.Extraction
import MultiTotalNext.FirstShape

/-! An actual retained graph for each selected core. Its vertices and
edges are subtypes of the original sets, and its palette can be supplied
after the exterior coloring. -/

namespace MultiTotal.Graph.Selection

open Finset TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J q : ℕ} {α : ℕ → ℝ} {β γ : ℝ} {Y : Finset V}
    (P : G.Selection D n N J α β γ Y) (T : P.Tests)

def left (s : P.cores) : P.idx := ⟨(s,false),Or.inl rfl⟩

def L (s : P.cores) := (P.absorb T).enlarged G D (P.left s)
def R (s : P.cores) := (P.absorb T).enlarged G D (P.pair (P.left s))

def core (s : P.cores) (p : V → Finset (Fin q)) :=
  G.retain_shores (P.L T s) (P.R T s) p

omit [DecidableRel G.underlying.Adj] in
theorem side_R (s : P.cores) : P.part (P.pair (P.left s)) = (P.data s).side true :=
  P.pair_part (P.left s)

theorem left_sub (s : P.cores) : (P.data s).side false ⊆ P.L T s :=
  (P.absorb T).old_sub G D (P.left s)

theorem right_sub (s : P.cores) : (P.data s).side true ⊆ P.R T s :=
  (P.side_R s).symm.le.trans ((P.absorb T).old_sub G D (P.pair (P.left s)))

theorem nonempty (s : P.cores) :
    (P.L T s).Nonempty ∧ (P.R T s).Nonempty :=
  ⟨(card_pos.mp ((P.data s).positive false)).mono (P.left_sub T s),
    (card_pos.mp ((P.data s).positive true)).mono (P.right_sub T s)⟩

theorem original_vertices (s : P.cores) (skip : ¬ T.test s) :
    P.L T s = (P.data s).side false ∧ P.R T s = (P.data s).side true := by
  refine ⟨P.unchanged T (P.left s) skip,?_⟩
  have e : (P.pair (P.left s)).val.1 = s := P.pair_core (P.left s)
  exact (P.unchanged T (P.pair (P.left s)) (by rw [e]; exact skip)).trans (P.side_R s)

theorem type_walks (s : P.cores) (skip : ¬ T.test s) (p : V → Finset (Fin q)) :
    let C := P.data s
    let H := P.core T s p
    ∀ x y : H.vertices, H.shape.admissible x y →
      (H.shape.size:ℝ)^(C.L-1)/C.j ≤ H.graph.namedWalkCount C.L x y := by
  intro C H x y adm
  obtain ⟨l,r⟩ := P.original_vertices T s skip
  have eq : H.shape.size = C.m := by
    change (shoreShape (P.L T s) (P.R T s)).size = _
    rw [shore_size,l,r]
    rfl
  have verts : H.vertices = s.val := by
    change P.L T s ∪ P.R T s = _
    rw [l,r]
    exact C.total
  have edges : H.edges = G.across (C.side false) (C.side true) :=
    congrArg₂ G.across l r
  have ends := (admissible_shores (P.L T s) (P.R T s) x y).mp adm
  rw [eq]
  exact C.named_walks H verts edges x y (show x.val ∈ (P.data s).side false from l.le ends.1)
    (show y.val ∈ (P.data s).side true from r.le ends.2)

variable [Fintype V]

theorem same_or_apart (h : G.delta ≤ D) (dp : 0 < D) (s : P.cores) :
    P.L T s = P.R T s ∨ Disjoint (P.L T s) (P.R T s) := by
  by_cases e : P.left s = P.pair (P.left s)
  · exact Or.inl (congrArg ((P.absorb T).enlarged G D) e)
  · exact Or.inr ((P.absorb T).enlarged_disjoint h dp _ _ e)

theorem core_disjoint (h : G.delta ≤ D) (dp : 0 < D)
    {s t : P.cores} (diff : s ≠ t) :
    Disjoint (P.L T s ∪ P.R T s) (P.L T t ∪ P.R T t) := by
  have sep (i j : P.idx) (hi : i.val.1 = s) (hj : j.val.1 = t) :=
    (P.absorb T).enlarged_disjoint h dp i j
      (fun e => diff (hi.symm.trans ((congrArg (fun z : P.idx => z.val.1) e).trans hj)))
  have right (u : P.cores) : (P.pair (P.left u)).val.1 = u := P.pair_core (P.left u)
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨sep _ _ rfl rfl,sep _ _ rfl (right _)⟩,
      disjoint_union_right.mpr ⟨sep _ _ (right _) rfl,sep _ _ (right _) (right _)⟩⟩

end
end MultiTotal.Graph.Selection
