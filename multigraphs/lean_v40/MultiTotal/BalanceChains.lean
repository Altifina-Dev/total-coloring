import MultiTotal.Numbers
import TotalColoring.BalancePart
import TotalColoring.BalancePair

/-!
# Two-color swaps on named edges

Use the abstract endpoint pairing of v66. The simple graph below records
connectivity only. Even two parallel edges carrying the two chosen colors
stay distinct in the coloring, and both are switched together.
-/

namespace MultiTotal.Graph

open Finset TotalColoring.Kempe
open scoped Classical
open private two_sets from TotalColoring.KempeGraph
open private loose_mem from TotalColoring.KempeSingle
noncomputable section

variable {V E C : Type} {G : Graph V E}

structure Painting (G : Graph V E) (C : Type) where
  color : E → C
  proper : ∀ {v : V} {e f : E}, G.Inc v e → G.Inc v f → color e = color f → e = f

namespace Painting

variable (A : G.Painting C) (a b : C)

def hit (i : C) (x : V) := ∃ e, G.Inc x e ∧ A.color e = i

def coverage (S : Finset V) (i : C) := (S.filter (A.hit i)).card

def line (i : C) (x y : V) :=
  ∃ e, A.color e = i ∧ G.Inc x e ∧ G.Inc y e ∧ x ≠ y

private theorem line_symm {i : C} {x y : V} (h : A.line i x y) : A.line i y x := by
  obtain ⟨e, hi, hx, hy, ne⟩ := h
  exact ⟨e, hi, hy, hx, ne.symm⟩

private theorem line_hit {i : C} {x y : V} (h : A.line i x y) : A.hit i x := by
  obtain ⟨e, hi, hx, _⟩ := h
  exact ⟨e, hx, hi⟩

private theorem unique {i : C} {x y z : V} (hy : A.line i x y) (hz : A.line i x z) :
    y = z := by
  obtain ⟨e, he, hx, ey, ny⟩ := hy
  obtain ⟨f, hf, fx, fz, nz⟩ := hz
  have eq := A.proper hx fx (he.trans hf.symm)
  subst f
  grind [Inc]

def nodePerm (a b : C) (t : V → Prop) (x : V) : Equiv.Perm C :=
  if t x then Equiv.swap a b else Equiv.refl C

theorem switch (t : V → Prop)
    (same : ∀ {x y}, A.line a x y ∨ A.line b x y → (t x ↔ t y)) :
    ∃ B : G.Painting C,
      (∀ e, B.color e = nodePerm a b t (G.a e) (A.color e)) ∧
      B.hit a = exchange (A.hit a) (A.hit b) t ∧
      B.hit b = exchange (A.hit b) (A.hit a) t ∧
      ∀ i, i ≠ a → i ≠ b → B.hit i = A.hit i := by
  let c (e : E) := nodePerm a b t (G.a e) (A.color e)
  have local_eq {v : V} {e : E} (h : G.Inc v e) :
      c e = nodePerm a b t v (A.color e) := by
    rcases h with rfl | rfl
    · rfl
    · have act {i : C} (hi : A.color e = i) : A.line i (G.a e) (G.b e) :=
        ⟨e, hi, Or.inl rfl, Or.inr rfl, G.ne e⟩
      by_cases ha : A.color e = a
      · simp only [c, nodePerm, same (Or.inl (act ha))]
      by_cases hb : A.color e = b
      · simp only [c, nodePerm, same (Or.inr (act hb))]
      unfold c nodePerm
      split <;> split <;> simp [Equiv.swap_apply_of_ne_of_ne ha hb]
  have ok {v : V} {e f : E} (he : G.Inc v e) (hf : G.Inc v f) (eq : c e = c f) : e = f := by
    rw [local_eq he, local_eq hf] at eq
    exact A.proper he hf ((nodePerm a b t v).injective eq)
  let B : G.Painting C := ⟨c, ok⟩
  have atNode (i : C) (x : V) : B.hit i x = A.hit ((nodePerm a b t x).symm i) x := by
    apply propext
    apply exists_congr
    intro e
    apply and_congr_right
    intro he
    change c e = i ↔ _
    rw [local_eq he, Equiv.eq_symm_apply]
  refine ⟨B, fun _ => rfl, ?_, ?_, ?_⟩
  · funext x
    rw [atNode]
    by_cases h : t x <;> simp [nodePerm, exchange, h]
  · funext x
    rw [atNode]
    by_cases h : t x <;> simp [nodePerm, exchange, h]
  · intro i ha hb
    funext x
    rw [atNode]
    by_cases h : t x <;> simp [nodePerm, h, Equiv.swap_apply_of_ne_of_ne ha hb]

variable {parts : Finset (Finset V)} {flip : V → Prop}
    (H : Pairing parts (signed flip (A.hit a)) (signed flip (A.hit b)))

def joined : SimpleGraph V where
  Adj x y := A.line a x y ∨ A.line b x y ∨ H.R x y
  symm.symm _ _ h := h.imp A.line_symm (Or.imp A.line_symm H.symm)
  loopless.irrefl _ h := by
    rcases h with ⟨_, _, _, _, ne⟩ | ⟨_, _, _, _, ne⟩ | hp
    · exact ne rfl
    · exact ne rfl
    · rcases H.opposite hp with p | p <;> exact p.1.2 p.2.1

private theorem pure {x : V}
    (h : (signed flip (A.hit a) x ∧ ¬signed flip (A.hit b) x) ∨
      (signed flip (A.hit b) x ∧ ¬signed flip (A.hit a) x)) :
    A.hit a x ↔ ¬A.hit b x := by
  apply (signed_pure flip (A.hit a) (A.hit b) x).mp
  grind

private theorem one (x : V) (p : A.hit a x ↔ ¬A.hit b x) (y z : V)
    (hy : A.line a x y ∨ A.line b x y) (hz : A.line a x z ∨ A.line b x z) : y = z := by
  rcases hy with ay | by' <;> rcases hz with az | bz
  · exact A.unique ay az
  · exact (p.mp (A.line_hit ay) (A.line_hit bz)).elim
  · exact (p.mp (A.line_hit az) (A.line_hit by')).elim
  · exact A.unique by' bz

variable [Fintype V]

private theorem low (x : V) : (A.joined a b H).degree x ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases paired : ∃ y, H.R x y
  · obtain ⟨y, hy⟩ := paired
    have p := A.pure a b ((H.opposite hy).imp And.left And.left)
    refine two_sets _ (fun z => A.line a x z ∨ A.line b x z) (H.R x)
      (A.one a b x p) (fun _ _ => H.unique) ?_
    intro z hz
    rw [SimpleGraph.mem_neighborFinset] at hz
    exact or_assoc.mpr hz
  · refine two_sets _ (A.line a x) (A.line b x) (fun _ _ => A.unique) (fun _ _ => A.unique) ?_
    intro z hz
    rw [SimpleGraph.mem_neighborFinset] at hz
    have h : A.line a x z ∨ A.line b x z ∨ H.R x z := hz
    exact h.imp_right fun h' => h'.resolve_right fun r => paired ⟨z, r⟩

/-- Every group contains at most two unpaired ends, including those
outside the parts. -/
theorem ends (k : (A.joined a b H).ConnectedComponent) :
    (univ.filter fun x => (A.joined a b H).connectedComponentMk x = k ∧
      (A.hit a x ↔ ¬A.hit b x) ∧ ¬∃ y, H.R x y).card ≤ 2 := by
  refine le_trans (card_le_card ?_) (ends_le _ (A.low a b H) k)
  intro x hx
  obtain ⟨hu, eq, p, no⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hu, eq, ?_⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have line (y : V) (hy : y ∈ (A.joined a b H).neighborFinset x) :
      A.line a x y ∨ A.line b x y := by
    rw [SimpleGraph.mem_neighborFinset] at hy
    have h : A.line a x y ∨ A.line b x y ∨ H.R x y := hy
    exact h.imp_right fun h' => h'.resolve_right fun r => no ⟨y, r⟩
  exact card_le_one.mpr fun y hy z hz => A.one a b x p y z (line y hy) (line z hz)

theorem loose_le (k : (A.joined a b H).ConnectedComponent) (S : Finset V) :
    (H.loose (fun x => (A.joined a b H).connectedComponentMk x = k) S).card ≤ 2 := by
  apply le_trans _ (A.ends a b H k)
  apply card_le_card
  intro x hx
  obtain ⟨_, eq, p, no⟩ := loose_mem hx
  exact mem_filter.mpr ⟨mem_univ _, eq, A.pure a b p, no⟩

end Painting
end
end MultiTotal.Graph
