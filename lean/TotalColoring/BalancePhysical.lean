import TotalColoring.StagesTotals
import TotalColoring.KempeTotals

/-! Section 6. Remove auxiliary incidences from paired blocks before
balancing the early colors. The vertex type remains the full host.
On a paired part only the original boundary incidences survive. -/

namespace TotalColoring.Host.Parts

open Finset Round
open scoped Classical
noncomputable section

variable {V I : Type} (P : Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj]

def aux (L : ℝ) (d : ℕ) : P.Vertex G L d → Prop
  | .inl _ => False
  | .inr (.inl p) => P.opposite p.1 ≠ p.1
  | .inr (.inr (.inl b)) => P.opposite b.1 ≠ b.1
  | .inr (.inr (.inr z)) => P.opposite z.1 ≠ z.1

def strip (L : ℝ) (d : ℕ) (J : SimpleGraph (P.Vertex G L d)) :
    SimpleGraph (P.Vertex G L d) where
  Adj x y := J.Adj x y ∧ ¬ P.aux G L d x ∧ ¬ P.aux G L d y
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _ h := h.1.ne rfl

variable {L γ s : ℝ} {d r : ℕ}

theorem strip_adj (J : SimpleGraph (P.Vertex G L d)) (x y) :
    (P.strip G L d J).Adj x y ↔ J.Adj x y ∧ ¬ P.aux G L d x ∧ ¬ P.aux G L d y := Iff.rfl

theorem strip_original (J : SimpleGraph (P.Vertex G L d)) (x y : V) :
    (P.strip G L d J).Adj (.inl x) (.inl y) ↔ J.Adj (.inl x) (.inl y) :=
  ⟨fun h => h.1, fun h => ⟨h, id, id⟩⟩

theorem aux_short (i : I) (hi : P.opposite i ≠ i) (x : P.Vertex G L d)
    (hx : x ∈ P.shortSet G L d i) : P.aux G L d x := by
  obtain ⟨z, rfl⟩ := (P.mem_shortSet G i x).mp hx
  exact hi

theorem aux_away (x : P.Vertex G L d)
    (away : ∀ i, P.opposite i ≠ i → x ∉ univ.map (P.embed G L d i)) : ¬ P.aux G L d x := by
  intro h
  rcases x with v | ⟨i, p⟩ | ⟨i, b⟩ | ⟨i, z⟩
  · exact h
  · exact away i h (mem_map.mpr ⟨.inl (.inr (.inl p)), mem_univ _, rfl⟩)
  · exact away i h (mem_map.mpr ⟨.inl (.inr (.inr b)), mem_univ _, rfl⟩)
  · exact away i h (mem_map.mpr ⟨.inr z, mem_univ _, rfl⟩)

private theorem base_aux {x y : P.Vertex G L d} (e : (P.base G L d).Adj x y)
    (hy : P.aux G L d y) : P.aux G L d x := by
  rcases x with x | p | a <;> rcases y with y | q | b <;> try exact False.elim e
  · exact hy
  change P.peer G p = q at e
  subst q
  exact fun fixed => hy (congrArg P.opposite fixed)

variable [Fintype V] [Fintype I] {P G} {R : P.Rows G L d}
    {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    {T : Finset (Finset (P.Vertex G L d))} {J : Fin r → SimpleGraph (P.Vertex G L d)}
    (h : P.Classes G R Q T J γ s)

namespace Classes

def physical : Oriented.System.Classes (selected (fun c => P.strip G L d (J c))) (Fin r) where
  edge c := (P.strip G L d (J c)).Adj
  sub := fun {c _ _} e => ⟨c, e⟩
  symm e := e.symm
  unique := fun {c x y z} e f => h.thin c x y z e.1 f.1
  color := fun {_ _ x y} e f => by_contra fun ne =>
    SimpleGraph.disjoint_left.mp (h.sep ne) x y e.1 f.1

theorem physical_edge (c x y) : h.physical.edge c x y ↔ (P.strip G L d (J c)).Adj x y := Iff.rfl

theorem physical_covers : h.physical.covers := fun _ _ e => e

include h

theorem strip_host (c) : P.strip G L d (J c) ≤ P.host G R := by
  intro x y e
  rcases h.allowed c x y e.1 with old | ⟨_, i, hit | hit⟩
  · exact old
  · exact (e.2.2 (P.aux_short G i.val i.property y hit.2)).elim
  · exact (e.2.1 (P.aux_short G i.val i.property x hit.1)).elim

theorem strip_away (c) (x : P.Vertex G L d)
    (away : ∀ i, P.opposite i ≠ i → x ∉ univ.map (P.embed G L d i)) (y) (e : (J c).Adj x y) :
    (P.strip G L d (J c)).Adj x y := by
  have keep := P.aux_away G x away
  refine ⟨e, keep, ?_⟩
  intro hy
  rcases h.allowed c x y e with (base | virtual) | ⟨_, i, hit⟩
  · exact keep (P.base_aux G base hy)
  · obtain ⟨i, u, v, rfl, rfl, _⟩ := virtual
    have paired : P.opposite i ≠ i := by
      rcases v with (a | p | b) | z
      · exact False.elim hy
      · exact hy
      · exact hy
      · exact hy
    exact away i paired (mem_map.mpr ⟨u, mem_univ _, rfl⟩)
  · apply away i.val i.property
    rw [← P.both_sides]
    exact hit.elim (fun a => mem_union_left _ a.1) (fun b => mem_union_right _ b.1)

theorem physical_free (c) (x : P.Vertex G L d)
    (away : ∀ i, P.opposite i ≠ i → x ∉ univ.map (P.embed G L d i)) :
    h.physical.free c x ↔ Round.free (J c) x :=
  ⟨fun free y e => free y (h.strip_away c x away y e), fun free y e => free y e.1⟩

theorem physical_paired (c) (i : I) (hi : P.opposite i ≠ i) (x : V) (hx : x ∈ P.part i) :
    ¬ h.physical.free c (.inl x) ↔ ∃ y : V, (J c).Adj (.inl x) (.inl y) := by
  constructor
  · intro hit
    obtain ⟨y, adj⟩ := not_forall.mp hit
    have e := not_not.mp adj
    have long : Sum.inl x ∈ P.longSet G L d i := (P.mem_longSet G i _).mpr ⟨.inl ⟨x, hx⟩, rfl⟩
    have base := P.outside_base G R (J c) (h.edges c) i _ long y e.1
      (fun short => e.2.2 (P.aux_short G i hi y short))
    rcases y with y | w
    · exact ⟨y, e.1⟩
    · exact False.elim base
  · rintro ⟨y, adj⟩ free
    exact free (.inl y) ((P.strip_original G _ x y).mpr adj)

theorem physical_count (c) (i : I) (hi : P.opposite i ≠ i) :
    h.physical.count c ((P.part i).map (.inl : V ↪ P.Vertex G L d)) =
      P.boundaryCount G (J c) i := by
  rw [Oriented.System.Classes.count, ← sum_boole, sum_map, boundaryCount]
  apply sum_congr rfl
  intro x hx
  change (if ¬h.physical.free c (.inl x) then (1 : ℝ) else 0) = _
  by_cases hit : ∃ y : V, (J c).Adj (.inl x) (.inl y)
  · rw [ite_eq_left ((h.physical_paired c i hi x hx).mpr hit)]
    obtain ⟨y, hy⟩ := hit
    rw [sum_eq_single y]
    · rw [ite_eq_left hy]
    · intro z _ ne
      exact ite_eq_right fun hz => ne (Sum.inl.inj (h.thin c _ _ _ hz hy))
    · exact fun miss => (miss (mem_univ _)).elim
  · rw [ite_eq_right (mt (h.physical_paired c i hi x hx).mp hit)]
    exact (sum_eq_zero fun y _ => ite_eq_right (not_exists.mp hit y)).symm

end Classes
end
end TotalColoring.Host.Parts
