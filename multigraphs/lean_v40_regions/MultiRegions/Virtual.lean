import MultiRegions.Base
import MultiGrouped.VirtualActual

/-! All surviving virtual names lie in ordinary padding. There the
original kept degrees are unchanged on restricting to ungrouped
parts, and no virtual edge has been lost. -/

namespace MultiTotal.Regions

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

private theorem star_add {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    (G : Graph V E) (P : Parts I V) {N d : ℕ} (Q : G.PadGraphs P N d)
    (x : G.PadVertex P N d) :
    (G.nonvirtual P N d).deg x + ((G.padHost P Q).star (G.virt P Q) x).card =
      (G.padHost P Q).deg x := by
  rw [← G.virt_compl_card P Q x]
  exact Factor.star_sub _ (subset_univ _) _

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E]
    (C : Grouping P J) (G : Graph V E) {N d : ℕ} (Q : G.PadGraphs C.pads N d)

local notation "H" => G.padHost C.pads Q
local notation "U" => G.padEmbed C.pads N d
local notation "Z" => G.virt C.pads Q
local notation "T" => vertices C G N d
local notation "M" => expanded C G Q

theorem virtual : virtualNames C G Q ⊆ reserved C G Q univ :=
  select_mono (activeGraph C G Q) T (subset_univ _)

theorem mem_virtual (e : Edge (activeGraph C G Q) T E) :
    e ∈ virtualNames C G Q ↔ ∃ z : ↥(ground C G Q), z.val.val ∈ Z ∧ e = .inl z := by
  rw [virtualNames,reserved,selected]
  simp only [mem_filter,mem_univ,true_and]

variable (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))

include pads in
private theorem virtual_live {e : (H).EdgeType} (he : e ∈ Z)
    (a : Stage.keepVertex G C.pads ((H).a e)) (b : Stage.keepVertex G C.pads ((H).b e)) :
    (H).a e ∈ Stage.live G C.pads N d ∧ (H).b e ∈ Stage.live G C.pads N d := by
  have off : e ∉ (univ.filter fun f : (H).EdgeType => f.isLeft) := by
    rcases e with f | f
    · exact (G.virt_left C.pads Q _ he).elim
    · simp
  have no (i : C.K) (ne : C.pads.opposite i ≠ i) :
      (H).a e ∉ padSet U i ∧ (H).b e ∉ padSet U i := by
    obtain ⟨l,r⟩ := Stage.padded_opposite U (G.nonvirtual C.pads N d) Q
      (G.padEmbed_sep C.pads N d) pads i (D := univ) (B := univ.filter fun f => f.isLeft)
      (fun f hf left => mem_filter.mpr ⟨hf,left⟩) e (mem_univ _) off
    have na : (H).a e ∉ padSide U (i,false) :=
      fun ha => Stage.short_deleted G C.pads ne ha a
    have nb : (H).b e ∉ padSide U (i,false) :=
      fun hb => Stage.short_deleted G C.pads ne hb b
    rw [Stage.padSet_union]
    exact ⟨fun h => (mem_union.mp h).elim (fun ha => nb (l.mp ha)) na,
      fun h => (mem_union.mp h).elim (fun hb => na (r.mpr hb)) nb⟩
  exact ⟨(Stage.mem_live G C.pads).mpr fun i hi => by_contra fun ne => (no i ne).1 hi,
    (Stage.mem_live G C.pads).mpr fun i hi => by_contra fun ne => (no i ne).2 hi⟩

variable [DecidableEq V]

include pads in
theorem virtual_ends (e : Edge (activeGraph C G Q) T E) (he : e ∈ virtualNames C G Q) :
    (M).a e ∈ ordinary C G N d ∧ (M).b e ∈ ordinary C G N d := by
  obtain ⟨z,hz,rfl⟩ := (mem_virtual C G Q e).mp he
  obtain ⟨a,b⟩ := (mem_kept _ _ _).mp z.property
  obtain ⟨l,r⟩ := virtual_live C G Q pads hz
    ((mem_vertices _ _ _ _ _).mp a) ((mem_vertices _ _ _ _ _).mp b)
  obtain ⟨x,y⟩ := G.virt_ends C.pads Q hz
  exact ⟨(mem_ordinary C G _).mpr ⟨(mem_live C G N d _).mpr
    ⟨l,((C.pad_inner G _).mp x).1⟩,x⟩,(mem_ordinary C G _).mpr
      ⟨(mem_live C G N d _).mpr ⟨r,((C.pad_inner G _).mp y).1⟩,y⟩⟩

include pads in
theorem virtual_star (x : ↥T) (hx : x ∈ live C G N d) :
    ((M).star (virtualNames C G Q) x).card = ((H).star Z x.val).card := by
  rw [virtualNames,reserved,star_card]
  apply card_bij (fun e _ => e.val)
  · intro e he
    obtain ⟨mem,inc⟩ := (activeGraph C G Q).mem_star.mp he
    exact (H).mem_star.mpr ⟨(mem_filter.mp ((mem_keepSet _ _ _ _).mp mem).1).2,inc⟩
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · intro e he
    obtain ⟨mem,inc⟩ := (H).mem_star.mp he
    have act : e ∈ G.activePad P C.K C.opp Q := by
      rcases e with f | f
      · exact (G.virt_left C.pads Q _ mem).elim
      · exact G.activePad_virtual P C.K C.opp Q f
    let a : ↥(G.activePad P C.K C.opp Q) := ⟨e,act⟩
    exact ⟨a,(activeGraph C G Q).mem_star.mpr ⟨(mem_keepSet _ _ _ _).mpr
      ⟨mem_filter.mpr ⟨mem_univ _,mem⟩,stays Q pads x hx a inc⟩,inc⟩,rfl⟩

omit [DecidableEq V] in
private theorem other (large : 10 ≤ d)
    (cap : ∀ i : ↥C.K, C.pads.opposite i = i → ∀ x ∈ P.part i.val,
      ((G.star (G.keptEdges P) x).card:ℝ) ≤ d/10)
    (v : G.PadVertex C.pads N d) (live : v ∈ Stage.live G C.pads N d)
    (inside : v ∈ inner U univ) :
    ((G.nonvirtual C.pads N d).deg v:ℝ) ≤ d/10 := by
  obtain ⟨i,u,rfl⟩ := (inner_univ_iff U v).mp inside
  have fixed := (Stage.mem_live G C.pads).mp live i (mem_map.mpr ⟨u,mem_univ _,rfl⟩)
  rcases u with u | z
  · rw [G.nonvirtual_long]
    rcases u with x | p | b
    · have eq := G.star_subParts P C.K C.opp x.val
        (fun j out mem => out ((P.unique x.property mem) ▸ i.property))
      exact (congrArg (fun S : Finset E => (S.card:ℝ)) eq.symm).trans_le
        (cap i fixed x.val x.property)
    · rw [padDemand,Nat.cast_one]
      linarith only [show (10:ℝ) ≤ d by exact_mod_cast large]
    · rw [padDemand,Nat.cast_zero]
      positivity
  · rw [G.nonvirtual_short,Nat.cast_zero]
    positivity

include pads in
theorem padding (reg : ∀ x, (H).deg x = d) (large : 10 ≤ d)
    (cap : ∀ i : ↥C.K, C.pads.opposite i = i → ∀ x ∈ P.part i.val,
      ((G.star (G.keptEdges P) x).card:ℝ) ≤ d/10)
    (x : ↥T) (hx : x ∈ ordinary C G N d) :
    0.9*(d:ℝ) ≤ ((M).star (virtualNames C G Q) x).card := by
  obtain ⟨vis,inside⟩ := (mem_ordinary C G x).mp hx
  have bound := other C G large cap x.val ((mem_live C G N d x).mp vis).1 inside
  rw [virtual_star C G Q pads x vis]
  have sum := star_add G C.pads Q x.val
  have eq := congrArg (Nat.cast : ℕ → ℝ) (sum.trans (reg x.val))
  rw [Nat.cast_add] at eq
  linarith only [bound,eq]

include pads in
theorem padding_of_bounds (reg : ∀ x, (H).deg x = d) (large : 10 ≤ d)
    (origReg : ∀ x, G.deg x = d) (bounds : G.PadBounds P N d) :
    ∀ x ∈ ordinary C G N d, 0.9*(d:ℝ) ≤ ((M).star (virtualNames C G Q) x).card := by
  refine padding C G Q pads reg large ?_
  intro i _ x hx
  exact (G.kept_cap P origReg bounds hx).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by norm_num) (by norm_num))

end
end MultiTotal.Regions
