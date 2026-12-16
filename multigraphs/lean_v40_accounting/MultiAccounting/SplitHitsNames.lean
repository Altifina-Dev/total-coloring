import MultiInputs.Pad
import MultiMain.SharpPadded
import MultiRestriction.Hits

/-! Lift the issued names from the active-edge subtype. The original
vertices see exactly the retained physical names after the virtual
names are removed, even for an arbitrary subfamily. -/

namespace MultiTotal.Accounting

open Finset Graph TotalColoring.Host Restriction
open scoped Classical
noncomputable section

variable {V E I J : Type} {t : ℕ}

def lifts {A : Finset E} (M : Fin t → Finset ↥A) (c : Fin t) : Finset E :=
  (M c).map (Function.Embedding.subtype _)

theorem lifts_disjoint {A : Finset E} (M : Fin t → Finset ↥A)
    (dis : Pairwise fun i j => Disjoint (M i) (M j)) :
    Pairwise fun i j => Disjoint (lifts M i) (lifts M j) := by
  intro i j ne
  refine disjoint_left.mpr fun e hi hj => ?_
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
  obtain ⟨y,hy,eq⟩ := mem_map.mp hj
  have same : y = x := Subtype.ext eq
  exact disjoint_left.mp (dis ne) hx (same ▸ hy)

theorem push_star [DecidableEq E] {W : Type} (G : Graph V E) (A : Finset E)
    (f : V → W) (good : ∀ e ∈ A, f (G.a e) ≠ f (G.b e))
    (M : Fin t → Finset ↥A) (D : Finset E) (x : V)
    (iso : ∀ y, f y = f x → y = x) (c : Fin t) :
    ((G.push A f good).star (M c \ Padding.virtual A D) (f x)).card =
      (G.star (lifts M c \ D) x).card := by
  apply card_bij (fun e _ => e.val)
  · intro e he
    obtain ⟨hit,inc⟩ := (G.push A f good).mem_star.mp he
    obtain ⟨mem,off⟩ := mem_sdiff.mp hit
    exact G.mem_star.mpr ⟨mem_sdiff.mpr ⟨mem_map.mpr ⟨e,mem,rfl⟩,
      fun h => off (mem_filter.mpr ⟨mem_univ _,h⟩)⟩,(G.push_inc_iff A f good iso e).mp inc⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro e he
    obtain ⟨hit,inc⟩ := G.mem_star.mp he
    obtain ⟨mem,off⟩ := mem_sdiff.mp hit
    obtain ⟨z,hz,rfl⟩ := mem_map.mp mem
    exact ⟨z,(G.push A f good).mem_star.mpr ⟨mem_sdiff.mpr ⟨hz,
      fun h => off (mem_filter.mp h).2⟩,(G.push_inc_iff A f good iso z).mpr inc⟩,rfl⟩

variable {P : Parts I V} [Fintype V] [Fintype E] {N d : ℕ}
    (C : Grouping P J) (G : Graph V E) (Q : G.PadGraphs C.pads N d)

def actualNames (L : Finset ↥(G.activePad P C.K C.opp Q)) : Finset E :=
  (univ.filter fun e : G.keptEdges P => G.activeOriginal P C.K C.opp Q e ∈ L).map
    (Function.Embedding.subtype _)

theorem mem_actualNames (L : Finset ↥(G.activePad P C.K C.opp Q)) (e : E) :
    e ∈ actualNames C G Q L ↔
      ∃ h : e ∈ G.keptEdges P, G.activeOriginal P C.K C.opp Q ⟨e,h⟩ ∈ L := by
  constructor
  · intro he
    obtain ⟨⟨v,hv⟩,h,rfl⟩ := mem_map.mp he
    exact ⟨hv,(mem_filter.mp h).2⟩
  · rintro ⟨h,mem⟩
    exact mem_map.mpr ⟨⟨e,h⟩,mem_filter.mpr ⟨mem_univ _,mem⟩,rfl⟩

def boundaryHits (M : Fin t → Finset ↥(G.activePad P C.K C.opp Q)) (i : C.K) : ℝ :=
  hits G (fun c => actualNames C G Q (M c)) (P.part i.val)

theorem original_star [DecidableEq (G.padHost C.pads Q).EdgeType]
    (M : Fin t → Finset ↥(G.activePad P C.K C.opp Q)) (c : Fin t) (x : V) :
    ((G.padHost C.pads Q).star (lifts M c \ G.virt C.pads Q) (.inl x)).card =
      (G.star (actualNames C G Q (M c)) x).card := by
  symm
  rw [actualNames,Graph.star,filter_map,card_map]
  apply card_bij (fun e _ => (G.activeOriginal P C.K C.opp Q e).val)
  · intro e he
    simp only [mem_filter] at he
    obtain ⟨⟨_,h⟩,inc⟩ := he
    exact (G.padHost C.pads Q).mem_star.mpr
      ⟨mem_sdiff.mpr ⟨mem_map.mpr ⟨_,h,rfl⟩,
        G.virt_left C.pads Q _⟩,(G.activeOriginal_inc P C.K C.opp Q x e).mpr inc⟩
  · exact fun _ _ _ _ h => (G.activeOriginal P C.K C.opp Q).injective (Subtype.ext h)
  · intro e he
    obtain ⟨hit,inc⟩ := (G.padHost C.pads Q).mem_star.mp he
    obtain ⟨mem,off⟩ := mem_sdiff.mp hit
    have real : G.hostReal C.pads Q e := by
      by_contra no
      have step : e ∈ ((G.padHost C.pads Q).star (lifts M c \ G.virt C.pads Q)
          (.inl x)).filter (fun a => ¬ G.hostReal C.pads Q a) :=
        mem_filter.mpr ⟨he,no⟩
      rw [G.hostReal_complement] at step
      exact off (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp step).2⟩)
    obtain ⟨z,hz,rfl⟩ := mem_map.mp mem
    rcases z with ⟨(f | f) | f,hf⟩
    · let g : G.keptEdges P := ⟨f.val,(G.activePad_original P C.K C.opp Q f).mp hf⟩
      simp only [mem_filter]
      exact ⟨g,⟨⟨mem_univ _,hz⟩,
        (G.activeOriginal_inc P C.K C.opp Q x g).mp inc⟩,rfl⟩
    · exact (False.elim real)
    · exact (False.elim real)

end
end MultiTotal.Accounting
