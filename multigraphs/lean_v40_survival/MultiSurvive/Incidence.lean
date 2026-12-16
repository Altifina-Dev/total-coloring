import MultiSurvive.Discard
import MultiLate.Translate
import MultiGroup.Names

/-! No boundary names are lost when removing the padding. At each
selected vertex, all remaining incidences are in the original graph. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk
open scoped Classical
noncomputable section

variable {V E I J : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N : ℕ} (Q : G.PadGraphs P N d)

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)
local notation "f" => original G P N d
local notation "D₀" => narrow (H) (X) (univ.filter fun e => Sum.isLeft e)

variable (W : J → Finset (↥(active G P N d)))
    (Y : Finset (↥((G.padHost P Q).inside (active G P N d))))

local notation "D" => discard G P Q W Y

theorem translate_discard : translate G P Q (D) = translate G P Q Y := by
  refine Subset.antisymm (translate_mono _ _ _ (discard_sub G P Q W Y)) ?_
  intro e he
  obtain ⟨h,hh⟩ := (mem_translate G P Q).mp he
  exact (mem_translate G P Q).mpr ⟨h,real_discard G P Q W hh trivial⟩

theorem selected_star {l : J} {x : V} (hx : (f) x ∈ W l) :
    ((H₀).star (D) ((f) x)).card = (G.star (translate G P Q Y) x).card := by
  rw [← translate_discard G P Q W Y,translate_star]
  apply congrArg Finset.card
  ext e
  simp only [Graph.mem_star,mem_inter]
  refine ⟨fun h => ⟨⟨h.1,?_⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have real := discard_at G P Q h.1 hx h.2
  apply (mem_narrow _ _).mpr
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  generalize e.val = a at real ⊢
  rcases a with a | a
  · rfl
  · exact real.elim

theorem selected_total {l : J} {U : Finset V} (sub : U.map (f) ⊆ W l) :
    Group.incidences (H₀) (D) (U.map (f)) = hits G U (translate G P Q Y) := by
  rw [Group.incidences,sum_map]
  exact sum_congr rfl fun x hx => selected_star G P Q W Y (sub (mem_map.mpr ⟨x,hx,rfl⟩))

theorem ordinary_clear {l : J} {i : I} (fix : P.opposite i = i)
    (sub : (P.part i).map (f) ⊆ W l) [DecidableEq (H₀).EdgeType] :
    (H₀).inside ((P.part i).map (f)) ∩ (D) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
  obtain ⟨inside,keep⟩ := mem_inter.mp he
  obtain ⟨ha,hb⟩ := (mem_filter.mp inside).2
  have real := discard_at G P Q keep (sub ha) (.inl rfl)
  obtain ⟨a,eq⟩ : ∃ a : G.keptEdges P, e = activeName G P Q a := by
    obtain ⟨a,h⟩ : ∃ a : G.keptEdges P, e.val = .inl (.inl a) := by
      generalize e.val = t at real ⊢
      rcases t with (a | a) | a
      · exact ⟨a,rfl⟩
      · exact real.elim
      · exact real.elim
    exact ⟨a,Subtype.ext h⟩
  rw [eq] at ha hb
  have all : ∀ b, a.val ∉ G.retainedPart P b := by
    simpa only [Graph.keptEdges,mem_filter,mem_univ,true_and] using a.property
  have off := all i
  rw [G.retained_ordinary P i fix] at off
  apply off
  change (f) (G.a a.val) ∈ (P.part i).map (f) at ha
  change (f) (G.b a.val) ∈ (P.part i).map (f) at hb
  rw [mem_map'] at ha hb
  exact mem_filter.mpr ⟨mem_univ _,ha,hb⟩

end
end MultiTotal.Stage
