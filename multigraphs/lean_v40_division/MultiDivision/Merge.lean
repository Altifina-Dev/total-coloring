import MultiTotal.Balance
import MultiTotalNext.RoundSpanning

/-!
Combine the early matchings with a coloring of the remaining edge names.
This keeps both the individual colors and their incidences, even for
parallel edges.
-/

namespace MultiTotal.Bits

open Finset
open scoped Classical

theorem merge {V E C B : Type} [Fintype C] [DecidableEq E] (G : Graph V E)
    (R L : Finset E) (U : C → Finset E) (sub : ∀ c, U c ⊆ R)
    (rest : L = R \ univ.biUnion U) (one : ∀ c, G.Matching (U c))
    (sep : Pairwise fun i j => Disjoint (U i) (U j)) (M : (G.spanning L).Painting B) :
    ∃ A : (G.spanning R).Painting (C ⊕ B),
      (∀ (e : ↥R) c, A.color e = .inl c ↔ e.val ∈ U c) ∧
      (∀ (e : ↥R) c, A.color e = .inr c ↔ ∃ h : e.val ∈ L, M.color ⟨e.val,h⟩ = c) ∧
      (∀ x c, A.hit (.inl c) x ↔ (G.star (U c) x).Nonempty) ∧
      ∀ x c, A.hit (.inr c) x ↔ M.hit c x := by
  have remaining (e : E) : e ∈ L ↔ e ∈ R ∧ e ∉ univ.biUnion U := by
    rw [rest,mem_sdiff]
  have assign (e : ↥R) : ∃ a : C ⊕ B, (∀ c, a = .inl c ↔ e.val ∈ U c) ∧
      ∀ c, a = .inr c ↔ ∃ h : e.val ∈ L, M.color ⟨e.val,h⟩ = c := by
    by_cases h : e.val ∈ L
    · refine ⟨.inr (M.color ⟨e.val,h⟩),?_,?_⟩
      · exact fun c => iff_of_false Sum.inr_ne_inl fun hc =>
          ((remaining _).mp h).2 (mem_biUnion.mpr ⟨c,mem_univ _,hc⟩)
      · exact fun c => ⟨fun eq => ⟨h,Sum.inr.inj eq⟩,fun ⟨_,eq⟩ => congrArg Sum.inr eq⟩
    · have covered : e.val ∈ univ.biUnion U :=
        by_contra fun no => h ((remaining _).mpr ⟨e.property,no⟩)
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp covered
      refine ⟨.inl i,?_,?_⟩
      · intro c
        constructor
        · exact fun eq => Sum.inl.inj eq ▸ hi
        · intro hc
          exact congrArg Sum.inl (by_contra fun ne => disjoint_left.mp (sep ne) hi hc)
      · exact fun c => iff_of_false Sum.inl_ne_inr fun ⟨hl,_⟩ => h hl
  choose d early late using assign
  have proper {x} {e f : ↥R} (he : (G.spanning R).Inc x e) (hf : (G.spanning R).Inc x f)
      (eq : d e = d f) : e = f := by
    cases tag : d f with
    | inl c =>
      exact Subtype.ext (card_le_one.mp (one c x) e.val
        (G.mem_star.mpr ⟨(early e c).mp (eq.trans tag),he⟩) f.val
        (G.mem_star.mpr ⟨(early f c).mp tag,hf⟩))
    | inr c =>
      obtain ⟨a,ea⟩ := (late e c).mp (eq.trans tag)
      obtain ⟨b,fb⟩ := (late f c).mp tag
      have same : (⟨e.val,a⟩ : ↥L) = ⟨f.val,b⟩ := M.proper (v := x) he hf (ea.trans fb.symm)
      exact Subtype.ext (congrArg (fun z : ↥L => z.val) same)
  refine ⟨⟨d,proper⟩,early,late,?_,?_⟩
  · intro x c
    constructor
    · rintro ⟨e,hx,eq⟩
      exact ⟨e.val,G.mem_star.mpr ⟨(early e c).mp eq,hx⟩⟩
    · rintro ⟨e,he⟩
      obtain ⟨hc,hx⟩ := G.mem_star.mp he
      exact ⟨⟨e,sub c hc⟩,hx,(early _ c).mpr hc⟩
  · intro x c
    constructor
    · rintro ⟨e,hx,eq⟩
      obtain ⟨h,ec⟩ := (late e c).mp eq
      exact ⟨⟨e.val,h⟩,hx,ec⟩
    · rintro ⟨e,hx,ec⟩
      exact ⟨⟨e.val,((remaining _).mp e.property).1⟩,hx,(late _ c).mpr ⟨e.property,ec⟩⟩

end MultiTotal.Bits
