import MultiGrouped.PlanReserve

/-! Initial plan for Proposition 14.3. The same choice of home
both supplies the cut tests and reserves edges into a single shore. -/

namespace MultiTotal.Division.Sites

open Finset Distribution
open private MultiTotal.Division.pick_home from MultiFactors.Home
open scoped Classical

variable {V E J : Type} {p D μ : ℕ} (S : Sites V J) (G : Graph V E)

private theorem counted {P : Plan G J p} (real : ∀ e, P.realEdge e)
    {x : V} {e : E} (inc : G.Inc x e) (t : CellTest V J)
    (test : t.forward P.X P.W P.cell P.side x (G.other x e)) :
    cellMatch G P.X P.W P.cell P.side P.realEdge t e := by
  refine ⟨real e, ?_⟩
  by_cases a : G.a e = x
  · left
    simpa [Graph.other, a] using test
  · right
    have b : G.b e = x := Or.resolve_left inc a
    simpa [Graph.other, a, b] using test

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem plan (lab : V → E → Fin p → Bool) (dp : 0 < D) (mp : 0 < μ) :
    ∃ P : Plan G J p, S.Planned G lab D μ P := by
  let W := high S.exterior (S.loads G) D μ
  have sub : W ⊆ S.exterior := high_sub _ _ _ _
  choose home shore both lead using
    MultiTotal.Division.pick_home S.exterior (S.loads G) D μ dp mp
  obtain ⟨P, hw, reg, labels, real, cell, side, choice, bags⟩ :=
    S.reserve_plan G lab W sub home shore
  have outer : P.W ⊆ S.exterior := hw.symm ▸ sub
  have rep {y : V} {i : J} (hi : S.ix y = some i) :
      y ∉ P.X ∧ y ∉ P.W ∧ P.cell y = some i := by
    have away : y ∉ P.X ∪ P.W := by simp [reg, hi]
    obtain ⟨a,b⟩ := not_or.mp (mt mem_union.mpr away)
    exact ⟨a,b,(cell y b).trans hi⟩
  refine ⟨P, reg, outer, ?_, cell, side, labels, real, ?_, ?_, ?_, ?_⟩
  · intro i b
    ext x
    simp only [Frame.part, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨out, hi, hb⟩
      exact ⟨(cell x out).symm.trans hi, (side x out).symm.trans hb⟩
    · rintro ⟨hi, hb⟩
      obtain ⟨_,out,cc⟩ := rep hi
      exact ⟨out,cc,(side x out).trans hb⟩
  · intro I few x hx ext
    rw [S.links_groups]
    have low : x ∉ W := hw ▸ disjoint_left.mp P.sep hx
    exact (low_links _ _ D μ x ext low I few).le
  · intro x hx
    have hx' : x ∈ W := hw ▸ hx
    obtain ⟨_,I,_,many⟩ := mem_filter.mp hx'
    rw [← S.links_groups G, links_star] at many
    refine (le_div_iff₀ (by positivity)).mpr (many.trans (Nat.cast_le.mpr (card_le_card ?_)))
    intro e he
    simp only [mem_filter] at he
    obtain ⟨star, hit⟩ := he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hit
    obtain ⟨a,b,_⟩ := rep (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, counted G real (G.mem_star.mp star).2
      (.reps x) ⟨rfl, Or.inr hx, a, b⟩⟩
  · intro i x hx
    obtain ⟨wh, at_i⟩ := mem_filter.mp hx
    have mem : x ∈ W := hw ▸ wh
    have at_home : home ⟨x, mem⟩ = i := Option.some.inj ((choice ⟨x,mem⟩).symm.trans at_i)
    have main := both ⟨x, mem⟩
    rw [at_home, ← S.toward_card G] at main
    rw [mul_comm (16*(μ:ℝ)), ← div_le_iff₀ (by positivity)]
    refine main.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro e he
    obtain ⟨star, hi⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _, counted G real (G.mem_star.mp star).2
      (.group x i) ⟨rfl, Or.inr wh, rep hi⟩⟩
  · intro x hx
    have mem : x ∈ W := hw ▸ hx
    rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div]
    exact (lead ⟨x,mem⟩).trans (Nat.cast_le.mpr (bags ⟨x,mem⟩))

end MultiTotal.Division.Sites
