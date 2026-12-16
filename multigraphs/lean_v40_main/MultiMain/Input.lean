import MultiMain.BuildTests
import MultiMain.OneStage

/-! Initial data on the host before deletion or copying. The tests
supplied by the caller include both sides of each paired block.
Neighborhood rows and boundary levels are generated here. -/

namespace MultiTotal.Stage

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {D : Finset E} {T : Finset (Finset V)}
    {U : I → Finset E} {L Z : I → Finset V} {a : I → ℝ} {d N p : ℕ}

structure Input (G : Graph V E) (D : Finset E) (T : Finset (Finset V))
    (U : I → Finset E) (L Z : I → Finset V) (a : I → ℝ) (d N p : ℕ) : Prop where
  degree : ∀ x, (G.star D x).card ≤ d
  mu : (G.spanning D).mu ≤ 2
  sub : ∀ i, U i ⊆ D
  pads : Pads G D T U L Z a d N
  param : ∀ i, 0 ≤ a i ∧ a i ≤ 1
  weight : ∀ i, ∑ y ∈ whole L Z i, ((G.star (U i) y).card : ℝ) ≤ a i * (d:ℝ)^2 + 2*d
  active : ∀ i, (level (whole L Z i) (boundaryCounts G U i) 0).card ≤ 1001*N*d
  few : ∀ x, (T.filter fun Y => x ∈ Y).card ≤ d^p
  size : ∀ Y ∈ T, Y.card ≤ 1001*(N*d)

omit [Fintype V] [Fintype I] [DecidableEq E] in
theorem whole_eq (L Z : I → Finset V) (i : I) : whole L Z i = L i ∪ Z i := by
  ext
  simp only [whole,mem_union]

theorem Input.compile (info : Input G D T U L Z a d N p) (hd : 2 ≤ d) (np : 0 < N) :
    ∃ T', T ⊆ T' ∧ Tests G D T' U (whole L Z) (boundaryCounts G U) a d N (p+3) ∧
      Pads G D T' U L Z a d N := by
  have g := info.pads
  have size (i) : (whole L Z i).card ≤ 2002*(N*d) := by
    rw [whole_eq]
    refine (card_union_le _ _).trans ?_
    have hl := info.size _ (g.left i)
    have hz := info.size _ (g.right i)
    omega
  have sep (i k) (ne : i ≠ k) : Disjoint (whole L Z i) (whole L Z k) := by
    rw [whole_eq,whole_eq]
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨g.sepL ne,g.sep i k⟩,
       disjoint_union_right.mpr ⟨(g.sep k i).symm,g.sepZ ne⟩⟩
  obtain ⟨T',sub,t⟩ := build_tests_exact G D U _ a T hd np info.degree info.mu info.sub
    size sep info.param info.weight info.active info.few info.size
  exact ⟨T',sub,t,fun i => sub (g.left i),fun i => sub (g.right i),
    g.sepL,g.sepZ,g.sep,g.order,g.offset,g.size,g.cross,g.simple,g.opposite⟩

end
end MultiTotal.Stage
