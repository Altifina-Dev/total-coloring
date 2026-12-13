import TotalColoring.EvenHost
import TotalColoring.Host

/-! Apply the odd-degree reduction to the realized host. The test family
contains exactly original neighborhoods and whole replacement graphs. -/

namespace TotalColoring.EvenHost

open SimpleGraph Finset
open scoped Classical

noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Host.Parts I V} {d : ℕ} {L β : ℝ} {R : P.Rows G L d}

def tests (G : SimpleGraph V) [DecidableRel G.Adj] {B : I → Type} [∀ i, Fintype (B i)]
    (E : ∀ i, B i ↪ V) : Finset (Finset V) :=
  univ.image (fun x => G.neighborFinset x) ∪ univ.image (fun i => univ.map (E i))

theorem neighborhood {B : I → Type} [∀ i, Fintype (B i)] (E : ∀ i, B i ↪ V)
    (x : V) : G.neighborFinset x ∈ tests G E :=
  mem_union_left _ (mem_image.mpr ⟨x, mem_univ _, rfl⟩)

theorem block {B : I → Type} [∀ i, Fintype (B i)] (E : ∀ i, B i ↪ V)
    (i : I) : univ.map (E i) ∈ tests G E :=
  mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)

theorem test_size {B : I → Type} [∀ i, Fintype (B i)] (E : ∀ i, B i ↪ V)
    (hl : 1 ≤ L) (reg : G.IsRegularOfDegree d)
    (order : ∀ i, (Fintype.card (B i) : ℝ) ≤ 2001 * L * d)
    (Y : Finset V) (hy : Y ∈ tests G E) :
    (Y.card : ℝ) ≤ 2002 * L * d := by
  have dn : 0 ≤ (d : ℝ) := by positivity
  rcases mem_union.mp hy with first | second
  · obtain ⟨x, _, rfl⟩ := mem_image.mp first
    rw [card_neighborFinset_eq_degree, reg x]
    linarith only [dn, mul_le_mul_of_nonneg_right hl dn]
  · obtain ⟨i, _, rfl⟩ := mem_image.mp second
    rw [card_map, card_univ]
    linarith only [order i, dn, mul_le_mul_of_nonneg_right hl dn]

/-- Express both sample counts on the same vertex type as in the
general reduction, including its finite-set intersection operation. -/
structure Counts (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (X W : Finset V) (T : Finset (Finset V)) : Prop where
  miss : ∀ y, ((X ∩ G.neighborFinset y).card : ℝ) ≤ 18 * error d
  sample : ∀ Y ∈ T, |((W ∩ Y).card : ℝ) - Y.card * rate d| ≤ error d

theorem reduce_host (odd : Odd d) (large : 37 ^ 8 ≤ d) (hl : 1 ≤ L)
    (host : P.Realized G R β)
    {M : SimpleGraph (P.Vertex G L d)} [DecidableRel M.Adj] {X W : Finset (P.Vertex G L d)}
    (sub : M ≤ P.host G R)
    (first : ∀ x, M.degree x = if x ∈ X then 0 else 1)
    (counts : Counts (P.host G R) d X W (tests (P.host G R) (P.embed G L d))) :
    ∃ (f : ↥X ↪ P.Vertex G L d) (h : Representatives (P.host G R) X W f),
      Reduced M d L (tests (P.host G R) (P.embed G L d)) h := by
  exact reduce_odd odd large hl host.regular sub
    (fun x => by by_cases hx : x ∈ X <;> simpa [hx] using first x)
    counts.miss (neighborhood _) (test_size _ hl host.regular host.order) counts.sample

end

end TotalColoring.EvenHost
