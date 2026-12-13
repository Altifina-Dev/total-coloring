import TotalColoring.HostPadding

/-!
# Original edges in the replacement host

Index the parts by a finite type. The opposite-part involution fixes
ordinary cores. Delete all edges from each part to its opposite, keeping
every other original edge at its original ends. Boundary counts are
computed from this simple graph.
-/

namespace TotalColoring.Host

open SimpleGraph Finset Extraction
open scoped Classical

noncomputable section

/-- An ordinary part is its own opposite. -/
structure Parts (I V : Type) where
  part : I → Finset V
  opposite : I → I
  inv : Function.Involutive opposite
  disjoint : ∀ i j, i ≠ j → Disjoint (part i) (part j)

namespace Parts

variable {I V : Type} (P : Parts I V) (G : SimpleGraph V)

theorem unique {i j : I} {x : V} (hi : x ∈ P.part i) (hj : x ∈ P.part j) : i = j :=
  by_contra fun ne => Finset.disjoint_left.mp (P.disjoint i j ne) hi hj

def exterior (x : V) : Prop := ∀ i, x ∉ P.part i

def keep : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ∀ i, x ∈ P.part i → y ∉ P.part (P.opposite i)
  symm.symm x y h := by
    refine ⟨h.1.symm, ?_⟩
    intro i hy hx
    exact h.2 _ hx (by rwa [P.inv i])
  loopless.irrefl x h := h.1.ne rfl

theorem keep_at {i : I} {x : V} (hx : x ∈ P.part i) (y : V) :
    (P.keep G).Adj x y ↔ G.Adj x y ∧ y ∉ P.part (P.opposite i) := by
  refine ⟨fun h => ⟨h.1, h.2 i hx⟩, fun h => ⟨h.1, ?_⟩⟩
  intro j hj
  rw [P.unique hj hx]
  exact h.2

theorem keep_outside {x : V} (hx : P.exterior x) (y : V) :
    (P.keep G).Adj x y ↔ G.Adj x y :=
  ⟨fun h => h.1, fun h => ⟨h, fun i h' => (hx i h').elim⟩⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem keep_degree {i : I} {x : V} (hx : x ∈ P.part i) :
    ((P.keep G).degree x : ℝ) + degreeTo G (P.part (P.opposite i)) x = G.degree x := by
  let T := (P.part (P.opposite i)).filter (G.Adj x)
  have union : (P.keep G).neighborFinset x ∪ T = G.neighborFinset x := by
    ext y
    simp only [mem_union, mem_neighborFinset, T, mem_filter, P.keep_at G hx]
    by_cases h : y ∈ P.part (P.opposite i) <;> simp [h]
  have dis : Disjoint ((P.keep G).neighborFinset x) T := by
    apply Finset.disjoint_left.mpr
    intro y hy ty
    rw [mem_neighborFinset] at hy
    exact ((P.keep_at G hx y).mp hy).2 (mem_filter.mp ty).1
  have eq := congrArg Finset.card union
  rw [card_union_of_disjoint dis, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at eq
  unfold degreeTo
  exact_mod_cast eq

theorem outside_degree {x : V} (hx : P.exterior x) : (P.keep G).degree x = G.degree x := by
  have eq : (P.keep G).neighborFinset x = G.neighborFinset x := by
    ext y
    rw [mem_neighborFinset, mem_neighborFinset, P.keep_outside G hx]
  rw [← card_neighborFinset_eq_degree, eq, card_neighborFinset_eq_degree]

/-- Number of real boundary incidences carried on the long side. -/
def load (i : I) := ∑ x ∈ P.part i, (P.keep G).degree x

variable {d : ℕ} {L : ℝ}

theorem load_eq (reg : G.IsRegularOfDegree d) (i : I) :
    (P.load G i : ℝ) + ∑ x ∈ P.part i, degreeTo G (P.part (P.opposite i)) x =
      (P.part i).card * (d : ℝ) := by
  unfold load
  rw [Nat.cast_sum, ← sum_add_distrib]
  calc
    _ = ∑ _x ∈ P.part i, (d : ℝ) := sum_congr rfl fun x hx => by
      rw [P.keep_degree G hx, reg x]
    _ = _ := by simp

/-- The factor 2 counts both ends of a retained edge within one part. -/
def factor (i : I) : ℕ := if P.opposite i = i then 2 else 1

/-- Each retained edge is counted once for the core, even for an ordinary part. -/
def retained (i : I) : ℕ :=
  if P.opposite i = i then (G.induce (P.part i : Set V)).edgeFinset.card
  else ∑ x ∈ P.part i, ((P.part (P.opposite i)).filter (G.Adj x)).card

omit [Fintype V] in
theorem factor_opposite (i : I) : P.factor (P.opposite i) = P.factor i := by
  simp only [factor, P.inv i, eq_comm (a := i) (b := P.opposite i)]

omit [Fintype V] in
theorem retained_opposite (i : I) : P.retained G (P.opposite i) = P.retained G i := by
  by_cases fixed : P.opposite i = i
  · rw [fixed]
  have eq := sum_degreeTo_comm G (P.part i) (P.part (P.opposite i))
  simp only [retained, P.inv i, fixed, Ne.symm fixed, ↓reduceIte]
  unfold degreeTo at eq
  exact_mod_cast eq.symm

theorem balance_eq (reg : G.IsRegularOfDegree d) (i : I) :
    P.load G i + P.factor i * P.retained G i = (P.part i).card * d := by
  have eq := P.load_eq G reg i
  by_cases fixed : P.opposite i = i
  · rw [fixed, sum_degreeTo_self] at eq
    simp only [factor, retained, fixed, ↓reduceIte]
    exact_mod_cast eq
  · simp only [factor, retained, fixed, ↓reduceIte, one_mul]
    unfold degreeTo at eq
    exact_mod_cast eq

/-- Partwise assumptions at the end of the extraction. -/
structure Bounds (d : ℕ) (L : ℝ) : Prop where
  size : ∀ i, ((P.part i).card : ℝ) ≤ (L + 2) * d
  degree : ∀ i, ∀ x ∈ P.part i, (1 - 1 / 10000) * d ≤ degreeTo G (P.part (P.opposite i)) x

theorem keep_cap (reg : G.IsRegularOfDegree d) (h : P.Bounds G d L) (i : I)
    {x : V} (hx : x ∈ P.part i) : ((P.keep G).degree x : ℝ) ≤ (d : ℝ) / 10000 := by
  have eq := P.keep_degree G hx
  rw [reg x] at eq
  linarith only [eq, h.degree i x hx]

end Parts

end

end TotalColoring.Host
