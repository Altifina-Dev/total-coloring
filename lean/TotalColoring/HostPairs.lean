import TotalColoring.Host
import TotalColoring.ActualContacts

/-!
# The final sides of a second-family core

Keep the double-cover witness for a large core. For a tight core, the
two original sides determine which additions belong to each final side.
In either case an ordinary core is represented by two equal sides.
-/

namespace TotalColoring.Host

open SimpleGraph Finset Extraction
open scoped Classical

noncomputable section

variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {d K J : ℕ} {μ L w r ε : ℝ} {α σ : ℕ → ℝ} {A P : Finset (Finset V)}
    {parts : Finset V → Finset (Finset V)} {W S T : Finset V}

structure SideBound (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (L : ℝ)
    (S T : Finset V) : Prop where
  size : (S.card : ℝ) ≤ (L + 2) * d
  degree : ∀ x ∈ S, (1 - 1 / 10000) * d ≤ degreeTo G T x

/-- The order, opposite-side degree and classification all refer to
the same two sets in the original vertex type. -/
structure FinalPair (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (μ L r ε : ℝ) (σ α : ℕ → ℝ) (J : ℕ) (A P : Finset (Finset V))
    (parts : Finset V → Finset (Finset V)) (W : Finset V)
    (p : Finset V × Finset V) : Prop where
  union : p.1 ∪ p.2 = enlarged G d μ A P parts W
  shape : p.1 = p.2 ∨ Disjoint p.1 p.2
  left : SideBound G d L p.1 p.2
  right : SideBound G d L p.2 p.1
  origin :
    (∃ S T, parts W = {S, T} ∧ S ∪ T = W ∧ p.1 = bigger G d μ A P S T ∧
      p.2 = bigger G d μ A P T S ∧
      TightBounds G d μ ε (exteriorSet G d μ A P parts) p.1 p.2 ∧
      TightBounds G d μ ε (exteriorSet G d μ A P parts) p.2 p.1) ∨
    (parts W = ∅ ∧ ∃ (Z : Type) (_ : Fintype Z) (H : SimpleGraph Z) (_ : DecidableRel H.Adj)
      (f : Z ↪ V) (n i : ℕ) (C : CleanCover H d L r σ i) (X : Finset (Z ⊕ Z)),
      (∀ x y, H.Adj x y ↔ G.Adj (f x) (f y)) ∧ X ∈ C.P ∧ W = (C.core X).map f ∧
      CoreBounds C n ∧ p.1 = (C.part X).map f ∧ p.2 = (C.part (C.p X)).map f ∧
      ∃ j ℓ, 3 ≤ j ∧ j ≤ J ∧ Large C X α j ℓ)

omit [Fintype V] in
theorem side_of_tight {X : Finset V} (tight : TightBounds G d μ ε X S T)
    (hl : 1 ≤ L) (small : 8 * ε ≤ μ) (cap : μ ≤ 1 / 10000) :
    SideBound G d L S T := by
  have dn : 0 ≤ (d : ℝ) := by positivity
  constructor
  · have cmp : 1 + 3 * ε ≤ L + 2 := by linarith only [hl, small, cap]
    linarith only [(abs_le.mp tight.size).2, mul_le_mul_of_nonneg_right cmp dn]
  · intro x hx
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left cap 1) dn).trans (tight.degree x hx)

variable (h : Extracted G d μ w L r ε σ α K J A P parts)

include h

theorem tight_pair (ready : Ready L d) (reg : G.IsRegularOfDegree d)
    (small : 8 * ε ≤ μ) (cap : μ ≤ 1 / 10000)
    (hw : W ∈ P) (pair : parts W = {S, T}) (whole : S ∪ T = W) :
    FinalPair G d μ L r ε σ α J A P parts W
      (bigger G d μ A P S T, bigger G d μ A P T S) := by
  have hs : S ∈ parts W := by simp [pair]
  have ht : T ∈ parts W := by simp [pair]
  have tiny : ε < 1 := by linarith only [small, cap]
  obtain ⟨U, hu, eq, left⟩ := h.tight W hw S hs
  have first := h.partner_unique ready.pos tiny hw hs hu ht eq whole
  subst U
  obtain ⟨R, hr, eq', right⟩ := h.tight W hw T ht
  have rev := (union_comm T S).trans whole
  have same := h.partner_unique ready.pos tiny hw ht hr hs eq' rev
  subst R
  refine ⟨?_, ?_, side_of_tight left ready.scale small cap,
    side_of_tight right ready.scale small cap,
    Or.inl ⟨S, T, pair, whole, rfl, rfl, left, right⟩⟩
  · ext x
    simp only [enlarged, pair, bigger, outsideBoth]
    rw [← whole]
    simp only [mem_union, mem_biUnion, mem_insert, mem_singleton]
    grind
  · by_cases eqST : S = T
    · exact Or.inl (by rw [eqST])
    right
    have orig := h.original W hw
    have sep : Disjoint S T := orig.disjoint hs ht eqST
    have awayS := avoids_original (A := A) hw (orig.inside _ hs)
    have awayT := avoids_original (A := A) hw (orig.inside _ ht)
    simp only [bigger, disjoint_union_left, disjoint_union_right]
    exact ⟨⟨sep, awayT.mono_left (filter_subset _ _)⟩,
      awayS.symm.mono_right (filter_subset _ _),
      unique_contact G reg ready.pos (by linarith only [cap]) sep.symm⟩

theorem final_pair (ready : Ready L d) (reg : G.IsRegularOfDegree d)
    (small : 8 * ε ≤ μ) (cap : μ ≤ 1 / 10000) (hw : W ∈ P) :
    ∃ p, FinalPair G d μ L r ε σ α J A P parts W p := by
  obtain ⟨Z, _, H, _, f, n, k, C, X, induced, hx, eq, bounds, ty, err, chosen⟩ :=
    h.classified W hw
  have whole : (C.part X).map f ∪ (C.part (C.p X)).map f = W := by
    rw [eq, CleanCover.core, map_union]
  rcases chosen with ⟨_, pair⟩ | ⟨large, empty⟩
  · exact ⟨_, tight_pair h ready reg small cap hw pair whole⟩
  obtain ⟨_, kind⟩ := ty.kind.resolve_left large
  have order : (W.card : ℝ) ≤ L * d := by
    obtain ⟨Y, _, _, _, g, m, _, D, U, _, card, size, _, _, _, _, he⟩ :=
      h.pack.second.1.valid W hw
    rw [he, card_map]
    exact le_trans (by exact_mod_cast (card_le_univ (D.core U)).trans card) size
  have side (Y : Finset (Z ⊕ Z)) (hy : Y ∈ C.P) (incl : (C.part Y).map f ⊆ W) :
      SideBound G d L ((C.part Y).map f) ((C.part (C.p Y)).map f) := by
    constructor
    · have cmp : (((C.part Y).map f).card : ℝ) ≤ W.card := by exact_mod_cast card_le_card incl
      linarith only [cmp, order, Nat.cast_nonneg (α := ℝ) d]
    · intro x mem
      obtain ⟨u, hu, rfl⟩ := mem_map.mp mem
      rw [degreeTo_map f induced]
      have low : errorAt L r σ k ≤ 1 / 10000 := by linarith only [err, small, cap]
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_left low 1) (by positivity)).trans
        (C.retained hy hu)
  refine ⟨((C.part X).map f, (C.part (C.p X)).map f), ?_, ?_,
    side X hx (by rw [← whole]; exact subset_union_left), ?_,
    Or.inr ⟨empty, Z, inferInstance, H, inferInstance, f, n, k, C, X, induced, hx, eq,
      bounds, rfl, rfl, kind⟩⟩
  · simpa [enlarged, empty] using whole
  · rcases bounds.shape X hx with ⟨same, _⟩ | ⟨_, sep⟩
    · exact Or.inl (by simp only [same])
    · exact Or.inr ((disjoint_map f).mpr sep)
  · have opp := side (C.p X) (C.partners.mem X hx) (by rw [← whole]; exact subset_union_right)
    rw [C.partners.involutive X hx] at opp
    exact opp

end

end TotalColoring.Host
