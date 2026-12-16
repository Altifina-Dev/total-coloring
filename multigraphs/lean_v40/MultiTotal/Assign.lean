import MultiTotal.AssignChoices
import MultiTotal.Counts

/-! Section 3, Step 3. Choose vertex prescriptions for expanding a contracted
set. The exterior coloring supplies a common available color for the initial
vertex. Each boundary edge contributes to the restrictions at exactly one
vertex of the set. -/

namespace MultiTotal.Graph

open Finset
open scoped Classical

variable {V E : Type} [Fintype E] (G : Graph V E)

private theorem boundary_sum (S : Finset V) :
    (∑ v ∈ S, (G.star (G.boundary S) v).card) = (G.boundary S).card := by
  rw [G.sum_inc]
  calc
    _ = ∑ _e ∈ G.boundary S, 1 := by
      refine sum_congr rfl fun e he => ?_
      have h := (mem_filter.mp he).2
      by_cases a : G.a e ∈ S <;> by_cases b : G.b e ∈ S <;> simp [a, b] at h ⊢
    _ = _ := by simp

theorem assign {S : Finset V} {k z : ℕ} {u : V → ℕ} {c : E → ℕ}
    (ext : G.Exterior S k z u c) (hs : 3 ≤ S.card)
    (hb : (G.boundary S).card < 3 * S.card)
    (hk : (G.boundary S).card + S.card + 5 ≤ k) :
    ∃ w, G.Assigned S k u c w := by
  let B := (G.boundary S).image c
  have b : B.card = (G.boundary S).card := card_image_iff.mpr ext.inj
  let f (e : E) := if G.a e ∈ S then u (G.b e) else u (G.a e)
  let N (v : V) := (G.star (G.boundary S) v).image f
  let I (v : V) := (G.star (G.boundary S) v).image c
  let h (v : V) := (G.star (G.boundary S) v).card
  have base (e : E) (he : e ∈ G.boundary S) : z ≠ f e ∧ c e ≠ z := by
    have split := (mem_filter.mp he).2
    have hout : e ∈ G.outside S := by
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      intro hin
      obtain ⟨_, a, b'⟩ := mem_filter.mp hin
      exact split (iff_of_true a b')
    have ha := ext.adj e hout
    have hc := (ext.edge e hout).2
    unfold f
    split
    · rename_i h
      rw [← ext.same (G.a e) h]
      exact ⟨ha, hc _ (Or.inl rfl)⟩
    · rename_i h
      have hy : G.b e ∈ S := by
        by_contra h'
        exact split (iff_of_false h h')
      rw [← ext.same (G.b e) hy]
      exact ⟨ha.symm, hc _ (Or.inr rfl)⟩
  have hzb : z ∉ B := by
    intro hz
    obtain ⟨e, he, eq⟩ := mem_image.mp hz
    exact (base e he).2 eq
  have hzn (v : V) (_ : v ∈ S) : z ∉ N v := by
    intro hz
    obtain ⟨e, he, eq⟩ := mem_image.mp hz
    exact (base e (G.mem_star.mp he).1).1 eq.symm
  have hIB (v : V) : I v ⊆ B := image_subset_image (filter_subset _ _)
  obtain ⟨w, hw, good, plan⟩ := Assignment.choices (I := I) (h := h)
    hs (b.symm ▸ hb) (b.symm ▸ hk) ext.zlt hzb hzn
    (fun _ => card_image_le) (fun _ => card_image_le) hIB
    (le_of_eq ((G.boundary_sum S).trans b.symm))
  refine ⟨w, fun v hv => (good v hv).1, hw, ?_, ?_, ?_⟩
  · intro v hv e he hve x hx hxS heq
    have eq : f e = u x := by
      rcases hx with rfl | rfl
      · exact ite_eq_right hxS
      · have ha : G.a e ∈ S := by
          by_contra h'
          exact (mem_filter.mp he).2 (iff_of_false h' hxS)
        exact ite_eq_left ha
    exact (good v hv).2.1 (mem_image.mpr ⟨e, G.mem_star.mpr ⟨he, hve⟩, eq.trans heq.symm⟩)
  · intro v hv e he hve heq
    exact (good v hv).2.2 (mem_image.mpr ⟨e, G.mem_star.mpr ⟨he, hve⟩, heq⟩)
  · have sep (v : V) (free : w v ∉ B) (e : E) (he : e ∈ G.boundary S) : w v ≠ c e :=
      fun eq => free (mem_image.mpr ⟨e, he, eq.symm⟩)
    rcases plan with all | ⟨large, x, hx, ex⟩
    · exact Or.inl fun v hv => sep v (all v hv)
    · right
      refine ⟨large.trans_eq b, x, hx, fun v hv hne => sep v (ex v hv hne), ?_⟩
      have few : (B ∪ S.image w).card < (range k).card := by
        have := card_union_le B (S.image w)
        have hcard : (S.image w).card ≤ S.card := card_image_le
        rw [card_range]
        omega
      obtain ⟨a, ha, fresh⟩ := exists_mem_notMem_of_card_lt_card few
      refine ⟨a, mem_range.mp ha, ?_, ?_⟩
      · exact fun v hv eq => fresh (mem_union.mpr (Or.inr (mem_image.mpr ⟨v, hv, eq⟩)))
      · exact fun e he eq => fresh (mem_union.mpr (Or.inl (mem_image.mpr ⟨e, he, eq⟩)))

end MultiTotal.Graph
