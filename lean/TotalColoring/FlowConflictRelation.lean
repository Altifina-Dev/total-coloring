import TotalColoring.FlowLoadsPick

/-! Section 7, Step 4. Transfers in the same color must have disjoint
vertex sets. Jump edges cannot be reused, even in reverse order.
The last two conditions concern only live destinations. -/

namespace TotalColoring.Flow

open Finset StoppedWalk

variable {V C : Type} [DecidableEq V] {S : C → Finset V} {n : ℕ}
    (live : Finset V) (near : V → V → Prop)

def conflict (i : Index S) (a : Pick V n) (j : Index S) (b : Pick V n) : Prop :=
  (i.1 = j.1 ∧ ∃ v ∈ i.2.val :: Pick.tail a, v ∈ j.2.val :: Pick.tail b) ∨
  (∃ e ∈ Pick.jumps i.2.val a, ∃ f ∈ Pick.jumps j.2.val b, sameEdge e.1 e.2 f.1 f.2) ∨
  (a.1 ∈ live ∧ b.1 ∈ live ∧ a.1 = b.1) ∨
  (i.1 = j.1 ∧ a.1 ∈ live ∧ b.1 ∈ live ∧ near a.1 b.1)

theorem conflict_symm (sym : ∀ x y, near x y → near y x)
    (i : Index S) (a : Pick V n) (j : Index S) (b : Pick V n) :
    conflict live near i a j b → conflict live near j b i a := by
  rintro (⟨eq, v, left, right⟩ | ⟨e, he, f, hf, hit⟩ | ⟨ha, hb, eq⟩ | ⟨eq, ha, hb, adj⟩)
  · exact .inl ⟨eq.symm, v, right, left⟩
  · refine .inr (.inl ⟨f, hf, e, he, ?_⟩)
    rcases hit with ⟨x, y⟩ | ⟨x, y⟩
    · exact .inl ⟨x.symm, y.symm⟩
    · exact .inr ⟨y.symm, x.symm⟩
  · exact .inr (.inr (.inl ⟨hb, ha, eq.symm⟩))
  · exact .inr (.inr (.inr ⟨eq.symm, hb, ha, sym _ _ adj⟩))

omit [DecidableEq V] in
theorem meet_tails {i j : Index S} {a b : Pick V n} (diff : j ≠ i)
    (clean : ∀ v ∈ Pick.tail a, v ∉ S i.1) (clean' : ∀ v ∈ Pick.tail b, v ∉ S j.1)
    (eq : i.1 = j.1) (v : V) (left : v ∈ i.2.val :: Pick.tail a)
    (right : v ∈ j.2.val :: Pick.tail b) : v ∈ Pick.tail a ∧ v ∈ Pick.tail b := by
  rcases i with ⟨c, x⟩
  rcases j with ⟨e, y⟩
  change c = e at eq
  subst e
  rcases List.mem_cons.mp left with h | h <;> rcases List.mem_cons.mp right with k | k
  · exact (diff (congrArg (fun z : S c => (⟨c, z⟩ : Index S))
      (Subtype.ext (k.symm.trans h)))).elim
  · exact (clean' v k (h.symm ▸ x.property)).elim
  · exact (clean v h (k.symm ▸ y.property)).elim
  · exact ⟨h, k⟩

end TotalColoring.Flow
