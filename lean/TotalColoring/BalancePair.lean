import TotalColoring.BalanceData

/-! Pair the pure ends within each fine part first. Flipping both
ends preserves opposition. Thus the coarse parts need to pair only
vertices left unused by the first pairing. -/

namespace TotalColoring.Kempe

variable {V : Type} {fine coarse : Finset (Finset V)} {flip : V → Prop}

theorem double_pair (grp : Grouping fine coarse flip) (P Q : V → Prop) :
    Nonempty (Double fine coarse flip P Q) := by
  obtain ⟨F⟩ := exists_pairing fine grp.parts P Q
  let free (x : V) := ¬ ∃ y, F.R x y
  obtain ⟨H⟩ := exists_pairing coarse grp.cores (fun x => signed flip P x ∧ free x)
    (fun x => signed flip Q x ∧ free x)
  have fresh {x y : V} (h : H.R x y) : free x := by
    rcases H.opposite h with h | h <;> exact h.1.1.2
  have pure {U W : V → Prop} {x : V} (a : U x ∧ free x) (b : ¬ (W x ∧ free x)) :
      U x ∧ ¬ W x := ⟨a.1, fun h => b ⟨h, a.2⟩⟩
  refine ⟨⟨F, ⟨fun x y => F.R x y ∨ H.R x y, ?_, ?_, ?_, ?_, ?_⟩, fun h => .inl h⟩⟩
  · intro x y h
    exact h.imp F.symm H.symm
  · rintro x y z (xy | xy) (xz | xz)
    · exact F.unique xy xz
    · exact (fresh xz ⟨y, xy⟩).elim
    · exact (fresh xy ⟨z, xz⟩).elim
    · exact H.unique xy xz
  · rintro x y (h | h)
    · obtain ⟨S, hs, hx, hy⟩ := F.inside h
      obtain ⟨T, ht, sub⟩ := grp.inside S hs
      exact ⟨T, ht, sub hx, sub hy⟩
    · exact H.inside h
  · rintro x y (h | h)
    · obtain ⟨S, hs, hx, hy⟩ := F.inside h
      have same := grp.same S hs x hx y hy
      by_cases fx : flip x
      · have fy := same.mp fx
        simp only [signed, fx, fy, ↓reduceIte, not_not]
        rcases F.opposite h with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inr ⟨a.symm, b.symm⟩
        · exact Or.inl ⟨a.symm, b.symm⟩
      · have fy := mt same.mpr fx
        simpa only [signed, fx, fy, ↓reduceIte] using F.opposite h
    · rcases H.opposite h with ⟨⟨a, b⟩, ⟨c, d⟩⟩ | ⟨⟨a, b⟩, ⟨c, d⟩⟩
      · exact Or.inl ⟨pure a b, pure c d⟩
      · exact Or.inr ⟨pure a b, pure c d⟩
  · intro S hs
    rcases H.full S hs with left | right
    · refine Or.inl ?_
      intro x hx a b
      by_cases used : ∃ y, F.R x y
      · obtain ⟨y, h⟩ := used
        exact ⟨y, .inl h⟩
      obtain ⟨y, h⟩ := left x hx ⟨a, used⟩ (fun u => b u.1)
      exact ⟨y, .inr h⟩
    · refine Or.inr ?_
      intro x hx a b
      by_cases used : ∃ y, F.R x y
      · obtain ⟨y, h⟩ := used
        exact ⟨y, .inl h⟩
      obtain ⟨y, h⟩ := right x hx ⟨a, used⟩ (fun u => b u.1)
      exact ⟨y, .inr h⟩

end TotalColoring.Kempe
