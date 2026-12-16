import MultiDivision.Pairs

/-! Simultaneous interchanges in disjoint color pairs preserve
the interval of the original counts, first on the individual
parts and then on the signed counts on pairs of parts. -/

namespace MultiTotal.Bits.Pairs

open Finset Graph TotalColoring.Kempe
open scoped Classical
noncomputable section

variable {V E C I : Type} [Fintype V] {G : Graph V E} {A : G.Painting C}
    {F : PairedParts V} {pair : C ≃ I × Bool} (H : Pairs A F pair) (f : H.Signal → Bool)

private theorem constant {i : I} {x y : V} (h : (H i).outer.R x y) :
    H.choice f i x = true ↔ H.choice f i y = true := by
  unfold choice
  rw [H.signal_eq (i := i) (x := x) (y := y) (.inr (.inr h))]

theorem interval {S : Finset V} (hs : S ∈ F.parts) (c : C) :
    ∃ a b, min (A.coverage S a) (A.coverage S b) ≤ (H.altered f).coverage S c ∧
      (H.altered f).coverage S c ≤ max (A.coverage S a) (A.coverage S b) := by
  obtain ⟨⟨i,b⟩, rfl⟩ := pair.symm.surjective c
  have ok := (H i).inner.counts F.grouping.parts hs (fun x => H.choice f i x = true)
    (fun link => H.constant f ((H i).extends_inner link))
  refine ⟨pair.symm (i,false),pair.symm (i,true),?_⟩
  unfold Painting.coverage
  rw [H.hit_altered]
  cases b
  · exact ok.left
  · exact ok.right

theorem signed_interval {S : Finset V} (hs : S ∈ F.blocks) (c : C) :
    ∃ a b, min (A.level F.flipped S a) (A.level F.flipped S b) ≤
      (H.altered f).level F.flipped S c ∧
      (H.altered f).level F.flipped S c ≤ max (A.level F.flipped S a) (A.level F.flipped S b) := by
  obtain ⟨⟨i,b⟩, rfl⟩ := pair.symm.surjective c
  have ok := (H i).outer.counts F.grouping.cores hs (fun x => H.choice f i x = true)
    (fun link => H.constant f link)
  refine ⟨pair.symm (i,false),pair.symm (i,true),?_⟩
  unfold Painting.level
  rw [H.hit_altered,signed_exchange]
  cases b
  · exact ok.left
  · exact ok.right

private theorem close {u v : C → ℕ} (h : ∀ i j, u i ≤ u j + 2)
    (within : ∀ c, ∃ a b, min (u a) (u b) ≤ v c ∧ v c ≤ max (u a) (u b)) :
    ∀ i j, v i ≤ v j + 2 := by
  intro i j
  obtain ⟨a,b,_,hi⟩ := within i
  obtain ⟨c,d,hj,_⟩ := within j
  have ac := h a c
  have ad := h a d
  have bc := h b c
  have bd := h b d
  omega

theorem ready (old : F.Ready A) : F.Ready (H.altered f) :=
  ⟨fun _ hs => close (old.1 _ hs) (H.interval f hs),
   fun _ hs => close (old.2 _ hs) (H.signed_interval f hs)⟩

end
end MultiTotal.Bits.Pairs
