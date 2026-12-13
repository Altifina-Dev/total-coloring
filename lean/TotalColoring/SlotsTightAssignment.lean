import TotalColoring.SlotsTightCharges

/-!
# Assigning the vertex colors of all tight parts

Index the groups and the slots of each part by the same finite type.
The adjacency lists record only edges on which the assignments must
differ. The maximum degree controls the charge at a group and the
sum of the degrees in a part controls the charge at one of its slots.
-/

namespace TotalColoring.Tight

open Finset
open scoped Classical
noncomputable section

variable {I C : Type} {X : I → Type} [Fintype I] [∀ i, Fintype (X i)]
    [DecidableEq I] [∀ i, DecidableEq (X i)] [DecidableEq C]
    (R : ∀ i, X i → X i → Prop) (name : ∀ i, X i → C)
    (N : (Σ i, X i) → Finset (Σ i, X i)) {c r m : ℕ}

private def block (x : Σ i, X i) : Finset (Σ i, X i) :=
  univ.image (Sigma.mk x.1)

private theorem split_filter {Y : Type} {p : Y → Prop} {S : Finset Y} {z : Y}
    (h : z ∈ S.filter p) : z ∈ S ∧ p z := mem_filter.mp h

omit [Fintype I] in
private theorem block_sum (i : I) (x : X i) (f : (Σ j, X j) → ℝ) :
    ∑ y ∈ block (X := X) ⟨i, x⟩, f y = ∑ z : X i, f ⟨i, z⟩ := by
  apply sum_image
  intro u _ v _ h
  exact eq_of_heq (Sigma.mk.inj h).2

omit [Fintype I] in
private theorem estimates (dense : ∀ i, Dense (R i) c r)
    (size : ∀ i, Fintype.card (X i) ≤ 6 * r)
    (cap : ∀ i a, (univ.filter fun s => name i s = a).card ≤ m)
    (localBound : ∀ x, 800 * m * (N x).card ≤ r)
    (partBound : ∀ i, 128 * m * (∑ x : X i, (N ⟨i, x⟩).card) ≤ c^2) :
    Event.Estimates block N (fun s => name s.1 s.2)
      (fun s => price (R s.1) c r s.2) m (2 / (c : ℝ)) (25 / (r : ℝ)) := by
  refine ⟨fun _ => Dense.nonneg _ _ _ _, fun _ => (dense _).upper _, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, x⟩ a
    let T := univ.filter fun s => name i s = name a.1 a.2
    apply le_trans _ (cap i (name a.1 a.2))
    apply le_trans _ (card_image_le (f := Sigma.mk (β := X) i) (s := T))
    apply card_le_card
    intro b hb
    obtain ⟨mem, eq⟩ := split_filter hb
    obtain ⟨s, hs, rfl⟩ := mem_image.mp mem
    exact mem_image.mpr ⟨s, mem_filter.mpr ⟨hs, eq⟩, rfl⟩
  · rintro ⟨i, x⟩
    rw [block_sum]
    exact (dense i).squares (size i)
  · intro x
    have rp : (0 : ℝ) < r := by
      exact_mod_cast (show 0 < r from lt_of_lt_of_le (by decide : 0 < 2) (dense x.1).two)
    have le : 800 * (m : ℝ) * (N x).card ≤ r := by exact_mod_cast localBound x
    field_simp
    linarith only [le]
  · rintro ⟨i, s⟩
    rw [block_sum]
    have cp : (0 : ℝ) < c := by exact_mod_cast (dense i).pos
    have le : 128 * (m : ℝ) * (∑ x : X i, ((N ⟨i, x⟩).card : ℝ)) ≤ (c : ℝ)^2 :=
      by exact_mod_cast partBound i
    field_simp
    linarith only [le]

/-- Every part receives a bijective placement satisfying its local
restrictions and all the conflicts with other groups, including those
within the same part. -/
theorem assign (dense : ∀ i, Dense (R i) c r)
    (size : ∀ i, Fintype.card (X i) ≤ 6 * r)
    (cap : ∀ i a, (univ.filter fun s => name i s = a).card ≤ m)
    (symm : ∀ x y, y ∈ N x → x ∈ N y)
    (localBound : ∀ x, 800 * m * (N x).card ≤ r)
    (partBound : ∀ i, 128 * m * (∑ x : X i, (N ⟨i, x⟩).card) ≤ c^2) :
    ∃ f : ∀ i, Equiv.Perm (X i), (∀ i x, R i x (f i x)) ∧
      ∀ i j x y, (⟨i, x⟩ : Σ k, X k) ≠ ⟨j, y⟩ → ⟨j, y⟩ ∈ N ⟨i, x⟩ →
        name i (f i x) ≠ name j (f j y) := by
  let Y := Σ i, X i
  let mk (t : Y × Y × Y × Y) : Event Y := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  let _ : Fintype (Event Y) := Fintype.ofSurjective mk
    (fun e => ⟨(e.x, e.y, e.s, e.t), rfl⟩)
  let legal := Event.Legal block N (fun s => name s.1 s.2)
  let T := univ.filter fun e : Event Y => e.x ≠ e.y ∧ legal e
  have light := (estimates R name N dense size cap localBound partBound).light T
    (fun _ h => (mem_filter.mp h).2.2)
  obtain ⟨f, ok, clean⟩ := simultaneous (fun i => trimmed (R i) c r) (fun i => price (R i) c r)
    (fun _ _ => Dense.nonneg _ _ _ _) (fun i => ⟨_, _, (dense i).room⟩)
    (fun i => (dense i).plenty) T (fun _ h => (mem_filter.mp h).2.1) light
  refine ⟨f, fun i x => (ok i x).1, ?_⟩
  intro i j x y apart adj eq
  have inside (k : I) (u v : X k) : (⟨k, u⟩ : Y) ∈ block (X := X) ⟨k, v⟩ :=
    mem_image.mpr ⟨u, mem_univ _, rfl⟩
  let e : Event Y := ⟨⟨i, x⟩, ⟨j, y⟩, ⟨i, f i x⟩, ⟨j, f j y⟩⟩
  exact clean e (mem_filter.mpr ⟨mem_univ _, apart, adj, symm _ _ adj, inside _ _ _,
    inside _ _ _, inside _ _ _, inside _ _ _, eq⟩) ⟨rfl, rfl⟩

end
end TotalColoring.Tight
