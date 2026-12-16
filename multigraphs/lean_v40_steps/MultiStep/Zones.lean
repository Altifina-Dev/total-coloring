import MultiStep.Active
import MultiStep.BackPair

/-!
## The active vertices and paired sides

Choose the earlier member of each two-element orbit in a finite
enumeration. The choice orients all pairs independently of the
matching colors. The unpaired active vertices form the live set.
-/

namespace MultiTotal.Stage

open Finset Graph Protect Walk TotalColoring.Host
open scoped Classical
noncomputable section

private theorem paired_zones {X I : Type} [Fintype I]
    (P : Parts I X) (L W : Finset X) [DecidableEq (↥L)]
    (sub : W ⊆ L) (keep : ∀ i, P.part i ⊆ L)
    (cover : ∀ x ∈ L, x ∉ W → ∃ i, P.opposite i ≠ i ∧ x ∈ P.part i)
    (out : ∀ x ∈ W, ∀ i, P.opposite i ≠ i → x ∉ P.part i) :
    ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥L)) (S : Finset (↥L)),
      Zones A B S ∧ S.map (put L) = W ∧
      ∀ k, ∃ i, P.opposite i ≠ i ∧ (A k).map (put L) = P.part i ∧
        (B k).map (put L) = P.part (P.opposite i) := by
  let rank := Fintype.equivFin I
  let K := {i : I // rank i < rank (P.opposite i)}
  let take (Z : Finset X) := univ.filter (fun x : L => x.val ∈ Z)
  have mem (x : L) (Z) : x ∈ take Z ↔ x.val ∈ Z := by simp [take]
  have lift (Z : Finset X) (h : Z ⊆ L) : (take Z).map (put L) = Z := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
      exact (mem x Z).mp hx
    · intro hz
      exact mem_map.mpr ⟨⟨z, h hz⟩, (mem _ _).mpr hz, rfl⟩
  have apart (i j : K) : i.val ≠ P.opposite j.val := by
    intro he
    have h := i.property
    rw [he, P.inv] at h
    exact lt_asymm h j.property
  have nonfixed (i : K) : P.opposite i.val ≠ i.val := (apart i i).symm
  let A (i : K) := take (P.part i.val)
  let B (i : K) := take (P.part (P.opposite i.val))
  have side (i : K) (x : L) : x ∈ A i ∪ B i ↔
      x.val ∈ P.part i.val ∨ x.val ∈ P.part (P.opposite i.val) := by
    rw [mem_union, show A i = take (P.part i.val) from rfl,
      show B i = take (P.part (P.opposite i.val)) from rfl, mem, mem]
  refine ⟨K, inferInstance, A, B, take W, ⟨?_, ?_, ?_, ?_⟩, lift W sub,
    fun k => ⟨k.val, nonfixed k, lift _ (keep _), lift _ (keep _)⟩⟩
  · intro i
    exact disjoint_left.mpr fun x ha hb =>
      apart i i (P.unique ((mem x _).mp ha) ((mem x _).mp hb))
  · intro i j ne
    apply disjoint_left.mpr
    intro x hi hj
    rcases (side i x).mp hi with a | b <;> rcases (side j x).mp hj with c | d
    · exact ne (Subtype.ext (P.unique a c))
    · exact apart i j (P.unique a d)
    · exact apart j i (P.unique c b)
    · exact ne (Subtype.ext (P.inv.injective (P.unique b d)))
  · intro x hx
    obtain ⟨i, hi, hit⟩ := cover x.val x.property (mt (mem x W).mpr hx)
    rcases lt_or_gt_of_ne (show rank i ≠ rank (P.opposite i) from
      fun eq => hi (rank.injective eq.symm)) with h | h
    · exact ⟨⟨i, h⟩, (side _ x).mpr (.inl hit)⟩
    · let j : K := ⟨P.opposite i, by rw [P.inv]; exact h⟩
      refine ⟨j, (side j x).mpr (.inr ?_)⟩
      change x.val ∈ P.part (P.opposite (P.opposite i))
      rwa [P.inv]
  · intro x hx i hi
    have no := out x.val ((mem x W).mp hx)
    have flip : P.opposite (P.opposite i.val) ≠ P.opposite i.val := by
      rw [P.inv]
      exact apart i i
    exact ((side i x).mp hi).elim (no _ (nonfixed i)) (no _ flip)

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N r : ℕ}

def active (N d : ℕ) : Finset (G.PadVertex P N d) := univ.filter (keepVertex G P)

theorem mem_active {x : G.PadVertex P N d} :
    x ∈ active G P N d ↔ keepVertex G P x := by simp [active]

theorem live_active (N d : ℕ) : live G P N d ⊆ active G P N d :=
  fun _ h => (mem_active G P).mpr (.inl h)

theorem active_zones (N d : ℕ) [DecidableEq (↥(active G P N d))] :
    ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
      (S : Finset (↥(active G P N d))),
      Zones A B S ∧ S.map (put (active G P N d)) = live G P N d ∧
      ∀ k, ∃ i, P.opposite i ≠ i ∧
        (A k).map (put (active G P N d)) = (P.part i).map Function.Embedding.inl ∧
        (B k).map (put (active G P N d)) =
          (P.part (P.opposite i)).map Function.Embedding.inl := by
  apply paired_zones (G.hostSides P (N := N) (d := d)) _ _ (live_active G P N d)
  · intro i x hx
    obtain ⟨v, _, rfl⟩ := mem_map.mp hx
    exact (mem_active G P).mpr (.inr rfl)
  · intro x hx off
    have old := ((mem_active G P).mp hx).resolve_left off
    rcases x with v | aux
    · by_contra no
      apply off
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro i hi
      by_contra hn
      exact no ⟨i, hn, mem_map.mpr ⟨v, (block_iff G P N d v i).mp hi, rfl⟩⟩
    · cases old
  · intro x hx i hi hit
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hit
    exact hi ((mem_live G P).mp hx i ((block_pad G P _ _).mpr (block_original G P N d hv)))

variable {G P} {Q : G.PadGraphs P N d}
    {C : Finset (G.padHost P Q).EdgeType} {J : SimpleGraph (G.PadVertex P N d)}
    {U : Fin r → Finset (↥C ⊕ J.edgeSet)}
    {A : (stripped G P Q C J U).Painting (Fin r)}
    {R F : Finset (G.padHost P Q).EdgeType} {T : Fin r → Finset (G.padHost P Q).EdgeType}

theorem Returned.inside (t : Returned G P Q C J U A R F T) (j : Fin r) :
    T j ⊆ (G.padHost P Q).inside (active G P N d) := by
  intro e he
  simp only [Graph.inside, mem_filter, mem_univ, true_and, mem_active]
  exact t.keep j e he

end
end MultiTotal.Stage
