import TotalColoring.LateTriples

/-! Give the assigned sign the value opposite to a fixed slot.
If only one of a triple's slots is controlled by a remaining sign,
satisfy that triple first. Future assignments preserve all three
values. In the other case every choice can be made in parallel. -/

namespace TotalColoring.LateChoice.Triples

open Finset
open scoped Classical
noncomputable section

variable {I X B : Type} [Fintype X] [DecidableEq X] [DecidableEq B]
    {T : I → Finset X} {v : X → B} (h : Triples T v)

def Split (T : I → Finset X) (v : X → B) (label : X → Bool ≃ Bool) (f : B → Bool) (i : I) :=
  ∃ x ∈ T i, ∃ y ∈ T i, label x (f (v x)) ≠ label y (f (v y))

omit [Fintype X] [DecidableEq X] in
private theorem parallel (r : I ↪ B) (rep : ∀ i, ∃ x ∈ T i, v x = r i)
    (label : X → Bool ≃ Bool) (s : Finset I) (f : B → Bool)
    (free : ∀ i ∈ s, ∃ x ∈ T i, v x ∉ s.image r) :
    ∃ g : B → Bool, (∀ b ∉ s.image r, g b = f b) ∧ ∀ i ∈ s, Split T v label g i := by
  choose x hx hv using rep
  have pick (i : I) : ∃ y ∈ T i, i ∈ s → v y ∉ s.image r := by
    by_cases hi : i ∈ s
    · obtain ⟨y, hy, outside⟩ := free i hi
      exact ⟨y, hy, fun _ => outside⟩
    · exact ⟨x i, hx i, fun a => (hi a).elim⟩
  choose y hy out using pick
  let value := fun i => (label (x i)).symm (!(label (y i) (f (v (y i)))))
  let g (b : B) := if b ∈ s.image r then Function.extend r value f b else f b
  refine ⟨g, fun _ hb => ite_eq_right hb, ?_⟩
  intro i hi
  refine ⟨x i, hx i, y i, hy i, ?_⟩
  have eq : g (r i) = value i := by
    rw [show g (r i) = Function.extend r value f (r i) from ite_eq_left
      (mem_image_of_mem r hi), r.injective.extend_apply]
  have keep : g (v (y i)) = f (v (y i)) := ite_eq_right (out i hi)
  rw [hv, eq, keep]
  simp [value]

include h

theorem solve (r : I ↪ B) (rep : ∀ i, ∃ x ∈ T i, v x = r i)
    (label : X → Bool ≃ Bool) (s : Finset I) (f : B → Bool) :
    ∃ g : B → Bool, (∀ b ∉ s.image r, g b = f b) ∧ ∀ i ∈ s, Split T v label g i := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    rcases h.peel r s with free | ⟨i, hi, small⟩
    · exact parallel r rep label s f free
    obtain ⟨x, hx, hv⟩ := rep i
    have mem : v x ∈ s.image r := hv.symm ▸ mem_image_of_mem r hi
    have fixed (y) (hy : y ∈ T i) (ne : y ≠ x) : v y ∉ s.image r := by
      intro a
      exact ne ((card_le_one.mp small) y (mem_filter.mpr ⟨hy, a⟩) x (mem_filter.mpr ⟨hx, mem⟩))
    have other : ∃ y ∈ T i, y ≠ x := by
      by_contra! no
      have low := card_le_card (show T i ⊆ {x} from
        fun y hy => mem_singleton.mpr (no y hy))
      rw [h.three, card_singleton] at low
      omega
    obtain ⟨y, hy, ne⟩ := other
    have fy := fixed y hy ne
    let value := (label x).symm (!(label y (f (v y))))
    let f' := Function.update f (v x) value
    obtain ⟨g, agree, good⟩ := ih (s.erase i) (erase_ssubset hi) f'
    have keep (b) (hb : b ∉ s.image r) : g b = f b := by
      have ne' : b ≠ v x := fun e => hb (e.symm ▸ mem)
      rw [agree b (fun a => hb (image_mono r (erase_subset _ _) a))]
      exact Function.update_of_ne ne' _ _
    refine ⟨g, keep, ?_⟩
    intro j hj
    by_cases e : j = i
    · subst j
      refine ⟨x, hx, y, hy, ?_⟩
      have out : v x ∉ (s.erase i).image r := by
        rw [hv]
        intro hit
        obtain ⟨k, hk, eq⟩ := mem_image.mp hit
        exact (mem_erase.mp hk).1 (r.injective eq)
      rw [keep _ fy, agree _ out]
      simp [f', value]
    · exact good j (mem_erase.mpr ⟨e, hj⟩)

theorem split_all [Fintype I] (label : X → Bool ≃ Bool) :
    ∃ f : B → Bool, ∀ i, Split T v label f i := by
  obtain ⟨r, hr⟩ := h.representatives
  obtain ⟨g, _, good⟩ := h.solve r hr label univ (fun _ => false)
  exact ⟨g, fun i => good i (mem_univ i)⟩

end
end TotalColoring.LateChoice.Triples
