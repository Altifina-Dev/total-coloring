import MultiGroupBalance.Incidence
import MultiEarly.Boundary

/-! Lift the retained color classes from the compressed graph.
At live vertices all names survive and the vertex fiber is a singleton.
For a shore count, it suffices to compare membership at the endpoints
of each retained name. Empty representatives contribute nothing. -/

namespace MultiTotal.Expand

open Finset
open scoped Classical
noncomputable section

variable {V E W F : Type} {r : ℕ}

structure Names (G : Graph V E) (H : Graph W F) (f : V → W)
    (K : Finset F) (j : ↥K ↪ E) : Prop where
  a : ∀ e : ↥K, H.a e.val = f (G.a (j e))
  b : ∀ e : ↥K, H.b e.val = f (G.b (j e))

variable {G : Graph V E} {H : Graph W F} {f : V → W}
    (K : Finset F) (j : ↥K ↪ E) (Y : H.Painting (Fin r))

def classes (c : Fin r) : Finset E :=
  (univ.filter fun e : ↥K => Y.color e.val = c).map j

theorem mem_classes {c : Fin r} {e : E} :
    e ∈ classes K j Y c ↔ ∃ a : ↥K, Y.color a.val = c ∧ j a = e := by
  simp only [classes,mem_map,mem_filter,mem_univ,true_and]

theorem classes_subset (c : Fin r) : classes K j Y c ⊆ univ.map j := by
  intro e he
  obtain ⟨a,_,eq⟩ := (mem_classes K j Y).mp he
  exact mem_map.mpr ⟨a,mem_univ _,eq⟩

theorem separate : Pairwise fun c d => Disjoint (classes K j Y c) (classes K j Y d) := by
  intro c d ne
  refine disjoint_left.mpr ?_
  intro e he he'
  obtain ⟨a,ca,rfl⟩ := (mem_classes K j Y).mp he
  obtain ⟨b,cb,eq⟩ := (mem_classes K j Y).mp he'
  have := j.injective eq
  subst b
  exact ne (ca.symm.trans cb)

theorem avoid {R : Finset E} (dis : Disjoint (univ.map j) R) (c : Fin r) :
    Disjoint (classes K j Y c) R :=
  Disjoint.mono_left (classes_subset K j Y c) dis

namespace Names

variable {K j} (h : Names G H f K j)

include h

theorem inc {x : V} {e : ↥K} (hx : G.Inc x (j e)) : H.Inc (f x) e.val := by
  rw [Graph.Inc,h.a e,h.b e]
  exact hx.imp (congrArg f) (congrArg f)

theorem matching (c : Fin r) : G.Matching (classes K j Y c) := by
  intro x
  refine card_le_one.mpr ?_
  intro e he a ha
  obtain ⟨mem,incE⟩ := G.mem_star.mp he
  obtain ⟨mem',incA⟩ := G.mem_star.mp ha
  obtain ⟨u,cu,rfl⟩ := (mem_classes K j Y).mp mem
  obtain ⟨v,cv,rfl⟩ := (mem_classes K j Y).mp mem'
  exact congrArg j (Subtype.ext (Y.proper (h.inc incE) (h.inc incA) (cu.trans cv.symm)))

theorem hit {S : Finset V}
    (iso : ∀ x ∈ S, ∀ y, f y = f x → y = x)
    (live : ∀ x ∈ S, ∀ e, H.Inc (f x) e → e ∈ K) (x : V) (hx : x ∈ S) (c : Fin r) :
    (G.star (classes K j Y c) x).Nonempty ↔ Y.hit c (f x) := by
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨mem,incE⟩ := G.mem_star.mp he
    obtain ⟨a,ca,rfl⟩ := (mem_classes K j Y).mp mem
    exact ⟨a.val,h.inc incE,ca⟩
  rintro ⟨e,incE,col⟩
  let a : ↥K := ⟨e,live x hx e incE⟩
  refine ⟨j a,G.mem_star.mpr ⟨(mem_classes K j Y).mpr ⟨a,col,rfl⟩,?_⟩⟩
  have incA : H.Inc (f x) a.val := incE
  rw [Graph.Inc,h.a a,h.b a] at incA
  exact incA.imp (iso x hx _) (iso x hx _)

variable [DecidableEq E]

theorem boundary_ends (A : Finset V) (B : Finset W)
    (eq : ∀ e : ↥K, (G.a (j e) ∈ A ↔ f (G.a (j e)) ∈ B) ∧
                    (G.b (j e) ∈ A ↔ f (G.b (j e)) ∈ B)) (c : Fin r) :
    Shortcut.boundaryHits G (univ.map j) (classes K j Y c) A =
      (GroupBalance.count Y B K c : ℝ) := by
  rw [Shortcut.boundaryHits,inter_eq_left.mpr (classes_subset K j Y c),Nat.cast_inj]
  have hits : (A.filter fun x => (G.star (classes K j Y c) x).Nonempty).card =
      ∑ x ∈ A, (G.star (classes K j Y c) x).card := by
    rw [card_filter]
    refine sum_congr rfl fun x _ => ?_
    split
    next yes => exact le_antisymm (card_pos.mpr yes) (h.matching Y c x)
    next no => rw [not_nonempty_iff_eq_empty.mp no,card_empty]
  have counts : GroupBalance.count Y B K c =
      ∑ x ∈ B, (H.star (K.filter fun e => Y.color e = c) x).card := by
    refine sum_congr rfl fun x _ => congrArg card ?_
    ext e
    simp only [mem_filter,Graph.mem_star]
    tauto
  rw [hits,counts,G.sum_inc,H.sum_inc,classes,sum_map]
  refine sum_bij (fun e _ => e.val) ?_ ?_ ?_ ?_
  · intro e he
    exact mem_filter.mpr ⟨e.property,(mem_filter.mp he).2⟩
  · exact fun _ _ _ _ same => Subtype.ext same
  · intro e he
    obtain ⟨mem,col⟩ := mem_filter.mp he
    exact ⟨⟨e,mem⟩,mem_filter.mpr ⟨mem_univ _,col⟩,rfl⟩
  · intro e _
    simp only [h.a e,h.b e,(eq e).1,(eq e).2]

theorem boundary (A : Finset V) (B : Finset W) (eq : ∀ x, x ∈ A ↔ f x ∈ B) (c : Fin r) :
    Shortcut.boundaryHits G (univ.map j) (classes K j Y c) A =
      (GroupBalance.count Y B K c : ℝ) :=
  h.boundary_ends Y A B (fun _ => ⟨eq _,eq _⟩) c

end Names
end
end MultiTotal.Expand
