import MultiTransfer.Relations
import MultiTransfer.ContactSize

/-! Initial sets for Section 10. Include the centers in neighborhoods.
For incidence we may enlarge a part to its whole padded block and
take all vertices of nonzero light contact, for every color. -/

namespace MultiTotal.Holder

open Finset
open scoped Classical
noncomputable section

variable {V Y : Type} [Fintype V] [Fintype Y]

set_option maxHeartbeats 1300000 in
theorem graph_incidence {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ}
    (j : V ↪ Y) (degrees : ∀ x, H.degree x ≤ d) :
    Incidence (fun x y => y ∈ (H.neighborFinset x).map j) d := by
  constructor
  · intro x
    refine le_trans (card_le_card (t := (H.neighborFinset x).map j)
      (fun _ hy => by have aux := mem_fibers.mp hy; exact aux)) ?_
    rw [card_map, SimpleGraph.card_neighborFinset_eq_degree]
    exact degrees x
  intro y
  by_cases hit : ∃ v, j v = y
  · obtain ⟨v,rfl⟩ := hit
    refine le_trans (card_le_card (t := H.neighborFinset v) ?_) ?_
    · intro x hx
      have hit' := mem_fibers.mp hx
      change j v ∈ (H.neighborFinset x).map j at hit'
      obtain ⟨w,hw,eq⟩ := mem_map.mp hit'
      have := j.injective eq
      subst w
      exact (H.mem_neighborFinset v _).mpr ((H.mem_neighborFinset x _).mp hw).symm
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact degrees v
  refine le_trans (card_le_card (t := ∅) ?_) (by simp)
  intro x hx
  have hit' := mem_fibers.mp hx
  change y ∈ (H.neighborFinset x).map j at hit'
  obtain ⟨v,_,eq⟩ := mem_map.mp hit'
  exact (hit ⟨v,eq⟩).elim

theorem embedded (j : V ↪ Y) : Incidence (fun x y => j x = y) 1 := by
  constructor
  · exact fun _ => card_le_one.mpr fun _ hy _ hz => (mem_fibers.mp hy).symm.trans (mem_fibers.mp hz)
  exact fun _ => card_le_one.mpr fun _ hx _ hz =>
    j.injective ((mem_fibers.mp hx).trans (mem_fibers.mp hz).symm)

theorem family_incidence (U : Finset (Finset Y)) {a b : ℕ}
    (load : ∀ y, (U.filter fun Z => y ∈ Z).card ≤ a) (size : ∀ Z ∈ U, Z.card ≤ b) :
    Incidence (fun Z : ↥U => fun y => y ∈ Z.val) (a+b) := by
  constructor
  · intro Z
    exact (card_le_card (t := Z.val) fun _ hy => by have aux := mem_fibers.mp hy; exact aux).trans
      ((size Z.val Z.property).trans (Nat.le_add_left _ _))
  intro y
  let i : ↥U ↪ Finset Y := ⟨Subtype.val,Subtype.val_injective⟩
  rw [← card_map i]
  refine le_trans (card_le_card ?_) ((load y).trans (Nat.le_add_right _ _))
  intro Z hZ
  obtain ⟨W,hW,rfl⟩ := mem_map.mp hZ
  exact mem_filter.mpr ⟨W.property,(by have aux := mem_fibers.mp hW; exact aux)⟩

variable (H : SimpleGraph V) [DecidableRel H.Adj] (j : V ↪ Y) (U : Finset (Finset Y))
    (near : Y → Finset Y) {P : Type} [Fintype P] (f : P → Y → ℝ)

def roots : Y ⊕ V ⊕ ↥U ⊕ P → Y → Prop :=
  Sum.elim (fun x y => x = y ∨ y ∈ near x)
    (Sum.elim (fun x y => j x = y ∨ y ∈ (H.neighborFinset x).map j)
      (Sum.elim (fun Z y => y ∈ Z.val) (fun s y => f s y ≠ 0)))

def rootBound (N d : ℕ) :=
  (1+d) + ((1+d) + (((d+2)+4002*N*d) + (d+(N+2)*d*d)))

variable {H near} {O : Finset V} {W : Finset (Finset V)} {z θ : ℝ} {d N : ℕ}

theorem roots_incidence (hc : First.Contacts H d z O W)
    (cap : ∀ x, (near x).card ≤ d)
    (sym : ∀ x y, x ∈ near y → y ∈ near x)
    (load : ∀ y, (U.filter fun Z => y ∈ Z).card ≤ d+2)
    (size : ∀ Z ∈ U, Z.card ≤ 4002*N*d)
    (targets : ∀ s ∈ W, s.card ≤ (N+2)*d) :
    Incidence (roots H j U near (First.Contacts.light H d θ O W j)) (rootBound N d) := by
  have hn : Incidence (fun x y => y ∈ near x) d :=
    ⟨fun x => (card_le_card fun _ hy => by have aux := mem_fibers.mp hy; exact aux).trans (cap x),
      fun y => (card_le_card fun x hx => sym y x (by have aux := mem_fibers.mp hx; exact aux)).trans (cap y)⟩
  refine ((diagonal Y).either hn).cases (((embedded j).either
    (graph_incidence j hc.degrees)).cases ((family_incidence U load size).cases ?_))
  constructor
  · intro s
    exact (card_le_card fun _ hy => mem_filter.mpr ⟨mem_univ _,(by have aux := mem_fibers.mp hy; exact aux)⟩).trans
      ((hc.light_support j θ targets s).trans (Nat.le_add_left _ _))
  intro y
  exact (card_le_card fun _ hs => mem_filter.mpr ⟨mem_univ _,(by have aux := mem_fibers.mp hs; exact aux)⟩).trans
    ((hc.light_incidence j θ y).trans (Nat.le_add_right _ _))

end
end MultiTotal.Holder
