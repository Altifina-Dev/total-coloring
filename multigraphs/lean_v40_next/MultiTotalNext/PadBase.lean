import MultiTotalNext.PadUnion

/-!
## The nonvirtual edge names

The original edges left after extracting the cores keep their names.
A fixed-point-free involution on an extra vertex type supplies the
auxiliary matching. All remaining new vertices are isolated for now.
-/

namespace MultiTotal.Graph

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V E X Y : Type} (G : Graph V E) (L : Finset E)

private theorem memPadInside [Fintype E] {U : Finset V} {e : E} :
    e ∈ G.inside U ↔ G.a e ∈ U ∧ G.b e ∈ U := by simp [inside]

private theorem memPadBundle [Fintype E] {x y : V} {e : E} :
    e ∈ G.bundle x y ↔ x ≠ y ∧ G.Inc x e ∧ G.Inc y e := by simp [bundle]

def liftCopies (Y : Type) : Graph (V ⊕ Y) L where
  a e := .inl (G.a e.val)
  b e := .inl (G.b e.val)
  ne e h := G.ne e.val (Sum.inl.inj h)

theorem liftCopies_deg (Y : Type) (v : V) :
    (G.liftCopies L Y).deg (.inl v) = (G.star L v).card := by
  refine card_bij (fun e _ => e.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro e he
    exact G.mem_star.mpr ⟨e.property, by simpa [Inc, liftCopies] using
      ((G.liftCopies L Y).mem_star.mp he).2⟩
  · intro e he
    obtain ⟨hl, inc⟩ := G.mem_star.mp he
    refine ⟨⟨e, hl⟩, (G.liftCopies L Y).mem_star.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    simpa [Inc, liftCopies] using inc

theorem liftCopies_new (v : Y) : (G.liftCopies L Y).deg (.inr v) = 0 := by
  rw [deg, card_eq_zero]
  ext e
  simp [Inc, liftCopies]

theorem liftCopies_mu [Fintype V] [Fintype E] [Fintype Y] :
    (G.liftCopies L Y).mu ≤ G.mu := by
  refine Finset.sup_le fun v _ => Finset.sup_le fun w _ => ?_
  cases v with
  | inr y =>
    have eq : (G.liftCopies L Y).bundle (.inr y) w = ∅ := by
      ext e
      simp [bundle, Inc, liftCopies]
    simp [eq]
  | inl v =>
    cases w with
    | inr y =>
      have eq : (G.liftCopies L Y).bundle (.inl v) (.inr y) = ∅ := by
        ext e
        simp [bundle, Inc, liftCopies]
      simp [eq]
    | inl w =>
      refine le_trans ?_ (G.bundle_le v w)
      refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
      intro e he
      rw [mem_coe, memPadBundle] at he ⊢
      simp [Inc, liftCopies] at he ⊢
      exact he

theorem liftCopies_inside [Fintype E] (U : Finset (V ⊕ Y)) :
    ((G.liftCopies L Y).inside U).card ≤ (G.inside U.toLeft).card := by
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro e he
  rw [mem_coe, memPadInside] at he ⊢
  simpa [liftCopies] using he

variable (peer : X → X) (inv : Function.Involutive peer) (fixed : ∀ x, peer x ≠ x)

def portGraph (V Y : Type) (peer : X → X) (inv : Function.Involutive peer)
    (fixed : ∀ x, peer x ≠ x) : SimpleGraph (V ⊕ X ⊕ Y) where
  Adj
  | .inr (.inl x), .inr (.inl y) => peer x = y
  | _, _ => False
  symm.symm v w h := by
    rcases v with x | p | a <;> rcases w with y | q | b <;> try exact h
    exact h ▸ inv p
  loopless.irrefl v h := by
    rcases v with x | p | a
    · exact h
    · exact fixed p h
    · exact h

abbrev padBase (Y : Type) :=
  (G.liftCopies L (X ⊕ Y)).overlay (simpleNames (portGraph V Y peer inv fixed))

variable [Fintype V] [Fintype X] [Fintype Y]

theorem padBase_orig (Y : Type) [Fintype Y] (v : V) :
    (G.padBase L peer inv fixed Y).deg (.inl v) = (G.star L v).card := by
  rw [padBase, overlay_deg, liftCopies_deg, simpleNames_deg, ← card_neighborFinset_eq_degree]
  have eq : (portGraph V Y peer inv fixed).neighborFinset (.inl v) = ∅ := by
    ext w
    rw [mem_neighborFinset]
    rcases w with x | p | a <;> simp [portGraph]
  rw [eq, card_empty, Nat.add_zero]

theorem padBase_port (Y : Type) [Fintype Y] (p : X) :
    (G.padBase L peer inv fixed Y).deg (.inr (.inl p)) = 1 := by
  rw [padBase, overlay_deg, liftCopies_new, Nat.zero_add, simpleNames_deg,
    ← card_neighborFinset_eq_degree]
  apply card_eq_one.mpr
  refine ⟨.inr (.inl (peer p)), ?_⟩
  ext w
  rw [mem_neighborFinset]
  rcases w with x | q | a <;> simp [portGraph, eq_comm]

theorem padBase_zero (y : Y) :
    (G.padBase L peer inv fixed Y).deg (.inr (.inr y)) = 0 := by
  rw [padBase, overlay_deg, liftCopies_new, Nat.zero_add, simpleNames_deg,
    ← card_neighborFinset_eq_degree, card_eq_zero]
  ext w
  rw [mem_neighborFinset]
  rcases w with x | p | a <;> simp [portGraph]

theorem padBase_mu [Fintype E] (hm : G.mu ≤ 2) :
    (G.padBase L peer inv fixed Y).mu ≤ 2 := by
  apply overlay_mu _ _ ((G.liftCopies_mu L).trans hm) ((simpleNames_mu _).trans (by decide))
  intro e
  have adj := simpleNames_adj (portGraph V Y peer inv fixed) e
  generalize (simpleNames (portGraph V Y peer inv fixed)).a e = v at adj ⊢
  generalize (simpleNames (portGraph V Y peer inv fixed)).b e = w at adj ⊢
  rcases v with x | p | a <;> rcases w with y | q | b <;> try exact False.elim adj
  ext f
  simp [bundle, Inc, liftCopies]

theorem padBase_inside [Fintype E] (U : Finset (V ⊕ X ⊕ Y))
    (out : ∀ v ∈ U, ∃ x, v = .inl x) :
    ((G.padBase L peer inv fixed Y).inside U).card ≤ (G.inside U.toLeft).card := by
  have eq : (simpleNames (portGraph V Y peer inv fixed)).inside U = ∅ := by
    refine eq_empty_of_forall_notMem fun e he => ?_
    have adj := simpleNames_adj (portGraph V Y peer inv fixed) e
    obtain ⟨a, b⟩ := ((simpleNames (portGraph V Y peer inv fixed)).memPadInside).mp he
    obtain ⟨x, hx⟩ := out _ a
    obtain ⟨y, hy⟩ := out _ b
    rw [hx, hy] at adj
    exact adj
  rw [padBase, overlay_inside, eq, card_empty, Nat.add_zero]
  exact G.liftCopies_inside L U

end
end MultiTotal.Graph
