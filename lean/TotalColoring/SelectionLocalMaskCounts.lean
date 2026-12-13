import TotalColoring.SelectionLocalMask

/-!
# Local counts for the two screening rules

Physical encounters are charged to vertices visited by the reference
path. Terminal-core reads are charged only in its colour. The same
bounds control reverse reads under the core membership hypothesis.
-/

namespace TotalColoring.Oriented.System.Zones

open Finset Selection
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {S : Finset V} {n R B L : ℕ} {T τ b : ℝ} {D : System C S n T τ} (F : D.Zones b)

/-- A cap of L vertices per terminal core. -/
def maskCap (n colours B L : ℕ) :=
  (2 * n + 4) * (colours * routeCap n B) + L * routeCap n B + 1

omit [Fintype C] [DecidableEq C] in
theorem core_card (upper : ∀ y, 2 * F.m y ≤ L) (y : V) : (F.core y).card ≤ L :=
  Nat.cast_le.mp ((F.size y).trans (upper y))

variable (U : Finset (Trial V C n)) (pos : ∀ p ∈ U, 0 < full S D.weights p)

include pos in
theorem sameEnd_card (support : D.RowSupport B) (p : Trial V C n) :
    (F.sameEnd p ∩ U).card ≤ (F.core p.2.2.1).card * routeCap n B := by
  let row (x : V) := (F.sameEnd p ∩ U).filter (fun q => q.2.2.1 = x)
  have sub : F.sameEnd p ∩ U ⊆ (F.core p.2.2.1).biUnion row := by
    intro q hq
    have hit := (F.mem_sameEnd.mp (mem_inter.mp hq).1).2
    exact mem_biUnion.mpr ⟨q.2.2.1, hit, mem_filter.mpr ⟨hq, rfl⟩⟩
  have count (x : V) : (row x).card ≤ routeCap n B := by
    refine D.through_card support p.1 x _ ?_
    intro q hq
    obtain ⟨h, rfl⟩ := mem_filter.mp hq
    obtain ⟨he, hu⟩ := mem_inter.mp h
    have hp := pos q hu
    exact ⟨hp, (F.mem_sameEnd.mp he).1, List.mem_toFinset.mpr (last_mem (D.valid q hp).2.1)⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  simpa only [sum_const, smul_eq_mul] using
    sum_le_sum (s := F.core p.2.2.1) (fun x _ => count x)

include pos in
theorem inspect_card (support : D.RowSupport B) (p : Trial V C n)
    (size : (F.core p.2.2.1).card ≤ L) :
    (F.inspect p ∩ U).card ≤ maskCap n (Fintype.card C) B L := by
  have physical : (encounters p ∩ U).card ≤ (2 * n + 4) * (Fintype.card C * routeCap n B) := by
    refine le_trans (D.visits_card_of_set support (visits p) _ ?_)
      (Nat.mul_le_mul_right _ (visits_card p))
    intro q hq
    exact ⟨pos q (mem_inter.mp hq).2, common_visit (mem_inter.mp hq).1⟩
  have terminal := (F.sameEnd_card U pos support p).trans (Nat.mul_le_mul_right _ size)
  have sub : F.inspect p ∩ U ⊆ insert p ((encounters p ∩ U) ∪ (F.sameEnd p ∩ U)) := by
    intro q hq
    obtain ⟨hi, hu⟩ := mem_inter.mp hq
    rcases mem_insert.mp hi with eq | h
    · exact mem_insert.mpr (.inl eq)
    · exact mem_insert_of_mem (mem_union.mpr ((mem_union.mp h).imp
        (fun a => mem_inter.mpr ⟨a, hu⟩) (fun a => mem_inter.mpr ⟨a, hu⟩)))
  exact ((card_le_card sub).trans (card_insert_le _ _)).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add physical terminal)) 1)

include pos in
theorem readers_card (roots : ∀ y, F.core y = ∅ ∨ y ∈ F.core y)
    (support : D.RowSupport B) (p : Trial V C n) (size : (F.core p.2.2.1).card ≤ L) :
    (readers U F.inspect p).card ≤ maskCap n (Fintype.card C) B L := by
  rw [F.inspect_readers roots]
  exact F.inspect_card U pos support p size

section Menu

variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J] {d : ℕ}
  {τ₁ w θ balance : ℝ} {G : SimpleGraph Z} [DecidableRel G.Adj]
  {X : Finset Z} {parts : Finset (Finset Z)} {j : Z ↪ V}
  {H : System C S n (τ₁ / d) τ} (F : H.Zones b) (link : H.Link G X parts j w θ balance)
  (params : (H.menu link).Parameters R)

/-- Supply the counts to the two-rule outcome theorem. A core bound
is used only at the terminal vertex of an active path. -/
theorem screened_counts (roots : ∀ y, F.core y = ∅ ∨ y ∈ F.core y)
    (support : H.RowSupport B)
    (size : ∀ p ∈ (H.processData link params).active, (F.core p.2.2.1).card ≤ L)
    (Y : I → Finset (Site V C n)) (tests : J → Finset (Trial V C n)) {a u u' : ℕ}
    (sets : ∀ i, Y i ⊆ (H.menu link).real ∧ ((Y i).card : ℝ) ≤ d)
    (vertices : ∀ v ∈ (H.menu link).real, (readers univ Y v).card ≤ a)
    (loads : ∀ j, (tests j ∩ (H.processData link params).active).card ≤ u)
    (reverseLoads : ∀ p ∈ (H.processData link params).active,
      (readers univ tests p).card ≤ u') :
    let M := maskCap n (Fintype.card C) B L
    (H.processData link params).Counts F.inspect Y tests
      (2 * ((d + 1) * (Fintype.card C * routeCap n B)))
      (max (d * (Fintype.card C * routeCap n B * M)) u) (M * (2 * a) + u') := by
  let active := (H.processData link params).active
  have positive (p) (hp : p ∈ active) := H.active_full link params hp
  exact H.menu_counts link params support F.inspect Y tests
    (fun p hp => F.inspect_card active positive support p (size p hp))
    (fun p hp => F.readers_card active positive roots support p (size p hp))
    sets vertices loads reverseLoads

end Menu

end
end TotalColoring.Oriented.System.Zones
