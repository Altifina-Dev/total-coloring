import TotalColoring.ContactCard
import TotalColoring.RouteCharge
import TotalColoring.SelectionLocalGrowth

/-! The contact tests have bounded supports in both directions. The
extra inspection cost can be absorbed into the same polynomial as the
terminal cores by increasing the core parameter used for counting. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

private theorem sum_readers {I J Q : Type} [Fintype I] [Fintype J] [DecidableEq Q]
    (U : I → Finset Q) (T : J → Finset Q) (p : Q) :
    (readers univ (Sum.elim U T) p).card ≤
      (readers univ U p).card + (readers univ T p).card := by
  let L := (readers univ U p).image (Sum.inl : I → I ⊕ J)
  let R := (readers univ T p).image (Sum.inr : J → I ⊕ J)
  have sub : readers univ (Sum.elim U T) p ⊆ L ∪ R := by
    intro i hi
    have read := (mem_filter.mp hi).2
    cases i with
    | inl i => exact mem_union_left _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, read⟩, rfl⟩)
    | inr i => exact mem_union_right _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, read⟩, rfl⟩)
  exact ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add card_image_le card_image_le)

variable {Z V C P I J : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] [Fintype P] [Fintype I] [Fintype J]
    {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B b : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)
    (T : (D.menu h).Parameters R) (F : D.Zones b)
    (Y : I → Finset (Site V C n)) (U : J → Finset (Trial V C n))

theorem real_counts (E : ContactData (Trial V C n) V C P)
    (ends : ∀ p, E.ends p = ({p.2.1, p.2.2.1} : Finset V) ∩ S)
    {K L M N a u u' : ℕ} (ht : 0 ≤ E.t)
    (parts : ∀ s, (univ.filter fun v => E.weight s v ≠ 0).card ≤ M)
    (touches : ∀ v, (univ.filter fun s => E.weight s v ≠ 0).card ≤ N)
    (roots : ∀ y, F.core y = ∅ ∨ y ∈ F.core y)
    (support : D.RowSupport K)
    (size : ∀ p ∈ (D.processData h T).active, (F.core p.2.2.1).card ≤ L)
    (sets : ∀ i, Y i ⊆ (D.menu h).real ∧ ((Y i).card : ℝ) ≤ d)
    (vertices : ∀ v ∈ (D.menu h).real, (readers univ Y v).card ≤ a)
    (loads : ∀ i, (U i ∩ (D.processData h T).active).card ≤ u)
    (reverseLoads : ∀ p ∈ (D.processData h T).active, (readers univ U p).card ≤ u') :
    let V₀ := Fintype.card C * routeCap n K
    let mask := Zones.maskCap n (Fintype.card C) K (L + 2 * N * M * Fintype.card C)
    (D.processData h T).Counts (E.jointMask F.inspect) Y (Sum.elim U E.tests)
      (2 * ((d + 1) * V₀)) (max (d * (V₀ * mask)) (max u (M * V₀)))
      (mask * (2 * a) + (u' + 2 * N)) := by
  intro V₀ mask
  let active := (D.processData h T).active
  have pos (q) (hq : q ∈ active) := D.active_full h T hq
  have inc (v) : (active.filter (fun p => v ∈ E.ends p)).card ≤ V₀ := by
    refine D.visit_card support v _ ?_
    intro p hp
    obtain ⟨ha, he⟩ := mem_filter.mp hp
    rw [ends] at he
    have mapped : (embed V C (Route V n) v) ∈
        (({p.2.1, p.2.2.1} : Finset V) ∩ S).map (embed V C (Route V n)) :=
      mem_map.mpr ⟨v, he, rfl⟩
    rw [real_ends_map] at mapped
    have hit : Sum.inl v ∈ ({first p, last S p} : Finset (Site V C n)) :=
      (mem_inter.mp mapped).1
    exact ⟨pos p ha, D.real_end_visits (pos p ha) (by
      simpa only [mem_insert, mem_singleton] using hit)⟩
  have bound (p) (hp : p ∈ active) : (E.jointMask F.inspect p ∩ active).card ≤ mask := by
    rw [E.jointMask_of_self F.inspect p (mem_insert_self _ _), union_inter_distrib_right]
    refine ((card_union_le _ _).trans (Nat.add_le_add (F.inspect_card active pos support p
      (size p hp)) (E.mask_card active ht parts touches inc p))).trans_eq ?_
    unfold mask Zones.maskCap V₀
    ring
  refine D.menu_counts h T support _ _ _ bound ?_ sets vertices ?_ ?_
  · intro p hp
    refine le_trans (card_le_card ?_) (bound p hp)
    intro q hq
    obtain ⟨ha, hm⟩ := mem_filter.mp hq
    exact mem_inter.mpr ⟨E.jointMask_symm _ (F.inspect_symm roots) q p hm, ha⟩
  · intro i
    cases i with
    | inl i => exact (loads i).trans (le_max_left _ _)
    | inr i => exact (E.tests_card active parts inc i).trans (le_max_right _ _)
  · intro p hp
    exact (sum_readers U E.tests p).trans
      (Nat.add_le_add (reverseLoads p hp) (E.tests_readers touches p))

end
end TotalColoring.Oriented.System
