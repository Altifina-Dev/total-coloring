import MultiHolder.Light
import TotalColoring.RouteCounts

/-! The selection menu on a multigraph uses the same oriented trials
and the same screening tests as in v66. We establish the positive support
and active incidence bounds on this menu, then apply the general counting
lemmas to its physical encounters, terminal cores and light contacts. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

private theorem multi_sum_readers {I J Q : Type} [Fintype I] [Fintype J] [DecidableEq Q]
    (U : I → Finset Q) (T : J → Finset Q) (p : Q) :
    (readers univ (Sum.elim U T) p).card ≤
      (readers univ U p).card + (readers univ T p).card := by
  simp only [readers, card_filter, Fintype.sum_sum_type]
  exact le_rfl

variable {Z V C P I J : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] [Fintype P] [Fintype I] [Fintype J]
    {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B b : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Multilink G X A j w θ B)
    (T : (D.multiMenu h).Parameters R)

theorem multi_active_full {q : Trial V C n} (hq : q ∈ (D.multiProcess h T).active) :
    0 < full S D.weights q := by
  have pos : 0 < (D.multiMenu h).weight q := (mem_filter.mp hq).2
  exact pos.trans_le ((D.multiMenu h).weight_bound q).2

theorem multi_active_incidence {K : ℕ} (support : D.RowSupport K) (v : Site V C n)
    (hv : v ∈ (D.multiMenu h).real) :
    ((D.multiMenu h).graph.incident v ∩ (D.multiProcess h T).active).card ≤
      Fintype.card C * routeCap n K := by
  obtain ⟨x, _, rfl⟩ := mem_map.mp hv
  refine D.visit_card support x _ ?_
  intro q hq
  obtain ⟨hi, ha⟩ := mem_inter.mp hq
  have pos := D.multi_active_full h T ha
  have he : Sum.inl x ∈ ({first q, last S q} : Finset (Site V C n)) :=
    (mem_filter.mp hi).2
  exact ⟨pos, D.real_end_visits pos (by simpa only [mem_insert, mem_singleton] using he)⟩

theorem multi_menu_counts {K : ℕ} (support : D.RowSupport K)
    (mask : Trial V C n → Finset (Trial V C n)) (Y : I → Finset (Site V C n))
    (U : J → Finset (Trial V C n)) {m m' a u u' : ℕ}
    (masks : ∀ p ∈ (D.multiProcess h T).active,
      (mask p ∩ (D.multiProcess h T).active).card ≤ m)
    (rev : ∀ p ∈ (D.multiProcess h T).active,
      (readers (D.multiProcess h T).active mask p).card ≤ m')
    (sets : ∀ i, Y i ⊆ (D.multiMenu h).real ∧ ((Y i).card : ℝ) ≤ d)
    (vertices : ∀ v ∈ (D.multiMenu h).real, (readers univ Y v).card ≤ a)
    (loads : ∀ i, (U i ∩ (D.multiProcess h T).active).card ≤ u)
    (reverseLoads : ∀ p ∈ (D.multiProcess h T).active, (readers univ U p).card ≤ u') :
    (D.multiProcess h T).Counts mask Y U
      (2 * ((d + 1) * (Fintype.card C * routeCap n K)))
      (max (d * (Fintype.card C * routeCap n K * m)) u) (m' * (2 * a) + u') :=
  (D.multiProcess h T).counts_of_incidence mask Y U (n := d) le_rfl
    (D.multi_active_incidence h T support) masks rev sets vertices loads reverseLoads

variable (F : D.Zones b) (Y : I → Finset (Site V C n)) (U : J → Finset (Trial V C n))

theorem multi_real_counts (E : ContactData (Trial V C n) V C P)
    (ends : ∀ p, E.ends p = ({p.2.1, p.2.2.1} : Finset V) ∩ S)
    {K L M N a u u' : ℕ} (ht : 0 ≤ E.t)
    (parts : ∀ s, (univ.filter fun v => E.weight s v ≠ 0).card ≤ M)
    (touches : ∀ v, (univ.filter fun s => E.weight s v ≠ 0).card ≤ N)
    (roots : ∀ y, F.core y = ∅ ∨ y ∈ F.core y)
    (support : D.RowSupport K)
    (size : ∀ p ∈ (D.multiProcess h T).active, (F.core p.2.2.1).card ≤ L)
    (sets : ∀ i, Y i ⊆ (D.multiMenu h).real ∧ ((Y i).card : ℝ) ≤ d)
    (vertices : ∀ v ∈ (D.multiMenu h).real, (readers univ Y v).card ≤ a)
    (loads : ∀ i, (U i ∩ (D.multiProcess h T).active).card ≤ u)
    (reverseLoads : ∀ p ∈ (D.multiProcess h T).active, (readers univ U p).card ≤ u') :
    let V₀ := Fintype.card C * routeCap n K
    let mask := Zones.maskCap n (Fintype.card C) K (L + 2 * N * M * Fintype.card C)
    (D.multiProcess h T).Counts (E.jointMask F.inspect) Y (Sum.elim U E.tests)
      (2 * ((d + 1) * V₀)) (max (d * (V₀ * mask)) (max u (M * V₀)))
      (mask * (2 * a) + (u' + 2 * N)) := by
  intro V₀ mask
  let active := (D.multiProcess h T).active
  have pos (q) (hq : q ∈ active) := D.multi_active_full h T hq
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
  refine D.multi_menu_counts h T support _ _ _ bound ?_ sets vertices ?_ ?_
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
    exact (multi_sum_readers U E.tests p).trans
      (Nat.add_le_add (reverseLoads p hp) (E.tests_readers touches p))

end
end TotalColoring.Oriented.System
