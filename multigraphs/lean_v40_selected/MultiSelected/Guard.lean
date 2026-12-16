import MultiHolder.Light
import MultiHolder.MenuScreen
import MultiTransfer.Average
import TotalColoring.FlowProtect
import TotalColoring.FlowEnds

/-!
# Endpoint loss on the multigraph menu

The transfer loss uses the union of the neighborhoods of the transferred
ends in each color. Its average directly bounds the excluded mass in
the oriented rows. The last step adds the separate loss from already
used vertices and inserted pairs, as in v66 FlowProtect.
-/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Multilink G X A j w θ B)

def multi_protectNear (y : V) : Finset V :=
  S.filter fun v => v ≠ y ∧ Sum.inl v ∈ (D.multiMenu h).graph.closed (.inl y)

def multi_protectEnds (U : C → Finset V) (c : C) : Finset V :=
  univ.biUnion U ∪ (U c).biUnion (D.multi_protectNear h)

abbrev multi_avoidMass (H : Transfers V C) (x : V) :=
  ∑ p ∈ ((D.multiMenu h).graph.incident (.inl x)).filter H.badRoute, full S D.weights p

theorem multi_protectEnds_sub (U : C → Finset V) (incl : ∀ c, U c ⊆ S) (c : C) :
    D.multi_protectEnds h U c ⊆ S := by
  intro v hv
  rcases mem_union.mp hv with all | near
  · obtain ⟨i, _, hit⟩ := mem_biUnion.mp all
    exact incl i hit
  · obtain ⟨y, _, hit⟩ := mem_biUnion.mp near
    exact (mem_filter.mp hit).1

section Neighborhood

variable (s : D.Screen) (eq : s.near = MultiTotal.First.Contacts.near G d θ X A j)
include eq

theorem multi_protectNear_eq (y : V) (hy : y ∈ S) :
    D.multi_protectNear h y = s.near y := by
  ext v
  have he : embed V C (Route V n) v ∈
      ((D.multiMenu h).graph.closed (.inl y)).erase (.inl y) ↔ v ∈ s.near y := by
    rw [D.multi_erased h s eq y hy, mem_map']
  constructor
  · intro hv
    obtain ⟨_, ne, near⟩ := mem_filter.mp hv
    exact he.mp (mem_erase.mpr ⟨fun same => ne (Sum.inl.inj same), near⟩)
  · intro hv
    obtain ⟨ne, near⟩ := mem_erase.mp (he.mpr hv)
    exact mem_filter.mpr ⟨s.sub y hv, fun same => ne (congrArg Sum.inl same), near⟩

theorem multi_protectEnds_eq (U : C → Finset V) (incl : ∀ c, U c ⊆ S) (c : C) :
    D.multi_protectEnds h U c = univ.biUnion U ∪ D.neighborsOf s U c := by
  unfold multi_protectEnds neighborsOf guardNear
  apply congrArg (fun Z => univ.biUnion U ∪ Z)
  ext v
  simp only [mem_biUnion]
  exact exists_congr fun y => and_congr_right fun hy => by
    rw [D.multi_protectNear_eq h s eq y (incl c hy)]

theorem multi_protect_avg (U : C → Finset V) (incl : ∀ c, U c ⊆ S)
    (x : V) (outside : ∀ c, x ∉ U c) {t : ℝ} (test : D.averageLoss s U x ≤ t) :
    ∑ c, ((if x ∈ D.multi_protectEnds h U c then (1:ℝ) else 0) +
      ∑ y ∈ D.multi_protectEnds h U c, mass D.weights c x y) ≤ (Fintype.card C : ℝ) * t := by
  rcases Nat.eq_zero_or_pos (Fintype.card C) with empty | pos
  · have zero : (univ : Finset C) = ∅ := card_eq_zero.mp (card_univ.trans empty)
    rw [zero, sum_empty, empty, Nat.cast_zero, zero_mul]
  have cp : (0 : ℝ) < Fintype.card C := Nat.cast_pos.mpr pos
  rw [averageLoss, one_div, inv_mul_le_iff₀ cp] at test
  refine le_trans (sum_le_sum ?_) test
  intro c _
  have no : x ∉ univ.biUnion U := by
    intro hx
    obtain ⟨k, _, hk⟩ := mem_biUnion.mp hx
    exact outside k hk
  rw [D.multi_protectEnds_eq h s eq U incl c]
  simp only [mem_union, no, false_or, add_assoc]
  refine add_le_add le_rfl ?_
  exact protect_union _ (D.neighborsOf s U c) (univ.biUnion U) (mass D.weights c x)
    (D.protect_mass_nn c x) (le_of_eq (union_comm _ _))

end Neighborhood

theorem multi_protect_row_loss (H : Transfers V C) (incl : ∀ c, H.ends c ⊆ S)
    (x : V) (hx : x ∈ S) (c : C) :
    ∑ p ∈ ((D.multiMenu h).graph.row (.inl x) c).filter H.badEnd, full S D.weights p ≤
      (if x ∈ H.ends c then (1:ℝ) else 0) + ∑ y ∈ H.ends c, mass D.weights c x y := by
  let M := D.multiMenu h
  let R := M.graph.row (.inl x) c
  have nn (p : Trial V C n) : 0 ≤ full S D.weights p := M.nonneg p
  by_cases hit : x ∈ H.ends c
  · rw [ite_eq_left hit]
    refine le_trans ?_ (le_add_of_nonneg_right
      (sum_nonneg fun y _ => D.protect_mass_nn c x y))
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => nn p).trans
      (M.upper (.inl x) c)
  rw [ite_eq_right hit, zero_add]
  let pieces (y : V) := R.filter fun p => M.other (.inl x) p = .inl y
  have sub (p) (hp : p ∈ R.filter H.badEnd) : ∃ y ∈ H.ends c, p ∈ pieces y := by
    obtain ⟨row, bad⟩ := mem_filter.mp hp
    have color : p.1 = c := (mem_filter.mp (mem_inter.mp row).2).2
    have charge (y : V) (hy : y ∈ H.ends c) (endpt : Sum.inl y ∈ M.graph.ends p) :
        ∃ v ∈ H.ends c, p ∈ pieces v := by
      rw [M.endpoints row, mem_insert, mem_singleton] at endpt
      have ne : Sum.inl y ≠ (Sum.inl x : Site V C n) := by
        intro eq
        exact hit (Sum.inl.inj eq ▸ hy)
      exact ⟨y, hy, mem_filter.mpr ⟨row, (endpt.resolve_left ne).symm⟩⟩
    unfold Transfers.badEnd at bad
    rw [color] at bad
    rcases bad with a | b
    · exact charge p.2.1 a (mem_insert_self _ _)
    · apply charge p.2.2.1 b
      change Sum.inl p.2.2.1 ∈ ({first p, last S p} : Finset (Site V C n))
      simp [last, incl c b]
  refine (protect_cover (R.filter H.badEnd) (H.ends c) pieces (full S D.weights) nn sub).trans ?_
  apply sum_le_sum
  intro y hy
  exact (real_entry S M.graph.closed D.weights D.symmetric x hx y (incl c hy) c).le

theorem multi_protect_endpoint (H : Transfers V C) (s : D.Screen)
    (near : s.near = MultiTotal.First.Contacts.near G d θ X A j)
    (U : C → Finset V) (incl : ∀ c, U c ⊆ S)
    (eq : H.ends = D.multi_protectEnds h U) (x : V) (hx : x ∈ S) (outside : ∀ c, x ∉ U c)
    {t : ℝ} (test : D.averageLoss s U x ≤ t) :
    ∑ p ∈ ((D.multiMenu h).graph.incident (.inl x)).filter H.badEnd, full S D.weights p ≤
      (Fintype.card C : ℝ) * t := by
  let M := D.multiMenu h
  let rows (c : C) := (M.graph.row (.inl x) c).filter H.badEnd
  have sub (p) (hp : p ∈ (M.graph.incident (.inl x)).filter H.badEnd) :
      ∃ c ∈ univ, p ∈ rows c := by
    obtain ⟨hit, bad⟩ := mem_filter.mp hp
    obtain ⟨c, hc, row⟩ := (M.graph.incident_rows (.inl x) p).mp hit
    exact ⟨c, hc, mem_filter.mpr ⟨row, bad⟩⟩
  have valid : ∀ c, H.ends c ⊆ S := by rw [eq]; exact D.multi_protectEnds_sub h U incl
  refine (protect_cover _ univ rows (full S D.weights) M.nonneg sub).trans ?_
  refine le_trans ?_ (D.multi_protect_avg h s near U incl x outside test)
  apply sum_le_sum
  intro c _
  have bound := D.multi_protect_row_loss h H valid x hx c
  rw [eq] at bound
  exact bound

variable (T : (D.multiMenu h).Parameters R) (H : Transfers V C) (s : D.Screen)
    (near : s.near = MultiTotal.First.Contacts.near G d θ X A j)

include near

theorem multi_protect_transfer (U : C → Finset V) (incl : ∀ c, U c ⊆ S)
    (eq : H.ends = D.multi_protectEnds h U) (x : V) (hx : x ∈ S) (outside : ∀ c, x ∉ U c)
    {t b : ℝ} (test : D.averageLoss s U x ≤ t) (other : D.multi_avoidMass h H x ≤ b) :
    ∑ p ∈ ((D.multiProcess h T).graph.incident (.inl x)).filter (fun p => ¬H.safe p),
      (D.multiProcess h T).weight p ≤ (Fintype.card C : ℝ) * t + b := by
  let A := (D.multiMenu h).graph.incident (.inl x)
  have sub : A.filter (fun p => ¬H.safe p) ⊆ A.filter H.badEnd ∪ A.filter H.badRoute := by
    intro p hp
    obtain ⟨hit, unsafePath⟩ := mem_filter.mp hp
    by_cases bad : H.badEnd p
    · exact mem_union_left _ (mem_filter.mpr ⟨hit, bad⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨hit, ?_⟩)
    by_contra good
    have right := not_or.mp good
    exact unsafePath ⟨(not_or.mp bad).1, (not_or.mp bad).2, not_not.mp right.1,
      fun e he i ins => right.2 ⟨e, he, i, ins⟩⟩
  refine le_trans (sum_le_sum (fun p _ => ((D.multiMenu h).weight_bound p).2)) ?_
  exact (protect_union _ _ _ (full S D.weights) (D.multiMenu h).nonneg sub).trans
    (add_le_add (D.multi_protect_endpoint h H s near U incl eq x hx outside test) other)

theorem multi_guard_transfer {starts : C → Finset V} {n₀ : ℕ}
    (x : Flow.Index starts → Flow.Pick V n₀)
    (ends : H.ends = D.multi_protectEnds h (Flow.ends S x))
    (avg : ∀ v ∈ S, D.averageLoss s (Flow.ends S x) v ≤ τ)
    (v : V) (hv : v ∈ S) (outside : ∀ c, v ∉ Flow.ends S x c)
    {b : ℝ} (other : D.multi_avoidMass h H v ≤ b) :
    ∑ p ∈ ((D.multiProcess h T).graph.incident (.inl v)).filter (fun p => ¬H.safe p),
      (D.multiProcess h T).weight p ≤ (Fintype.card C : ℝ) * τ + b :=
  D.multi_protect_transfer h T H s near (Flow.ends S x) (Flow.ends_sub S x) ends v hv outside
    (avg v hv) other

end
end TotalColoring.Oriented.System
