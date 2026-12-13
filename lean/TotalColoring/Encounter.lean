import TotalColoring.RouteLoads

/-! Charge interactions outside the endpoint conflict graph. Two paths
of the same color must not meet at a physical vertex. A jump edge used
by two paths is counted across all colors, in either orientation. -/

namespace TotalColoring.Oriented.System

open Finset StoppedWalk Selection
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {S : Finset V} {n : ℕ} {T τ : ℝ} (D : System C S n T τ)

def visits (q : Trial V C n) : Finset V :=
  (vertices (q.2.2.2.1.val + 2) q.2.1 q.2.2.1 q.2.2.2.2).toFinset

def jumpsOf (q : Trial V C n) : Finset (V × V) := univ.image q.2.2.2.2

def along (n : ℕ) (u v : V) : Finset (Trial V C n) :=
  univ.biUnion (fun j => testsAt n j (traverse u v))

def encounters (q : Trial V C n) : Finset (Trial V C n) :=
  ((visits q).biUnion fun v => testsAt n q.1 (through v)) ∪
    ((jumpsOf q).biUnion fun e => along n e.1 e.2)

omit [Fintype V] [Fintype C] [DecidableEq C] in
theorem visits_card (q : Trial V C n) : (visits q).card ≤ 2 * n + 4 := by
  unfold visits
  refine (List.toFinset_card_le _).trans ?_
  rw [vertices_length]
  have := q.2.2.2.1.isLt
  omega

omit [Fintype V] [Fintype C] [DecidableEq C] in
theorem jumps_card (q : Trial V C n) : (jumpsOf q).card ≤ n + 1 := by
  refine card_image_le.trans ?_
  rw [card_univ, Fintype.card_fin]
  have := q.2.2.2.1.isLt
  omega

theorem mem_encounters (q p : Trial V C n) :
    p ∈ encounters q ↔
      (p.1 = q.1 ∧ ∃ x ∈ visits q, x ∈ visits p) ∨
      ∃ e ∈ jumpsOf q, ∃ k, sameEdge e.1 e.2 (p.2.2.2.2 k).1 (p.2.2.2.2 k).2 := by
  rw [encounters, mem_union]
  apply or_congr
  · constructor
    · intro h
      obtain ⟨x, hx, hp⟩ := mem_biUnion.mp h
      obtain ⟨_, eq, whereAt⟩ := mem_filter.mp hp
      exact ⟨eq, x, hx, List.mem_toFinset.mpr whereAt⟩
    · rintro ⟨eq, x, hx, hp⟩
      exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, eq, List.mem_toFinset.mp hp⟩⟩
  · constructor
    · intro h
      obtain ⟨e, he, hp⟩ := mem_biUnion.mp h
      obtain ⟨j, _, hp'⟩ := mem_biUnion.mp hp
      exact ⟨e, he, (mem_filter.mp hp').2.2⟩
    · rintro ⟨e, he, hit⟩
      exact mem_biUnion.mpr ⟨e, he, mem_biUnion.mpr ⟨p.1, mem_univ _,
        mem_filter.mpr ⟨mem_univ _, rfl, hit⟩⟩⟩

theorem along_bound (u v : V) :
    ∑ p ∈ along n u v, full S D.weights p ≤
      (Fintype.card C : ℝ) * (2 * ((n : ℝ) + 1) * D.p) := by
  rw [← card_univ]
  exact row_cover _ _ (fun j => testsAt n j (traverse u v)) _
    (fun p => (bounds S D.weights D.nonneg p).1) (fun _ hp => mem_biUnion.mp hp)
    (fun j _ => D.traverse_bound j u v)

def interaction (D : System C S n T τ) : ℝ :=
  (2 * (n : ℝ) + 4) ^ 2 +
    ((n : ℝ) + 1) * ((Fintype.card C : ℝ) * (2 * ((n : ℝ) + 1) * D.p))

theorem encounter_bound (q : Trial V C n) :
    ∑ p ∈ encounters q, full S D.weights p ≤ D.interaction := by
  let L := (visits q).biUnion fun v => testsAt n q.1 (through v)
  let H : Finset (Trial V C n) := (jumpsOf q).biUnion fun e => along n e.1 e.2
  have nn (p : Trial V C n) := (bounds S D.weights D.nonneg p).1
  have u : (∑ p ∈ L ∪ H, full S D.weights p) + (∑ p ∈ L ∩ H, full S D.weights p) =
      (∑ p ∈ L, full S D.weights p) + (∑ p ∈ H, full S D.weights p) := sum_union_inter
  unfold interaction
  refine le_trans (le_trans (le_add_of_nonneg_right
    (sum_nonneg (s := L ∩ H) (fun p _ => nn p))) u.le) (add_le_add ?_ ?_)
  · have card : ((visits q).card : ℝ) ≤ 2 * (n : ℝ) + 4 := by exact_mod_cast visits_card q
    rw [sq]
    exact (row_cover L (visits q) (fun v => testsAt n q.1 (through v)) _ nn
      (fun _ hp => mem_biUnion.mp hp) (fun x _ => D.through_bound q.1 x)).trans
        (mul_le_mul_of_nonneg_right card (by positivity))
  · have card : ((jumpsOf q).card : ℝ) ≤ n + 1 := by exact_mod_cast jumps_card q
    have pos := (D.kernels q.1).cap_nn
    exact (row_cover H (jumpsOf q) (fun e => along n e.1 e.2) _ nn
      (fun _ hp => mem_biUnion.mp hp) (fun e _ => D.along_bound e.1 e.2)).trans
        (mul_le_mul_of_nonneg_right card (by positivity))

end
end TotalColoring.Oriented.System
