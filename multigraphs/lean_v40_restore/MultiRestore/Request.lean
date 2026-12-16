import MultiRestore.Volume
import MultiMain.StageRead

/-! Each request specifies a set of vertices and a set of original
edge names. The incoming and outgoing requests on a padding graph
may use the same names. The trials always belong to regular vertices. -/

namespace MultiTotal.Restore

open Finset Stage TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E : Type}

structure Request (V E : Type) where
  Y : Finset V
  names : Finset E
  out : Bool

namespace Request

variable (J : Request V E) (G : Graph V E) {A : Finset E} {d : ℕ}

def event : V → E → Prop :=
  if J.out then leave J.names J.Y else enter G J.names J.Y

private theorem hit_self (x : V) (hx : x ∈ J.Y) : x ∈ touch G A J.Y :=
  mem_biUnion.mpr ⟨x,hx,mem_insert_self _ _⟩

private theorem hit_in (names : J.names ⊆ A) (x : V) (pos : 0 < incomingWeight G J.names J.Y x) :
    x ∈ touch G A J.Y := by
  obtain ⟨y,hy,h⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt pos)
  obtain ⟨e,he⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨hs,ho⟩ := mem_filter.mp he
  exact read_enter (G := G) (D := A) (S := G.star J.names)
    (fun z => filter_subset_filter _ names) J.names J.Y x e hs
    ⟨(G.mem_star.mp hs).1,ho.symm ▸ hy⟩

variable [DecidableEq V]

def weight (x : V) : ℕ :=
  if J.out then (if x ∈ J.Y then (G.star J.names x).card else 0)
  else incomingWeight G J.names J.Y x

def volume := ∑ y ∈ J.Y, (G.star J.names y).card

omit [DecidableEq V] in
theorem reads {S : V → Finset E} (sub : ∀ x, S x ⊆ G.star A x) :
    Reads S (J.event G) (touch G A J.Y) := by
  unfold event
  split
  · exact read_leave G A J.names J.Y S
  · exact read_enter sub J.names J.Y

theorem hit (names : J.names ⊆ A) (x : V) (pos : 0 < J.weight G x) :
    x ∈ touch G A J.Y := by
  unfold weight at pos
  split at pos
  · by_cases hx : x ∈ J.Y
    · exact J.hit_self G x hx
    · simp [hx] at pos
  · exact J.hit_in G names x pos

theorem weight_le (names : J.names ⊆ A) (deg : ∀ x, (G.star A x).card ≤ d) (x : V) :
    J.weight G x ≤ d := by
  have cap := (card_le_card (filter_subset_filter (G.Inc x) names)).trans (deg x)
  unfold weight
  split
  · split
    · exact cap
    · exact Nat.zero_le _
  · exact (incoming_le G J.names J.Y x).trans cap

variable [Fintype V]

theorem total (R : Finset V) : (∑ x ∈ R, J.weight G x) ≤ J.volume G := by
  by_cases out : J.out = true
  · apply (sum_le_sum_of_subset_of_nonneg (subset_univ R) fun _ _ _ => Nat.zero_le _).trans
    simp only [weight,out,ite_true,volume,← sum_filter,filter_mem_eq_inter,univ_inter,le_refl]
  · simpa only [weight,ite_eq_right out,volume] using incoming_volume G J.names J.Y R

theorem expectation {S : V → Finset E} (inc : ∀ x, ∀ e ∈ S x, G.Inc x e)
    (m : V → ℕ) {b : ℝ} (bp : 0 < b) :
    expected S m b (J.event G) ≤ (∑ x, (m x:ℝ) * J.weight G x)/b := by
  by_cases out : J.out = true
  · have h := leave_mean J.names J.Y (fun x => (G.star J.names x).card)
      inc (m := m) bp (fun _ _ => le_rfl)
    rw [← Fintype.sum_ite_mem J.Y] at h
    simpa only [weight,event,out,ite_true,Nat.cast_ite,Nat.cast_zero,mul_ite,mul_zero] using h
  · have h := enter_mean J.names J.Y inc (m := m) bp
    rw [sum_comm (s := J.Y)] at h
    simpa only [weight,event,ite_eq_right out,incomingWeight,Nat.cast_sum,mul_sum] using h

end Request

end
end MultiTotal.Restore
