import MultiSlot.Row
import MultiSlot.Assign
import MultiSlot.Near

/-! The local permutations specify a single vertex coloring on the
target parts. Its colors avoid the prescribed prohibitions, and its
endpoints differ on every kept edge between these parts. -/

namespace MultiTotal.Owners

open Finset
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype I] [DecidableEq C] [Nonempty C] {G : Graph V E}
    {d g : ℕ} {a z l ρ ν : ℝ} {S : I → Finset V} {F : I → Finset C}

set_option maxHeartbeats 3200000 in
theorem rows (R : Finset E) (r : ∀ i, Row G.underlying (S i) (F i) d g)
    (ban : V → Finset C) (h : Limits a g z l ρ ν) (dp : 0 < d)
    (sep : Pairwise fun i j => Disjoint (S i) (S j))
    (size : ∀ i, ((S i).card:ℝ) ≤ 1.01*d)
    (degree : ∀ i v, v ∈ S i → ((G.star R v).card:ℝ) ≤ a*d)
    (mass : ∀ i, (Group.incidences G R (S i):ℝ) ≤ 100*z*d^2)
    (tables : ∀ i, Restricted (allowed (r i).classes ban (r i).slots) d g z l) :
    ∃ f : V → C, (∀ i, (r i).assigned f) ∧ (∀ i v, v ∈ S i → f v ∉ ban v) ∧
      ∀ i j x y, x ∈ S i → y ∈ S j → x ≠ y → ∀ e ∈ R,
        G.Inc x e → G.Inc y e → f x ≠ f y := by
  let Y := Σ i, Fin (r i).n
  let U (p : Y) := (r p.1).classes p.2
  have inside (p : Y) : U p ⊆ S p.1 := (r p.1).inside _
  have apart (p q : Y) (v) (hp : v ∈ U p) (hq : v ∈ U q) : p = q := by
    have eq : p.1 = q.1 := by
      by_contra ne
      exact disjoint_left.mp (sep ne) (inside p hp) (inside q hq)
    rcases p with ⟨i,x⟩
    rcases q with ⟨j,y⟩
    change i = j at eq
    subst j
    exact congrArg (Sigma.mk i) ((r i).unique hp hq)
  have row (p : Y) : ((near G R U p).card:ℝ) ≤ 2*a*d := by
    apply (near_le G R U apart p).trans
    apply (sum_le_sum (s := U p) (fun v hv => degree _ v (inside p hv))).trans
    rw [sum_const,nsmul_eq_mul,mul_assoc]
    have h2 : ((U p).card:ℝ) ≤ 2 := by exact_mod_cast (r p.1).small p.2
    exact mul_le_mul_of_nonneg_right h2 (mul_nonneg h.positive.le (Nat.cast_nonneg _))
  have card (i : I) : (Fintype.card (Fin (r i).n):ℝ) ≤ 1.01*d := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr (r i).card_le).trans (size i)
  obtain ⟨σ,good,proper⟩ := place _ (fun i => (r i).slots) (near G R U)
    h (Nat.cast_pos.mpr dp) tables card (fun i => (r i).cap) (near_symm G R U) row
    (fun i => (near_total G R U apart i (S i) (r i).inside).trans (mass i))
  let color (p : Y) := (r p.1).slots (σ p.1 p.2)
  let f (v : V) := if hv : ∃ p, v ∈ U p then color (Classical.choose hv)
    else Classical.choice (inferInstance : Nonempty C)
  have same (p : Y) (v) (hv : v ∈ U p) : f v = color p := by
    have hex : ∃ q, v ∈ U q := ⟨p,hv⟩
    unfold f
    rw [dite_eq_left hex,apart _ p v (Classical.choose_spec hex) hv]
  refine ⟨f,fun i => ⟨σ i,fun x => same ⟨i,x⟩⟩,?_,?_⟩
  · intro i v hv
    obtain ⟨x,hx⟩ := (r i).cover v hv
    rw [same ⟨i,x⟩ v hx]
    exact good i x v hx
  · intro i j v w hv hw ne e he left right
    obtain ⟨x,hx⟩ := (r i).cover v hv
    obtain ⟨y,hy⟩ := (r j).cover w hw
    rw [same ⟨i,x⟩ v hx,same ⟨j,y⟩ w hy]
    refine proper i j x y ?_ (mem_filter.mpr ⟨mem_univ _,v,hx,w,hy,ne,e,he,left,right⟩)
    intro eq
    have hy' : w ∈ U ⟨i,x⟩ := by rw [eq]; exact hy
    exact (r i).independent x v hx w hy' ⟨ne,e,left,right⟩

end
end MultiTotal.Owners
