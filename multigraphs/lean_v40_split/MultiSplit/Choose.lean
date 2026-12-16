import MultiSplit.FlowRepair
import MultiSplit.Needs

/-! Route the required numbers through the saved pairs and labels. -/

namespace MultiTotal.Division.Plan

open Finset Factor
open scoped Classical
noncomputable section

variable {V E J : Type} [DecidableEq V] [DecidableEq E] [DecidableEq J]
  {G : Graph V E} {p k m N : ℕ} {z : ℝ} (P : Plan G J p) {A D : Finset E}

def label (e : E) : Pattern p := P.lab (P.u e) e

omit [DecidableEq V] [DecidableEq E] [DecidableEq J] in
theorem on_high {C : Finset E} (sub : C ⊆ P.R) {x : V} (hx : x ∈ P.W) (j : Fin p) :
    P.cl C x j = ((row P.u C x).filter (fun e => P.label e ∈ bits p j)).card := by
  rw [cl,P.rows sub,ite_eq_left hx]
  apply congrArg Finset.card
  ext e
  simp only [mem_filter,row,bits,label,mem_univ,true_and]
  by_cases h : P.u e = x <;> simp [h]

theorem choose [Fintype V] (kp : 0 < k) (zp : 0 < z)
    (low : b₀ p z ≤ m) (high : m ≤ k - b₀ p z)
    (ready : P.Ready A k z) (init : P.Initial A D k m N) :
    ∃ C, P.Selected A D C k m z := by
  have work := P.demands kp zp low high ready init
  have many (e) (he : e ∈ P.saved A) : z*k ≤ ((P.bag A (P.u e)).card:ℝ) :=
    ready.many _ (P.reserve e (P.in_R A he)).2.1
  obtain ⟨C,sub,rows,rep,pair,classes⟩ :=
    repair (P.saved A) P.u P.v P.label (P.need D m) (p := (m:ℝ)/k)
      kp zp (a₀_nonneg p) (fun i => (work i).2.1) (fun i => (work i).2.2)
      many (P.capacity ready)
  refine ⟨C,sub,?_,?_,rep,pair,?_⟩
  · intro x hx
    rw [rows]
    exact (work x).1 hx
  · intro x
    rw [rows]
    exact (work x).2.2
  · intro x hx j
    rw [P.on_high (sub.trans (P.in_R A)) hx,P.on_high (P.in_R A) hx]
    have h := classes x (bits p j)
    rw [patterns,Nat.cast_pow,Nat.cast_ofNat] at h
    exact h

end
end MultiTotal.Division.Plan
