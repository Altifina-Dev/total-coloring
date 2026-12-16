import MultiTrade.Pools
import MultiTrade.Eligible

/-! The estimates before the exchanges. The set U consists of absorbed
vertices on the first side. Edges to the second side need no such test. -/

namespace MultiTotal.Trade

open Finset
open scoped Classical
noncomputable section

variable {V E C L : Type} [Fintype L] [Fintype E] {G : Graph V E}
    {M : G.Painting (C ⊕ L)} {A B : Finset V} {x : V} {p d : ℕ} {θ γ η : ℝ}

def rich (M : G.Painting (C ⊕ L)) (A : Finset V) (x : V) (p : ℕ) (θ : ℝ) : Prop :=
  ∃ D : Finset E, 5000*θ*p ≤ (D.card:ℝ) ∧
    ∀ e ∈ D, G.Inc x e ∧ M.color e ∈ late C L ∧ ∃ y ∈ A, G.Inc y e

structure Supply (G : Graph V E) (M : G.Painting (C ⊕ L)) (A B : Finset V)
    (x : V) (p d : ℕ) (θ γ η : ℝ) : Prop where
  left : rich M A x p θ
  right : rich M B x p θ
  absorbed : ∃ U : Finset V, (U.card:ℝ) ≤ η*d ∧ ∀ y ∈ A, y ∉ U →
    (((late C L).filter (fun c => M.hit c y)).card:ℝ) ≤ η*d
  cap : ∀ l : L, (M.coverage B (.inr l):ℝ) ≤ η*d + 2 + (d:ℝ)^((9:ℝ)/10)/γ

theorem Supply.pools (h : Supply G M A B x p d θ γ η)
    (mult : ∀ y, (G.bundle x y).card ≤ 2) (xa : x ∉ A)
    (error : 2 + (d:ℝ)^((9:ℝ)/10)/γ ≤ η*d) :
    Pools G M A B x p d θ η := by
  refine ⟨fun y _ => mult y,?_,?_,h.right⟩
  · intro c hc
    obtain ⟨l,_,rfl⟩ := mem_map.mp hc
    change (M.coverage B (.inr l):ℝ) ≤ _
    linarith only [h.cap l,error]
  · obtain ⟨U,small,few⟩ := h.absorbed
    obtain ⟨D,large,all⟩ := h.left
    obtain ⟨F,_,hit,loss⟩ :=
      eligible G M A U x (late C L) D xa (fun y _ => mult y) all few
    refine ⟨F,?_,hit⟩
    have le := (Nat.cast_le (α := ℝ)).mpr loss
    push_cast at le
    linarith only [le,small,large]

end
end MultiTotal.Trade
