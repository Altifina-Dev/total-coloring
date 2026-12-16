import MultiTransfer.Insert
import MultiTransfer.Partners
import MultiTransfer.Jumps

/-! Pair the vertices of each new transfer by its jumps. Each
unrealized jump is a shortcut whose two signs cancel. -/

namespace MultiTotal.Walk

open Finset TotalColoring.StoppedWalk TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R F : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V} {e : V → Option I}
    {d h n : ℕ} {u γ L g ε ρ : ℝ}

open TotalColoring.Oriented.System

variable {T : Table (misses G U S) n} {D : V → ℝ} {N η t l : ℝ} {near : V → V → Prop}

local notation "K" => short A B (remain (actual G R u))

theorem Mixed.after (law : Mixed G R F U S A B e u ρ T)
    (p : ReserveData G R D A B S d N γ η u t l)
    (x : Index (misses G U S) → Pick V n)
    (pos : ∀ i, 0 < T.law.atom i (x i)) (simple : ∀ i, (track x i).Nodup)
    (safe : ∀ i j, i ≠ j → ¬conflict S near i (x i) j (x j))
    (k : I) (i : Index (misses G U S)) :
    (∑ v ∈ (track x i).toFinset,
      if ¬(G.star (inserted G R F u (K) x i.1) v).Nonempty then
        sign (A k) (B k) v else 0) =
      if (x i).2.isSome then sign (A k) (B k) (x i).1 else 0 := by
  let f (v : V) := if ¬(G.star (inserted G R F u (K) x i.1) v).Nonempty then
    sign (A k) (B k) v else 0
  have cancel (v w : V) (step : moves x i v w) : f v + f w = 0 := by
    have rev : moves x i w v := Pick.jump_flip step
    unfold f
    have left := inserted_move G R F u (K) x simple safe step
    have right := inserted_move G R F u (K) x simple safe rev
    rw [pick_symm G R F u (K) w v] at right
    simp only [left,right]
    cases he : pick G R F u (K) v w with
    | none =>
      obtain ⟨j,cross⟩ := law.shortcut p i (x i) (pos i) step he
      simpa using p.zones.sign_cancel cross k
    | some => simp
  refine (Pick.jump_sum (simple i) f cancel).trans ?_
  by_cases long : (x i).2.isSome
  · rw [ite_eq_left long, ite_eq_left long]
    exact ite_eq_left (inserted_end_free G R F u (K) x simple safe i long)
  simp [long]

end
end MultiTotal.Walk
