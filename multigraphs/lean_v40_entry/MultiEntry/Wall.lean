import MultiEntry.WallDegree
import MultiEntry.Read
import MultiEntry.Low

/-!
The cut test on one slice ignores joining names. Its split error is
controlled by the single-cell and pair tests. The preliminary deletions
and the change of denominator cost at most five per selected vertex.
-/

namespace MultiTotal.Entry

open Finset Division Layers
open scoped Classical

variable {V E J : Type} {G : Graph V E} {p : ℕ}

private theorem wall_price {j m : ℕ} {z : ℝ} (zp : 0 < z) (few : m ≤ j) :
    a₁ p z * ((m:ℝ) + (m:ℝ)^2) ≤ 2 * Plan.price p j z := by
  have pos := Plan.cost_pos p zp
  have one : (m:ℝ) ≤ j := Nat.cast_le.mpr few
  have two : (m:ℝ)^2 ≤ (j:ℝ)^2 := by gcongr
  have le := mul_le_mul_of_nonneg_left (add_le_add one two) pos.le
  have price := Plan.price_pos p j zp
  unfold Plan.price at price ⊢
  linarith only [price,le,pos,Nat.cast_nonneg (α := ℝ) (b₀ p z)]

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq J]

theorem wall_bound (P : Plan G J p) (lab : (Bool × V) → V → Fin p → Bool)
    {D : Finset E} {W : Finset V} {s d k n j : ℕ} {z : ℝ} {U : Finset ((Bool × E) ⊕ V)}
    (h : Touch G D W s d) (dk : k ≤ d) (zp : 0 < z)
    (good : (plan P (pair V) (fun _ => False) lab).Good (active Bool (univ \ D) W) U d k n z)
    (a : Bool) (I : Finset J) (few : I.card ≤ j)
    (cells : (univ.filter (fun x => ∃ i ∈ I, P.cell x = some i)).card ≤ n) :
    |P.wall (edgeSlice U a) I - (k:ℝ)/s*P.wall univ I| ≤ 2*Plan.price p j z + 5*n := by
  have raw := (plan P (pair V) (fun _ => False) lab).wall_error
    (active Bool (univ \ D) W) U (I.map (put a)) 1 ((k:ℝ)/d) (a₁ p z)
    (fun t => by simpa only [one_mul] using good.cells t)
  have old : edgeSlice (active Bool (univ \ D) W) a = univ \ D := by
    ext e
    rw [mem_edgeSlice,inl_mem_active]
  rw [one_mul,wall_slice,wall_slice,old,card_map] at raw
  let S := univ.filter (fun x => ∃ i ∈ I, P.cell x = some i)
  have mem (x : V) : x ∈ S ↔ ∃ i ∈ I, P.cell x = some i := by simp [S]
  have point (x : V) : (G.star D x).card ≤ 4 := by
    have budget := h.edits x
    omega
  have loss : |P.wall (univ \ D) I - P.wall univ I| ≤ 4*n := by
    rw [wall_deleted]
    simpa only [Nat.cast_ofNat] using wall_degree P I S mem point cells
  have cap : P.wall univ I ≤ (s:ℝ)*n :=
    wall_degree P I S mem (fun x => h.bound x) cells
  have close := low_error (Nat.cast_pos.mpr h.positive) (Nat.cast_le.mpr h.le)
    (by exact_mod_cast h.near) (Nat.cast_nonneg k) (Nat.cast_le.mpr dk)
    (by unfold Plan.wall; positivity) (Nat.cast_nonneg _) cap loss
  exact (abs_sub_le _ _ _).trans (add_le_add (raw.trans (wall_price zp few)) close)

end MultiTotal.Entry
