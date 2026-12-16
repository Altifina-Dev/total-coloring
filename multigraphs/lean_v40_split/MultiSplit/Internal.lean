import MultiSplit.Control

/-!
Choose as many internal edges as possible subject to even degree
at every split copy. The unused internal edges contain no nonempty
even subset. Consequently they satisfy the same density estimate
as the sparse remainder of the short cycle construction.
-/

namespace MultiTotal.Division

open Finset Factor TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E W I : Type} {d k N n : ℕ} {s : ℝ}

theorem maximal_even [DecidableEq E] (R : W → E → Prop) (A : Finset E) (m : ℕ) :
    ∃ B ⊆ A, EvenSet R B ∧ Sparse R (A \ B) m := by
  let C := A.powerset.filter (EvenSet R)
  have base : ∅ ∈ C := by simp [C,EvenSet,deg]
  obtain ⟨B,hB,best⟩ := C.exists_max_image card ⟨_,base⟩
  obtain ⟨hb,ev⟩ := mem_filter.mp hB
  refine ⟨B,mem_powerset.mp hb,ev,?_⟩
  intro T ht et pos
  have dis := (apart_diff A B).mono_right ht
  have good : B ∪ T ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp hb)
      (ht.trans sdiff_subset)), fun x => ?_⟩
    rw [deg_union R dis]
    exact (ev x).add (et x)
  have := best _ good
  rw [card_union_of_disjoint dis] at this
  have := card_pos.mpr pos
  omega

structure Scale (c d k N : ℕ) (s : ℝ) (n : ℕ) : Prop where
  le : k ≤ d
  hd : 4 ≤ d
  one : 1 ≤ s
  scale : s ^ 4 = k
  classes : 8 * (c : ℝ) + 1 ≤ s ^ 3
  pos : 0 < n
  tiny : 4 * n ≤ d
  size : 2 * c * N < 2 ^ n
  rate : 10 * Real.log d + 2 ≤ s ^ 2 / (2 * (4 * n : ℝ))

theorem scales (c : ℕ) (L : ℝ) (pos : 0 < L) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ k N : ℕ, (Real.log d) ^ 5 ≤ k → k ≤ d →
      (N : ℝ) ≤ L * d → ∃ s n, Scale c d k N s n := by
  obtain ⟨D,ready⟩ := scale_threshold (4*c+1) L pos
  refine ⟨D,?_⟩
  intro d hd k N low le cap
  obtain ⟨s,n,big,one,scale,bound,p,tiny,size,rate⟩ :=
    ready d hd k low (by exact_mod_cast le)
  have z := mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ 2 * ((↑(4*c+1 : ℕ)) : ℝ))
  rw [← mul_assoc] at z
  have enough : 2 * (4*c+1) * N < 2 ^ n := by exact_mod_cast z.trans_lt size
  refine ⟨s,n,le,big,one,scale,?_,p,tiny,?_,rate⟩
  · push_cast at bound
    linarith
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) enough

variable [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem internal (G : Graph V E) {A : Finset E}
    (sc : Scale (Fintype.card I) d k N s n) (reg : ∀ x, (G.star A x).card ≤ k)
    (l r : E → Bool × V × I) (apart : ∀ e f, l e ≠ r f)
    (ends : ∀ e, G.Joins e (l e).2.1 (r e).2.1)
    (even : EvenSet (incidence l r) A) :
    ∃ U, Half (incidence l r) A U ∧ ∀ S : Finset V, S.card ≤ N →
      |deviation A U (inSet G S)| ≤ (s ^ 3 + 2 * Fintype.card I) * S.card := by
  obtain ⟨le,hd,one,scale,_,pos,tiny,size,rate⟩ := sc
  obtain ⟨D⟩ := decompose l r apart A even (4 * n)
  obtain ⟨f, good⟩ := control (N := N) G D reg le hd one scale (by omega) tiny
    (by push_cast; exact rate)
  obtain ⟨U, half, close⟩ := D.choose f
  refine ⟨U, half, dev_all G half.1 ?_⟩
  intro S hit card conn
  have main := good S (by
    simp only [connectedTests, mem_filter]
    exact ⟨mem_univ _, hit, card, conn⟩)
  have few := sparse_count G l r apart ends D.rest D.sparse le_rfl S
    ((Nat.mul_le_mul_left _ card).trans_lt size)
  have tail := (close (inSet G S)).trans few
  exact (abs_le.mpr ⟨by linarith only [(abs_le.mp main).1, (abs_le.mp tail).1],
    by linarith only [(abs_le.mp main).2, (abs_le.mp tail).2]⟩)

end
end MultiTotal.Division
