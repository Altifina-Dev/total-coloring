import MultiFactors.Pack
import MultiFactors.Numbers

/-! Ordinary parts in v40, lines 7057–7061. The trace adds one vertex
at a time, keeping the open representative until the next vertex
would exceed capacity. Empty representatives are added only at the end. -/

namespace MultiTotal.Division

open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V]

def binLoad (S : Finset V) (w : V → ℝ) (f : V → ℕ) (i : ℕ) :=
  ∑ x ∈ S.filter (fun x => f x = i), w x

inductive NextFit (w : V → ℝ) (u : ℝ) : Finset V → (V → ℕ) → ℕ → Prop
  | start : NextFit w u ∅ (fun _ => 0) 0
  | add {S f n x q} : NextFit w u S f n → x ∉ S →
      q = (if binLoad S w f n + w x ≤ 8*u then n else n+1) →
      NextFit w u (insert x S) (Function.update f x q) q

private theorem next_fit (S : Finset V) (w : V → ℝ) {u : ℝ} (up : 0 < u)
    (wt : ∀ x ∈ S, 0 ≤ w x ∧ w x ≤ 2*u) :
    ∃ (f : V → ℕ) (n : ℕ), NextFit w u S f n ∧ (∀ x ∈ S, f x ≤ n) ∧
      (∀ i, binLoad S w f i ≤ 8*u) ∧ ∀ i < n, 6*u ≤ binLoad S w f i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,_,.start,by simp,by simp [binLoad,up.le],by simp⟩
  | @insert x S out ih =>
    obtain ⟨f,n,seq,active,load,closed⟩ := ih (fun y hy => wt y (mem_insert_of_mem hy))
    have xw := (wt x (mem_insert_self _ _)).2
    have row (q i : ℕ) :
        binLoad (insert x S) w (Function.update f x q) i =
          (if q = i then w x else 0) + binLoad S w f i := by
      unfold binLoad
      rw [sum_filter,sum_filter,sum_insert out,Function.update_self]
      exact congrArg (_ + ·) (sum_congr rfl fun y hy => by
        rw [Function.update_of_ne (show y ≠ x from fun e => out (e ▸ hy))])
    have live (q : ℕ) (low : n ≤ q) :
        ∀ y ∈ insert x S, Function.update f x q y ≤ q := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hz
      · rw [Function.update_self]
      rw [Function.update_of_ne (show y ≠ x from fun e => out (e ▸ hz))]
      exact (active y hz).trans low
    by_cases ok : binLoad S w f n + w x ≤ 8*u
    · refine ⟨_,_,.add seq out (ite_eq_left ok).symm,live n le_rfl,?_,?_⟩
      · intro i
        rw [row]
        by_cases hi : n = i
        · subst i
          rwa [ite_eq_left rfl,add_comm]
        rw [ite_eq_right hi,zero_add]
        exact load i
      · intro i hi
        rw [row,ite_eq_right (ne_of_gt hi),zero_add]
        exact closed i hi
    · refine ⟨_,_,.add seq out (ite_eq_right ok).symm,live (n+1) (by omega),?_,?_⟩
      · intro i
        rw [row]
        by_cases hi : n+1 = i
        · subst i
          have empty : S.filter (fun y => f y = n+1) = ∅ := by
            refine filter_eq_empty_iff.mpr fun y hy => ?_
            have := active y hy
            omega
          rw [ite_eq_left rfl,binLoad,empty,sum_empty,add_zero]
          linarith only [xw,up]
        rw [ite_eq_right hi,zero_add]
        exact load i
      · intro i hi
        rw [row,ite_eq_right (ne_of_gt hi),zero_add]
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
        · exact closed _ h
        linarith only [ok,xw]

def paddedOrdinary (μ n l : ℕ) :=
  let m := max (10000*μ) (n+1)
  if m%2 = l%2 then m else m+1

def OrdinaryTrace (S : Finset V) (w : V → ℝ) (μ : ℕ) (u : ℝ) {r : ℕ}
    (f : V → Fin r) : Prop :=
  ∃ (g : V → ℕ) (n : ℕ), NextFit w u S g n ∧ (∀ x ∈ S, (f x).val = g x) ∧
    (∀ i < n, 6*u ≤ binLoad S w g i) ∧ r = paddedOrdinary μ n S.card

theorem ordinary_printed (S : Finset V) (w : V → ℝ) (μ D : ℕ) (θ : ℝ)
    (mp : 1 ≤ μ) (dp : 0 < D) (tp : 0 < θ)
    (wt : ∀ x ∈ S, 0 ≤ w x ∧ w x ≤ 2*(θ*D)) :
    ∃ (r : ℕ) (f : V → Fin r), OrdinaryTrace S w μ (θ*D) f ∧
      (∀ i, ∑ x ∈ S.filter (fun x => f x = i), w x ≤ 8*θ*D) ∧
      r%2 = S.card%2 ∧ 10000*μ ≤ r ∧
      (r:ℝ) ≤ 10000*μ + 2 + (∑ x ∈ S, w x)/(6*(θ*D)) ∧
      (r:ℝ) ≤ numberBound μ D (∑ x ∈ S, w x) θ := by
  let u := θ*(D:ℝ)
  let b := ∑ x ∈ S, w x
  have up : 0 < u := by unfold u; positivity
  have bn : 0 ≤ b := sum_nonneg fun x hx => (wt x hx).1
  obtain ⟨f,n,seq,active,load,closed⟩ := next_fit S w up wt
  have count : (n:ℝ) ≤ b/(6*u) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = ∑ _i ∈ range n, 6*u := by rw [sum_const,card_range,nsmul_eq_mul]
      _ ≤ ∑ i ∈ range n, binLoad S w f i := sum_le_sum fun i hi => closed i (mem_range.mp hi)
      _ ≤ ∑ i ∈ range (n+1), binLoad S w f i :=
        sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ _))
          fun i _ _ => sum_nonneg fun x hx => (wt x (mem_filter.mp hx).1).1
      _ = b := sum_fiberwise_of_maps_to
        (fun x hx => mem_range.mpr (Nat.lt_succ_of_le (active x hx))) w
  let r := paddedOrdinary μ n S.card
  have props : r%2 = S.card%2 ∧ 10000*μ ≤ r ∧ n < r ∧ r ≤ 10000*μ + 2 + n := by
    unfold r paddedOrdinary
    dsimp only
    split <;> omega
  obtain ⟨par,big,live,upper⟩ := props
  let g (x : V) : Fin r := ⟨min (f x) n,lt_of_le_of_lt (min_le_right _ _) live⟩
  have agree (x : V) (hx : x ∈ S) : (g x).val = f x := min_eq_left (active x hx)
  have size : (r:ℝ) ≤ 10000*μ + 2 + b/(6*u) :=
    (show (r:ℝ) ≤ 10000*μ + 2 + (n:ℝ) by exact_mod_cast upper).trans
      (add_le_add_right count _)
  refine ⟨r,g,⟨f,n,seq,agree,closed,rfl⟩,?_,par,big,size,?_⟩
  · intro i
    have same : S.filter (fun x => g x = i) = S.filter (fun x => f x = i.val) := by
      refine filter_congr fun x hx => ?_
      rw [Fin.ext_iff,agree x hx]
    rw [same,mul_assoc]
    exact load _
  · have one : (1:ℝ) ≤ μ := by exact_mod_cast mp
    have pay : b/(6*u) ≤ b/u := div_le_div_of_nonneg_left bn up
      (le_mul_of_one_le_left up.le (by norm_num))
    have room := le_mul_of_one_le_left (show 0 ≤ b/u by positivity) one
    have pay' := mul_nonneg (Nat.cast_nonneg (α := ℝ) μ) (show 0 ≤ b/D by positivity)
    have root := mul_nonneg (Nat.cast_nonneg (α := ℝ) μ) (Real.sqrt_nonneg (2*b))
    change (r:ℝ) ≤ 12000*μ*(2 + b/D + Real.sqrt (2*b) + b/u) + b/D
    linarith only [size,pay,room,one,pay',root,show 0 ≤ b/D by positivity,show 0 ≤ b/u by positivity]

end
end MultiTotal.Division
