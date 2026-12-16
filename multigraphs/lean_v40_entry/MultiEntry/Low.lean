import MultiEntry.Touch
import MultiEntry.Slice
import MultiEntry.Induced

/-! The induced discrepancy in one copy of the reserve. The
preliminary deletions cost four incidences per vertex, and changing
the denominator costs at most one more. -/

namespace MultiTotal.Entry

open Finset Division Layers Factor TotalColoring.Split
open scoped Classical

theorem low_error {s d k a b y : ℝ} (dp : 0 < d) (le : d ≤ s)
    (near : s ≤ d+1) (kn : 0 ≤ k) (dk : k ≤ d)
    (an : 0 ≤ a) (yn : 0 ≤ y) (cap : a ≤ s*y) (loss : |b-a| ≤ 4*y) :
    |k/d*b-k/s*a| ≤ 5*y := by
  have sp := dp.trans_le le
  have nn := div_nonneg kn dp.le
  have frac := (div_le_one dp).mpr dk
  have diff : 0 ≤ k/d-k/s :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left kn dp le)
  have pay : (k/d-k/s)*s ≤ 1 := by
    have step := mul_le_mul_of_nonneg_left near nn
    rw [mul_add,div_mul_cancel₀ _ dp.ne',mul_one] at step
    rw [sub_mul,div_mul_cancel₀ _ sp.ne']
    linarith only [step,frac]
  have first : |k/d*b-k/d*a| ≤ 4*y := by
    rw [← mul_sub,abs_mul,abs_of_nonneg nn]
    exact (mul_le_of_le_one_left (abs_nonneg _) frac).trans loss
  have second : |k/d*a-k/s*a| ≤ y := by
    rw [← sub_mul,abs_of_nonneg (mul_nonneg diff an)]
    refine (mul_le_mul_of_nonneg_left cap diff).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left yn pay
  exact (abs_sub_le _ (k/d*a) _).trans ((add_le_add first second).trans_eq (by ring))

variable {V E J : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {p : ℕ}

theorem low_bound (P : Plan G J p) (lab : (Bool × V) → V → Fin p → Bool)
    {D : Finset E} {W : Finset V} {s d k n : ℕ} {z : ℝ} {U : Finset ((Bool × E) ⊕ V)}
    (h : Touch G D W s d) (dk : k ≤ d)
    (good : (plan P (pair V) (fun _ => False) lab).Good (active Bool (univ \ D) W) U d k n z)
    (a : Bool) (S : Finset V) (sub : S ⊆ P.X) (size : S.card ≤ n) :
    |mass (edgeSlice U a) (inSet G S) - (k:ℝ)/s*mass univ (inSet G S)| ≤
      (3*err d + 5)*S.card := by
  have raw := good.induced (S.map (put a)) (by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    exact (plan_X P (pair V) (fun _ => False) lab a v).mpr (sub hv)) (by rwa [card_map])
  have cross : ∀ f, ((pair V).a f).1 ≠ ((pair V).b f).1 := fun _ => Bool.false_ne_true
  have old : edgeSlice (active Bool (univ \ D) W) a = univ \ D := by
    ext e
    rw [mem_edgeSlice,inl_mem_active]
  rw [← mass_slice G (pair V) cross,← mass_slice G (pair V) cross,old,card_map] at raw
  have point (x) : ((G.star D x).card:ℝ) ≤ 4 := by
    have q := h.edits x
    exact_mod_cast (show (G.star D x).card ≤ 4 by omega)
  have loss : |mass (univ \ D) (inSet G S) - mass univ (inSet G S)| ≤ 4*S.card := by
    refine mass_change G ?_ ?_ point S
    · intro e he
      simp only [mem_sdiff,mem_univ,true_and,not_not] at he
      exact he
    · simp
  have cap : mass univ (inSet G S) ≤ (s:ℝ)*S.card :=
    mass_upper G (fun x => Nat.cast_le.mpr (h.bound x)) S
  have close := low_error (Nat.cast_pos.mpr h.positive) (Nat.cast_le.mpr h.le)
    (by exact_mod_cast h.near) (Nat.cast_nonneg k) (Nat.cast_le.mpr dk)
    (by rw [mass_part]; positivity) (Nat.cast_nonneg _) cap loss
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add raw close)

end MultiTotal.Entry
