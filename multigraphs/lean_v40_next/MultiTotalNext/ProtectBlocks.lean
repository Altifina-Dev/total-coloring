import MultiTotalNext.ProtectSimultaneous

/-! Block sampling on boundaries of undersized ordinary cores. Repeated
selections of the same edge from different cores contribute separately. -/

namespace MultiTotal.Protect

open Finset TotalColoring.Selection
open scoped Classical
noncomputable section

variable {I E : Type} [Fintype I] [Fintype E] {q : I → ℕ} {S : I → Finset E}

abbrev Slot (q : I → ℕ) := (i : I) × Fin (q i)

structure Blocks (S : I → Finset E) (q : I → ℕ) (rate : ℝ) where
  pool : Slot q → Finset E
  ne : ∀ i, (pool i).Nonempty
  fee : ∀ i, 1/((pool i).card:ℝ) ≤ rate
  sub : ∀ i, pool i ⊆ S i.1
  sep : ∀ i (a b : Fin (q i)), a ≠ b → Disjoint (pool ⟨i,a⟩) (pool ⟨i,b⟩)

namespace Blocks

variable {rate : ℝ} (B : Blocks S q rate)

def law : Source (Slot q) E where
  atom i x := if x ∈ B.pool i then 1 / ((B.pool i).card : ℝ) else 0
  nonneg _ _ := by split <;> positivity
  total i := by
    have pos := card_pos.mpr (B.ne i)
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      mul_one_div, div_self (by positivity)]

theorem in_pool {f : Slot q → E} (h : 0 < B.law.law.mass f) (i : Slot q) :
    f i ∈ B.pool i := by
  by_contra miss
  have zero : B.law.law.mass f = 0 := by
    change (∏ j, B.law.atom j (f j)) = 0
    exact prod_eq_zero (mem_univ i) (by simp [law,miss])
  exact h.ne' zero

def chosen (q : I → ℕ) (f : Slot q → E) (i : I) : Finset E :=
  univ.image fun j => f ⟨i,j⟩

theorem inj {f : Slot q → E} (h : 0 < B.law.law.mass f) (i : I) :
    Function.Injective (fun j => f ⟨i,j⟩) := by
  intro a b eq
  change f ⟨i,a⟩ = f ⟨i,b⟩ at eq
  by_contra diff
  exact disjoint_left.mp (B.sep i a b diff) (B.in_pool h ⟨i,a⟩)
    (show f ⟨i,a⟩ ∈ B.pool ⟨i,b⟩ by rw [eq]; exact B.in_pool h _)

theorem count {f : Slot q → E} (h : 0 < B.law.law.mass f) (i : I) :
    chosen q f i ⊆ S i ∧ (chosen q f i).card = q i := by
  constructor
  · intro e he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact B.sub ⟨i,j⟩ (B.in_pool h _)
  · rw [chosen,card_image_of_injective _ (B.inj h i),card_univ,Fintype.card_fin]

def slots (q : I → ℕ) (T : Finset I) : Finset (Slot q) := T.sigma fun _ => univ

omit [Fintype I] in
theorem cost (pos : 0 ≤ rate) (T : Finset I) (w : I → E → ℝ)
    (nn : ∀ i ∈ T, ∀ e, 0 ≤ w i e) :
    mean B.law (fun z e => w z.1 e) (slots q T) ≤ rate * ∑ i ∈ T, ∑ e ∈ S i, w i e := by
  rw [mean, slots, sum_sigma, mul_sum]
  apply sum_le_sum
  intro i hi
  let U (a : Fin (q i)) := B.pool ⟨i,a⟩
  have sep : (↑(univ : Finset (Fin (q i))) : Set (Fin (q i))).PairwiseDisjoint U :=
    fun a _ b _ diff => B.sep i a b diff
  have sub : univ.biUnion U ⊆ S i := by
    intro e he
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp he
    exact B.sub ⟨i,a⟩ ha
  have enlarge := sum_le_sum_of_subset_of_nonneg (f := w i) sub (fun e _ _ => nn i hi e)
  apply le_trans _ (mul_le_mul_of_nonneg_left enlarge pos)
  rw [sum_biUnion sep,mul_sum]
  refine sum_le_sum fun a _ => ?_
  simp only [law,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [mul_sum]
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (B.fee ⟨i,a⟩) (nn i hi e)

theorem actual {f : Slot q → E} (h : 0 < B.law.law.mass f) (T : Finset I) (w : I → E → ℝ) :
    ∑ i ∈ T, ∑ e ∈ chosen q f i, w i e = ∑ z ∈ slots q T, w z.1 (f z) := by
  rw [slots,sum_sigma]
  exact sum_congr rfl fun i _ => sum_image (f := w i) (B.inj h i).injOn

end Blocks

end
end MultiTotal.Protect
