import MultiTotalNext.ProtectReceive
import MultiTotalNext.ProtectParts
import MultiTotalNext.PruneBoundaryCost
import MultiTotalNext.RoundReadsFees

/-! Simultaneous high-vertex replacements with the two quantitative
bounds in Step 2 of Lemma 7.6. For z = θ γ₁ the threshold depends on
z alone, independently of the order and the number of parts. -/

namespace MultiTotal.Protect

open Finset Replacements TotalColoring.Split
open scoped Classical
noncomputable section

theorem replace_parts (z : ℝ) (zp : 0 < z) (zs : z ≤ 1) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, 6 + 4*(Real.log d)^2 ≤ z*d/8 →
      ∀ {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
        (G : Graph V E) (W R F : Finset E) (H L : Finset V) (f : V → ℕ)
        (S : I → Finset V) (η : ℝ),
      (∀ x, G.deg x = d) → Disjoint W R → Disjoint H L → η ≤ 1 →
      (∀ i, S i ⊆ L) → (∀ i j, i ≠ j → Disjoint (S i) (S j)) →
      (∀ i, (S i).card ≤ d) →
      (∀ x, (G.star F x).card ≤ f x) →
      (∀ x, (f x:ℝ) ≤ 2*(Real.log d)^2) →
      (∀ x, z*d/4 - 6 ≤ ((available G R ∅ H L x).card:ℝ)) →
      (∀ i, ∑ x ∈ H, G.edgeTo (S i) x / d * f x ≤ 3*η*d + err d) →
      ∃ A : ↥H → Finset E, Replacements G W R F H L A ∧
        (∀ y, (receipts G H L A y:ℝ) ≤ 64*((Real.log d)^2/z)) ∧
        (∀ i, ∑ y ∈ S i, (receipts G H L A y:ℝ) ≤ (24*η*d+9*err d)/z) := by
  obtain ⟨D,go⟩ := select_replacements 3 (32/z) ((le_div_iff₀ zp).mpr (by linarith)) z zp zs
  refine ⟨max D 2,?_⟩
  intro d hd room V E I _ _ _ G W R F H L f S η reg dis hl es sub sep size hit fx split budget
  obtain ⟨large,two⟩ := max_le_iff.mp hd
  have dp : 0 < d := by omega
  have ep : 0 ≤ err d := by unfold err; positivity
  have ed : err d ≤ (d:ℝ) :=
    Real.rpow_le_self_of_one_le (by exact_mod_cast dp : (1:ℝ) ≤ d) (by norm_num)
  let sing : ↥L ⊕ I → Prop := Sum.elim (fun _ => True) (fun _ => False)
  let m : ↥L ⊕ I → ℝ := Sum.elim (fun _ => 32/z*(Real.log d)^2)
    (fun _ => (24*η*d+8*err d)/z)
  let T := touches G (available G R F H L) (weight L S)
  obtain ⟨a,b⟩ := available_trials G R F H L hl reg
  obtain ⟨count,affected,read⟩ := sparse_reads G (available G R F H L)
    univ (weight L S) (p := 1) two (by simpa using a) (by simpa using b)
    (fun j _ => by simpa using bucket_size L S two size j)
    (fun y => by simpa using (bucket_count L S sep y).trans two)
  have cost (j : ↥L ⊕ I) :
      (∑ i ∈ T j, (f i.val:ℝ)/(z*d/8) *
        ∑ y, weight L S j y * (G.star (available G R F H L i) y).card) ≤ m j := by
    cases j with
    | inl v => exact replacement_singleton R F f _ hl v.property dp zp fx (reg _).le
    | inr i => exact replacement_mean R F f _ hl (sub i) dp zp (budget i)
  have cap (j : ↥L ⊕ I) : m j ≤ if sing j then 32/z*(Real.log d)^2 else 32/z*d := by
    cases j with
    | inl v => simp [m,sing]
    | inr i =>
      rw [ite_eq_right (show ¬sing (.inr i) from id)]
      change (24*η*d+8*err d)/z ≤ 32/z*d
      rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right zp]
      linarith only [ed,mul_le_mul_of_nonneg_right es (Nat.cast_nonneg d)]
  obtain ⟨A,choices,ok⟩ := go d large room G W R F H L f dis hl hit fx split
    univ T (weight L S) sing m count (fun i => by
      convert affected i using 1
      apply congrArg Finset.card
      ext j
      simp [T]) read (fun j _ => unit_weight L S j)
    (fun j _ => cost j) (fun j _ => cap j)
  refine ⟨A,choices,?_,?_⟩
  · intro y
    by_cases h : y ∈ L
    · have h' := ok (.inl ⟨y,h⟩) (mem_univ _)
      simp [weight,bucket,sing,m,exchangeError] at h'
      exact h'.trans_eq (by ring)
    · rw [receipts,ite_eq_right h,Nat.cast_zero]
      positivity
  · intro i
    have h := ok (.inr i) (mem_univ _)
    simp [sing,m,exchangeError] at h
    have eq : ∑ y, weight L S (.inr i) y * (receipts G H L A y:ℝ) =
        ∑ y ∈ S i, (receipts G H L A y:ℝ) := by
      rw [← sum_subset (subset_univ (S i)) (f := fun y => weight L S (.inr i) y *
        (receipts G H L A y:ℝ)) (fun y _ hy => by simp [weight,bucket,hy])]
      exact sum_congr rfl fun y hy => by simp [weight,bucket,hy]
    refine eq.ge.trans (h.trans ?_)
    rw [le_div_iff₀ zp,add_mul,div_mul_cancel₀ _ zp.ne']
    linarith only [mul_le_mul_of_nonneg_right zs ep]

end
end MultiTotal.Protect
