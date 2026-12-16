import MultiTotalNext.ProtectSecond
import MultiTotalNext.PruneBoundaryCost

/-! Charge all classes contained in the marked set. This generalizes
MultiTotalNext.ProtectSupply, ProtectReceive and ProtectSecond from a
single discrepancy of 6 to a fixed allowance a. The grouping and the
two receipt bounds are unchanged. -/

namespace MultiTotal.Protect

open Finset Replacements TotalColoring.Split
open scoped Classical
noncomputable section


variable {V E : Type} {G : Graph V E} {W R F : Finset E}
    {H L : Finset V} {d : ℕ} {z : ℝ} {f : V → ℕ}

private theorem grouped_supply {a : ℝ} (x : H) (charge : (G.star F x.val).card ≤ f x.val)
    (fx : (f x.val:ℝ) ≤ 2*(Real.log d)^2)
    (room : a + 4*(Real.log d)^2 ≤ z*d/8)
    (split : z*d/4 - a ≤ ((available G R ∅ H L x).card:ℝ)) :
    z*d/8 + lost G W F x.val ≤ ((available G R F H L x).card:ℝ) := by
  have sub : available G R ∅ H L x ⊆ available G R F H L x ∪ G.star F x.val := by
    intro e he
    obtain ⟨hit,other⟩ := mem_filter.mp he
    obtain ⟨name,inc⟩ := G.mem_star.mp hit
    by_cases h : e ∈ F
    · exact mem_union_right _ (G.mem_star.mpr ⟨h,inc⟩)
    · exact mem_union_left _ (mem_filter.mpr
        ⟨G.mem_star.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp name).1,h⟩,inc⟩,other⟩)
  have size : ((available G R ∅ H L x).card:ℝ) ≤
      ((available G R F H L x).card:ℝ) + f x.val := by
    exact_mod_cast (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left charge _))
  have loss : (lost G W F x.val:ℝ) ≤ f x.val := by
    refine Nat.cast_le.mpr ((card_le_card ?_).trans charge)
    intro e he
    obtain ⟨a,b⟩ := G.mem_star.mp he
    exact G.mem_star.mpr ⟨(mem_inter.mp a).2,b⟩
  linarith only [fx,room,split,size,loss]


private theorem grouped_select (a : ℝ) (ha : 6 ≤ a) (p : ℕ) (C : ℝ) (cp : 1 ≤ C) (z : ℝ)
    (zp : 0 < z) (zs : z ≤ 1) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, a + 4*(Real.log d)^2 ≤ z*d/8 →
      ∀ {V E J : Type} [Fintype V] [Fintype E] [DecidableEq J]
        (G : Graph V E) (W R F : Finset E) (H L : Finset V) (f : V → ℕ),
      Disjoint W R → Disjoint H L →
      (∀ x, (G.star F x).card ≤ f x) →
      (∀ x, (f x:ℝ) ≤ 2*(Real.log d)^2) →
      (∀ x, z*d/4 - a ≤ ((available G R ∅ H L x).card:ℝ)) →
      ∀ (tests : Finset J) (touch : J → Finset ↥H) (w : J → V → ℝ)
        (sing : J → Prop) (m : J → ℝ),
      (∀ j ∈ tests, (touch j).card ≤ d^p) →
      (∀ i, (tests.filter fun j => i ∈ touch j).card ≤ d^p) →
      (∀ j ∈ tests, reads G (available G R F H L) (w j) (touch j)) →
      (∀ j ∈ tests, ∀ x, 0 ≤ w j x ∧ w j x ≤ 1) →
      (∀ j ∈ tests, (∑ i ∈ touch j, (f i.val:ℝ)/(z*d/8) *
        ∑ y, w j y * (G.star (available G R F H L i) y).card) ≤ m j) →
      (∀ j ∈ tests, m j ≤ if sing j then 32/z*(Real.log d)^2 else C*d) →
      ∃ A : ↥H → Finset E, Replacements G W R F H L A ∧
        ∀ j ∈ tests, ∑ y, w j y * receipts G H L A y ≤ m j + exchangeError (32/z) d (sing j) := by
  obtain ⟨D,go⟩ := replace p C cp (32/z) ((le_div_iff₀ zp).mpr (by linarith))
  refine ⟨max D 1,?_⟩
  intro d hd room V E J _ _ _ G W R F H L f dis hl hit fx split tests touch w sing m
    count affected read wt avg cap
  obtain ⟨large,dp⟩ := max_le_iff.mp hd
  have pos : 0 < (d:ℝ) := by exact_mod_cast dp
  let q (i : ↥H) := lost G W F i.val
  have le (i : ↥H) : (q i:ℝ) ≤ f i.val := by
    refine Nat.cast_le.mpr ((card_le_card ?_).trans (hit _))
    intro e he
    obtain ⟨a,b⟩ := G.mem_star.mp he
    exact G.mem_star.mpr ⟨(mem_inter.mp a).2,b⟩
  have small (i : ↥H) : q i ≤ d := by
    apply (Nat.cast_le (α := ℝ)).mp
    linarith only [le i,fx i.val,room,ha,mul_le_mul_of_nonneg_right zs pos.le,pos]
  have coeff (j : J) (hj : j ∈ tests) (e : E) :
      0 ≤ ends G (w j) e ∧ ends G (w j) e ≤ 2 := by
    obtain ⟨a,b⟩ := wt j hj (G.a e)
    obtain ⟨a',b'⟩ := wt j hj (G.b e)
    unfold ends
    constructor <;> linarith
  have mean (j : J) (hj : j ∈ tests) :
      (∑ i ∈ touch j, (q i:ℝ)/(z*d/8) *
        ∑ e ∈ available G R F H L i, ends G (w j) e) ≤ m j := by
    refine le_trans (sum_le_sum ?_) (avg j hj)
    intro i _
    rw [endpoints]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le i) (by positivity))
      (sum_nonneg fun y _ => mul_nonneg (wt j hj y).1 (Nat.cast_nonneg _))
  obtain ⟨A,choices,ok⟩ := go d large (available G R F H L) q (z*d/8) (by positivity)
    (fun x => grouped_supply x (hit _) (fx _) room (split x)) small tests touch (fun j _ => ends G (w j))
    sing m count (fun i => by
      convert affected i using 1
      apply congrArg Finset.card
      ext j
      simp) (fun j hj _ _ => coeff j hj) mean cap
  refine ⟨A,⟨dis,hl,choices⟩,fun j hj => ?_⟩
  have sub := reads_sub _ _ _ _ (read j hj) (T := A) (fun i => (choices i).1)
  have bound := ok j hj
  rw [tally _ _ _ _ sub] at bound
  refine le_trans (sum_le_sum ?_) bound
  intro y _
  apply mul_le_mul_of_nonneg_left _ (wt j hj y).1
  apply Nat.cast_le.mpr
  unfold receipts
  split
  · exact star_charge _
  · exact Nat.zero_le _

theorem replace_groups (a : ℝ) (ha : 6 ≤ a) (z : ℝ) (zp : 0 < z) (zs : z ≤ 1) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, a + 4*(Real.log d)^2 ≤ z*d/8 →
      ∀ {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
        (G : Graph V E) (W R F : Finset E) (H L : Finset V) (f : V → ℕ)
        (S : I → Finset V) (η : ℝ),
      (∀ x, G.deg x = d) → Disjoint W R → Disjoint H L → η ≤ 1 →
      (∀ i, S i ⊆ L) → (∀ i j, i ≠ j → Disjoint (S i) (S j)) →
      (∀ i, (S i).card ≤ d) →
      (∀ x, (G.star F x).card ≤ f x) →
      (∀ x, (f x:ℝ) ≤ 2*(Real.log d)^2) →
      (∀ x, z*d/4 - a ≤ ((available G R ∅ H L x).card:ℝ)) →
      (∀ i, ∑ x ∈ H, G.edgeTo (S i) x / d * f x ≤ 3*η*d + err d) →
      ∃ A : ↥H → Finset E, Replacements G W R F H L A ∧
        (∀ y, (receipts G H L A y:ℝ) ≤ 64*((Real.log d)^2/z)) ∧
        (∀ i, ∑ y ∈ S i, (receipts G H L A y:ℝ) ≤ (24*η*d+9*err d)/z) := by
  obtain ⟨D,go⟩ := grouped_select a ha 3 (32/z) ((le_div_iff₀ zp).mpr (by linarith)) z zp zs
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
