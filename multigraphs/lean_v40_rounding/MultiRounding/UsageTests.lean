import MultiRounding.Usage
import MultiRounding.Named
import TotalColoring.RoundMissTests

/-! A named edge has the average of its two input indicators as
its probability of being used. The support of a usage test contains
only components read at the first endpoints of available names.
A component sign changes the count on just one layer. -/

namespace MultiTotal.Rounding

open Finset TotalColoring TotalColoring.Round TotalColoring.Selection
open scoped Classical
noncomputable section

variable {V E I : Type} [DecidableEq E]

private def used (L : Finset E) (e : E) : ℝ := if e ∈ L then 1 else 0

private theorem usage_sum [Fintype I] (L : I → Finset E) (R : Finset E) :
    usage L R = ∑ i, ∑ e ∈ R, used (L i) e := by
  refine sum_congr rfl fun i _ => ?_
  unfold used
  rw [← sum_filter, filter_mem_eq_inter, inter_comm]
  simp

variable (G : Graph V E) (M N : I → Finset E)

private theorem join_inter (R : Finset E) (i : I)
    (f g : (chain (tower G M) (tower G N)).ConnectedComponent → Bool)
    (agree : ∀ e ∈ (M i ∩ R) ∪ (N i ∩ R),
      f (mark (tower G M) (tower G N) (i,G.a e)) =
      g (mark (tower G M) (tower G N) (i,G.a e))) :
    joinNames G M N f i ∩ R = joinNames G M N g i ∩ R := by
  ext e
  rw [mem_inter, mem_inter, mem_joinNames, mem_joinNames]
  by_cases hr : e ∈ R
  · by_cases av : e ∈ M i ∨ e ∈ N i
    · have h : e ∈ (M i ∩ R) ∪ (N i ∩ R) :=
        mem_union.mpr (av.imp (fun a => mem_inter.mpr ⟨a,hr⟩) (fun b => mem_inter.mpr ⟨b,hr⟩))
      rw [agree e h]
    · simp [(not_or.mp av).1,(not_or.mp av).2]
  · simp [hr]

variable [Fintype I] [Fintype (chain (tower G M) (tower G N)).ConnectedComponent]
    [DecidableEq (chain (tower G M) (tower G N)).ConnectedComponent]

theorem mean_usage (R : Finset E) :
    (Divide.fair (chain (tower G M) (tower G N)).ConnectedComponent).law.avg
      (fun f => usage (joinNames G M N f) R) = (usage M R + usage N R) / 2 := by
  simp only [usage_sum, Law.avg_sum, ← sum_add_distrib]
  rw [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun e _ => ?_
  let F (b : Bool) := if b then used (M i) e else used (N i) e
  have eq (f : (chain (tower G M) (tower G N)).ConnectedComponent → Bool) :
      used (joinNames G M N f i) e = F (f (mark (tower G M) (tower G N) (i,G.a e))) := by
    cases h : f (mark (tower G M) (tower G N) (i,G.a e)) <;>
      simp [F, used, mem_joinNames, h]
  simp_rw [eq]
  calc
    _ = ∑ b : Bool, bitMass (1 / 2) b * F b :=
      bernoulli_avg_coordinate (fun _ => 1 / 2) (fun _ => by norm_num)
        (mark (tower G M) (tower G N) (i,G.a e)) F
    _ = _ := by simp [bitMass, F]; ring

omit [Fintype (chain (tower G M) (tower G N)).ConnectedComponent] in
theorem usage_tests [Fintype V] [DecidableEq V] {d p : ℕ}
    (T : Finset (Finset E)) (few : ∀ x, (T.filter fun R => x ∈ scope G R).card ≤ d^p)
    (size : ∀ c : (chain (tower G M) (tower G N)).ConnectedComponent,
      (univ.filter fun z => mark (tower G M) (tower G N) z = c).card ≤ d^9)
    {C : ℝ} (hc : 2 ≤ C) (count : 2 * Fintype.card I ≤ d)
    (hm : ∀ R ∈ T, ∀ i, (M i ∩ R).card ≤ 1) (hn : ∀ R ∈ T, ∀ i, (N i ∩ R).card ≤ 1) :
    ∃ U, Tests d (p+9) C T U (fun R f => usage (joinNames G M N f) R) := by
  let atEdge (i : I) (e : E) := mark (tower G M) (tower G N) (i,G.a e)
  let pool (R : Finset E) (i : I) := (M i ∩ R) ∪ (N i ∩ R)
  let U (R : Finset E) := univ.biUnion fun i => (pool R i).image (atEdge i)
  have bound (R) (hr : R ∈ T) (i) : (pool R i).card ≤ 2 :=
    (card_union_le _ _).trans (Nat.add_le_add (hm R hr i) (hn R hr i))
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro R hr
    have low : (U R).card ≤ d := by
      calc
        _ ≤ ∑ i, ((pool R i).image (atEdge i)).card := card_biUnion_le
        _ ≤ ∑ _i : I, 2 := sum_le_sum fun i _ => card_image_le.trans (bound R hr i)
        _ ≤ d := by rw [sum_const, smul_eq_mul, card_univ, mul_comm]; exact count
    exact (Nat.cast_le.mpr low).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [hc]))
  · intro c
    let sites := univ.filter fun z => mark (tower G M) (tower G N) z = c
    let row (z : I × V) := T.filter fun R => z.2 ∈ scope G R
    have sub : (T.filter fun R => c ∈ U R) ⊆ sites.biUnion row := by
      intro R hr
      obtain ⟨mem,h⟩ := mem_filter.mp hr
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      obtain ⟨e,he,eq⟩ := mem_image.mp hi
      have inside : e ∈ R := (mem_union.mp he).elim (fun h => (mem_inter.mp h).2)
        (fun h => (mem_inter.mp h).2)
      exact mem_biUnion.mpr ⟨(i,G.a e),mem_filter.mpr ⟨mem_univ _,eq⟩,
        mem_filter.mpr ⟨mem,mem_image_of_mem G.a inside⟩⟩
    calc
      _ ≤ ∑ z ∈ sites, (row z).card := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _z ∈ sites, d^p := sum_le_sum fun z _ => few z.2
      _ ≤ d^(p+9) := by
        rw [sum_const, smul_eq_mul, pow_add, mul_comm]
        exact Nat.mul_le_mul_left _ (size c)
  · intro R _ f g agree
    refine sum_congr rfl fun i _ => ?_
    have eq := join_inter G M N R i f g fun e he => agree (atEdge i e)
      (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ he⟩)
    rw [eq]
  · intro R hr c h f g agree
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    obtain ⟨e,_,eq⟩ := mem_image.mp hi
    have layer (s) : ((joinNames G M N s i ∩ R).card:ℝ) ≤ 2 := by
      have sub : joinNames G M N s i ∩ R ⊆ pool R i := by
        intro a ha
        obtain ⟨ha,ar⟩ := mem_inter.mp ha
        exact mem_union.mpr ((mem_union.mp (joinNames_sub G M N s i ha)).imp
          (fun m => mem_inter.mpr ⟨m,ar⟩) (fun n => mem_inter.mpr ⟨n,ar⟩))
      exact_mod_cast (card_le_card sub).trans (bound R hr i)
    unfold usage
    rw [← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ i)]
    · refine abs_le.mpr ⟨?_,?_⟩
      · linarith only [hc,layer g,Nat.cast_nonneg (α := ℝ) (joinNames G M N f i ∩ R).card]
      · linarith only [hc,layer f,Nat.cast_nonneg (α := ℝ) (joinNames G M N g i ∩ R).card]
    · intro j _ ne
      have same := join_inter G M N R j f g fun a _ => agree (atEdge j a) (fun h =>
        ne (mark_layer (tower_layered G M) (tower_layered G N) (h.trans eq.symm)))
      rw [same, sub_self]

end
end MultiTotal.Rounding
