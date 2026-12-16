import MultiRounding.Usage
import MultiRounding.Sample
import Mathlib.Tactic.Choose

/-! Give the tested names of each factor distinct ranks. The names
at a fixed rank form a test meeting each factor at most once.
Names outside the factors carry no mass and need no rank. -/

namespace MultiTotal.Rounding

open Finset
open scoped Classical

variable {V C E : Type} [Fintype C] [DecidableEq E]

private theorem rank_error (F : C → Finset E) (R : Finset E) {t : ℕ}
    (B : Fin t → Finset E) (sub : ∀ j, B j ⊆ R)
    (sep : (↑(univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint B)
    (cover : ∀ c, F c ∩ R ⊆ univ.biUnion B)
    (M : C → Finset E) (w : C → E → ℝ)
    (ms : ∀ c, M c ⊆ F c) (ws : ∀ c e, e ∉ F c → w c e = 0)
    (err : ℝ) (close : ∀ j, |usage M (B j) - target w (B j)| ≤ err) :
    |usage M R - target w R| ≤ (t:ℝ)*err := by
  let g (e : E) := ∑ c, ((if e ∈ M c then (1:ℝ) else 0) - w c e)
  have value (T : Finset E) : usage M T - target w T = ∑ e ∈ T, g e := by
    unfold usage target g
    rw [← sum_sub_distrib,sum_comm (s := T)]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,inter_comm]
    simp
  have inside : univ.biUnion B ⊆ R := by
    intro e he
    obtain ⟨j,_,mem⟩ := mem_biUnion.mp he
    exact sub j mem
  have total : (∑ e ∈ univ.biUnion B, g e) = ∑ e ∈ R, g e := by
    refine sum_subset inside ?_
    intro e er absent
    apply sum_eq_zero
    intro c _
    have off : e ∉ F c := fun hc => absent (cover c (mem_inter.mpr ⟨hc,er⟩))
    have notUsed : e ∉ M c := fun hc => off (ms c hc)
    simp [notUsed,ws c e off]
  rw [value,← total,sum_biUnion sep]
  have each (j : Fin t) : |∑ e ∈ B j, g e| ≤ err := by rw [← value]; exact close j
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => each j).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

theorem rank_split_size (F : C → Finset E) (R : Finset E) (t : ℕ)
    (disj : Pairwise fun i j => Disjoint (F i) (F j))
    (cap : ∀ c, (F c ∩ R).card ≤ t) :
    ∃ B : Fin t → Finset E, (∀ j, B j ⊆ R) ∧ (∀ j c, (F c ∩ B j).card ≤ 1) ∧
      (∀ j, (B j).card ≤ Fintype.card C) ∧
      ∀ (M : C → Finset E) (w : C → E → ℝ), (∀ c, M c ⊆ F c) →
        (∀ c e, e ∉ F c → w c e = 0) → ∀ err : ℝ,
        (∀ j, |usage M (B j) - target w (B j)| ≤ err) →
        |usage M R - target w R| ≤ (t:ℝ)*err := by
  let rank (c : C) : ↥(F c ∩ R) ↪ Fin t :=
    Classical.choice (Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_coe,Fintype.card_fin]; exact cap c))
  let B (j : Fin t) := R.filter fun e => ∃ c, ∃ h : e ∈ F c ∩ R, rank c ⟨e,h⟩ = j
  have sub (j) : B j ⊆ R := filter_subset _ _
  have unique (c : C) (e : E) (h : e ∈ F c ∩ R) (j : Fin t) (bj : e ∈ B j) :
      rank c ⟨e,h⟩ = j := by
    obtain ⟨a,ha,eq⟩ := (mem_filter.mp bj).2
    have same : c = a := by
      by_contra ne
      exact disjoint_left.mp (disj ne) (mem_inter.mp h).1 (mem_inter.mp ha).1
    subst a
    exact eq
  have thin (j) (c) : (F c ∩ B j).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨ec,eb⟩ := mem_inter.mp he
    obtain ⟨fc,fb⟩ := mem_inter.mp hf
    have eq := (unique c e (mem_inter.mpr ⟨ec,sub j eb⟩) j eb).trans
      (unique c f (mem_inter.mpr ⟨fc,sub j fb⟩) j fb).symm
    exact congrArg Subtype.val ((rank c).injective eq)
  refine ⟨B,sub,thin,?_,rank_error F R B sub ?_ ?_⟩
  · intro j
    have contains : B j ⊆ univ.biUnion (fun c => F c ∩ B j) := by
      intro e he
      obtain ⟨c,hc,_⟩ := (mem_filter.mp he).2
      exact mem_biUnion.mpr ⟨c,mem_univ _,mem_inter.mpr ⟨(mem_inter.mp hc).1,he⟩⟩
    calc
      _ ≤ ∑ c, (F c ∩ B j).card := (card_le_card contains).trans card_biUnion_le
      _ ≤ ∑ _c : C, 1 := sum_le_sum fun c _ => thin j c
      _ = _ := by simp
  · intro i _ j _ ne
    refine disjoint_left.mpr ?_
    intro e ei ej
    obtain ⟨c,hc,eq⟩ := (mem_filter.mp ei).2
    exact ne (eq.symm.trans (unique c e hc j ej))
  · intro c e he
    exact mem_biUnion.mpr ⟨rank c ⟨e,he⟩,mem_univ _,
      mem_filter.mpr ⟨(mem_inter.mp he).2,c,he,rfl⟩⟩

theorem rank_split (F : C → Finset E) (R : Finset E) (t : ℕ)
    (disj : Pairwise fun i j => Disjoint (F i) (F j))
    (cap : ∀ c, (F c ∩ R).card ≤ t) :
    ∃ B : Fin t → Finset E, (∀ j, B j ⊆ R) ∧ (∀ j c, (F c ∩ B j).card ≤ 1) ∧
      ∀ (M : C → Finset E) (w : C → E → ℝ), (∀ c, M c ⊆ F c) →
        (∀ c e, e ∉ F c → w c e = 0) → ∀ err : ℝ,
        (∀ j, |usage M (B j) - target w (B j)| ≤ err) →
        |usage M R - target w R| ≤ (t:ℝ)*err := by
  obtain ⟨B,sub,thin,_,transfer⟩ := rank_split_size F R t disj cap
  exact ⟨B,sub,thin,transfer⟩

theorem rank_tests [DecidableEq V] (G : Graph V E) (F : C → Finset E)
    (U : Finset (Finset E)) (t : Finset E → ℕ) {d p : ℕ}
    (disj : Pairwise fun i j => Disjoint (F i) (F j)) (count : Fintype.card C ≤ d)
    (few : ∀ x, (U.filter fun R => x ∈ scope G R).card ≤ d^p)
    (limit : ∀ R ∈ U, t R ≤ d^p) (cap : ∀ R ∈ U, ∀ c, (F c ∩ R).card ≤ t R) :
    ∃ W : Finset (Finset E), (∀ R ∈ W, ∀ c, (F c ∩ R).card ≤ 1) ∧
      (∀ R ∈ W, R.card ≤ d) ∧ (∀ x, (W.filter fun R => x ∈ scope G R).card ≤ d^(p+p)) ∧
      ∀ (M : C → Finset E) (w : C → E → ℝ), (∀ c, M c ⊆ F c) →
        (∀ c e, e ∉ F c → w c e = 0) → ∀ err : ℝ,
        (∀ R ∈ W, |usage M R - target w R| ≤ err) →
        ∀ R ∈ U, |usage M R - target w R| ≤ (t R:ℝ)*err := by
  choose! B data using fun R (hr : R ∈ U) => rank_split_size F R (t R) disj (cap R hr)
  let row (R : Finset E) := univ.image (B R)
  let W := U.biUnion row
  refine ⟨W,?_,?_,?_,?_⟩
  · intro S hs
    obtain ⟨R,hr,h⟩ := mem_biUnion.mp hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (data R hr).2.1 j
  · intro S hs
    obtain ⟨R,hr,h⟩ := mem_biUnion.mp hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact ((data R hr).2.2.1 j).trans count
  · intro x
    let T := U.filter fun R => x ∈ scope G R
    have sub : W.filter (fun S => x ∈ scope G S) ⊆ T.biUnion row := by
      intro S hs
      obtain ⟨sw,xs⟩ := mem_filter.mp hs
      obtain ⟨R,hr,h⟩ := mem_biUnion.mp sw
      refine mem_biUnion.mpr ⟨R,mem_filter.mpr ⟨hr,?_⟩,h⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      obtain ⟨e,he,rfl⟩ := mem_image.mp xs
      exact mem_image_of_mem G.a ((data R hr).1 j he)
    calc
      _ ≤ ∑ R ∈ T, (row R).card := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _R ∈ T, d^p := by
        apply sum_le_sum
        intro R hr
        refine card_image_le.trans ?_
        rw [card_univ,Fintype.card_fin]
        exact limit R (mem_filter.mp hr).1
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul,pow_add]
        exact Nat.mul_le_mul_right _ (few x)
  · intro M w ms ws err close R hr
    apply (data R hr).2.2.2 M w ms ws err
    intro j
    exact close _ (mem_biUnion.mpr ⟨R,hr,mem_image_of_mem _ (mem_univ j)⟩)

end MultiTotal.Rounding
