import MultiFinal.Outside
import MultiFinal.Structure
import MultiTotal.AllDegrees

/-! The potential estimate when the test set meets replacement groups. -/

namespace MultiTotal.FinalStep

open Finset
open MultiTotal.Odd hiding Visit Shape Estimate one_group isolated full_outside full_alone
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E) (p : ℕ)

theorem one_group {U S : Finset V} {θ : ℝ} (deg : ∀ x, G.deg x + 1 ≤ p)
    {μ : ℕ} (thin : Bounded G μ (U \ S)) (big : 3 ≤ U.card)
    (outside : ∀ Y ⊆ U \ S, 1 ≤ Y.card → (p:ℝ) ≤ phi G p Y)
    (met : Visit G p θ U S)
    (enough : 4*θ*p ≤ (G.boundary S).card)
    (help : ∀ x ∈ U \ S, room G p μ θ S x) :
    (p:ℝ) ≤ phi G p U := by
  by_cases pay : (p:ℝ) ≤ charge G p U S
  · have count := charge_count G p deg (S := S) (U := U)
    exact pay.trans ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans count)
  rcases met.shortfall (lt_of_not_ge pay) with ⟨x,hx,few⟩|⟨base,all⟩
  · exact isolated G p big outside hx few
  · by_cases sub : U ⊆ S
    · exact full_alone G p deg base enough (all sub)
    obtain ⟨x,hx,nx⟩ := not_subset.mp sub
    have out := mem_sdiff.mpr ⟨hx,nx⟩
    exact full_outside G p deg thin base out (help x out)

variable {I : Type} [Fintype V] (S : I → Finset V)

structure Estimate (μ : ℕ) (θ : ℝ) : Prop where
  degree : ∀ x, G.deg x + 1 ≤ p
  thin : Bounded G μ (untouched S)
  apart : Pairwise fun i j => Disjoint (S i) (S j)
  outside : ∀ Y ⊆ untouched S, 1 ≤ Y.card → (p:ℝ) ≤ phi G p Y
  groups : ∀ i U, (U ∩ S i).Nonempty → Visit G p θ U (S i)
  enough : ∀ i, 4*θ*p ≤ (G.boundary (S i)).card
  help : ∀ i, ∀ x ∈ untouched S, room G p μ θ (S i) x

variable {G p S} {μ : ℕ} {θ : ℝ}

theorem Estimate.lower (h : Estimate G p S μ θ) (U : Finset V) (big : 3 ≤ U.card) :
    (p:ℝ) ≤ phi G p U := by
  by_cases any : ∃ i, (U ∩ S i).Nonempty
  · obtain ⟨i,hi⟩ := any
    have left := h.groups i U hi
    by_cases two : ∃ j, i ≠ j ∧ (U ∩ S j).Nonempty
    · obtain ⟨j,ne,hj⟩ := two
      have right := h.groups j U hj
      have both := charge_pair G p h.degree (U := U) (h.apart ne)
      linarith only [left.basic,right.basic,both,Nat.cast_nonneg (α := ℝ) p]
    have sub : U \ S i ⊆ untouched S := by
      intro x hx
      obtain ⟨hu,no⟩ := mem_sdiff.mp hx
      refine mem_filter.mpr ⟨mem_univ _,fun j hj => ?_⟩
      exact two ⟨j,fun eq => no (eq.symm ▸ hj),x,mem_inter.mpr ⟨hu,hj⟩⟩
    exact one_group G p h.degree (h.thin.mono sub) big
      (fun Y hY => h.outside Y (Subset.trans hY sub)) left (h.enough i)
      (fun x hx => h.help i x (sub hx))
  · refine h.outside U ?_ (by omega)
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,fun i hi => any ⟨i,x,mem_inter.mpr ⟨hx,hi⟩⟩⟩

theorem Estimate.sparse (h : Estimate G p S μ θ) : G.Sparse p :=
  fun U _ big => (test G p (U := U) (by omega)).mp (h.lower U big)

theorem Estimate.delta (h : Estimate G p S μ θ) (pos : 1 ≤ p) : G.delta + 1 ≤ p := by
  have up : G.delta ≤ p-1 := by
    unfold Graph.delta
    apply Finset.sup_le
    intro x _
    have := h.degree x
    omega
  omega

theorem Estimate.color (h : Estimate G p S μ θ) (pos : 1 ≤ p) :
    ∃ c : E → Fin p, ∀ x, Set.InjOn c (G.star univ x) := by
  obtain ⟨c,ok,below⟩ := G.edges_index.mono (theorem_2_2 G p (h.delta pos) h.sparse)
  refine ⟨fun e => ⟨c e,below e⟩,fun x e he f hf eq => ?_⟩
  exact ok x he hf (congrArg Fin.val eq)

end
end MultiTotal.FinalStep
