import MultiStages.Tests

/-! Simultaneous tests. Combining the demands increases the incidence
exponent by at most one. The degree threshold precedes all graph data. -/

namespace MultiTotal.Protect

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {G : Graph V E}
    {S : I → Finset V} {d p q : ℕ} {C : ℝ} {P Q : (V → ℕ) → Prop}

theorem Testable.combine (a : Testable G S d p C P) (b : Testable G S d q C Q) (hd : 2 ≤ d) :
    Testable G S d (max p q + 1) C (fun f => P f ∧ Q f) := by
  obtain ⟨J,fj,w,s,m,size,load,wt,avg,cap,finish⟩ := a
  obtain ⟨K,fk,v,t,n,siz,inc,unit,mean,lim,last⟩ := b
  let W := Sum.elim w v
  let X := Sum.elim s t
  let M := Sum.elim m n
  have dp : 0 < d := by omega
  have both : d^p + d^q ≤ d^(max p q + 1) := by
    rw [pow_succ]
    have left := Nat.pow_le_pow_right dp (le_max_left p q)
    have right := Nat.pow_le_pow_right dp (le_max_right p q)
    exact le_trans (by omega : d^p + d^q ≤ d^(max p q) * 2) (Nat.mul_le_mul_left _ hd)
  refine ⟨J ⊕ K,inferInstance,W,X,M,?_,?_,?_,?_,?_,?_⟩
  · rintro (j|k)
    · exact (size j).trans ((Nat.le_add_right _ _).trans both)
    · exact (siz k).trans ((Nat.le_add_left _ _).trans both)
  · intro x
    let A := univ.filter fun j => w j x ≠ 0
    let B := univ.filter fun k => v k x ≠ 0
    have sub : (univ.filter fun i => W i x ≠ 0) ⊆
        (A.image Sum.inl ∪ B.image Sum.inr : Finset (J ⊕ K)) := by
      rintro (j|k) h
      · exact mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr
          ⟨mem_univ _,(mem_filter.mp h).2⟩,rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨k,mem_filter.mpr
          ⟨mem_univ _,(mem_filter.mp h).2⟩,rfl⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      ((Nat.add_le_add (card_image_le.trans (load x)) (card_image_le.trans (inc x))).trans both))
  · rintro (j|k)
    · exact wt j
    · exact unit k
  · rintro (j|k)
    · exact avg j
    · exact mean k
  · rintro (j|k)
    · exact cap j
    · exact lim k
  · intro f h
    exact ⟨finish f fun j => h (.inl j),last f fun k => h (.inr k)⟩

theorem simultaneous_fees (p : ℕ) (C : ℝ) (cp : 1 ≤ C) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀,
      ∀ {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
        (G : Graph V E) (S : I → Finset V) (P : (V → ℕ) → Prop),
        (∀ v, G.deg v = d) → G.mu ≤ 2 →
        (∀ i, 49/100*(d:ℝ) ≤ (S i).card) →
        (∀ i j, i ≠ j → Disjoint (S i) (S j)) → (∀ i, (S i).card ≤ d) →
        Testable G S d p C P →
        ∃ F : Finset E, ∃ f : V → ℕ, P f ∧
          (∀ i, Graph.quota d (S i) ≤ (F ∩ G.boundary (S i)).card) ∧
          (∀ x, (G.star F x).card ≤ f x) ∧
          (∀ e ∈ F, ∃ i, e ∈ G.boundary (S i)) := by
  obtain ⟨D,go⟩ := choose_fees_sparse p C cp
  refine ⟨D,?_⟩
  intro d hd V E I _ _ _ G S P reg mu big dis size tests
  obtain ⟨J,fj,w,s,m,supp,inc,wt,avg,cap,endp⟩ := tests
  obtain ⟨L,sub,bound,cost⟩ := go d hd G S reg mu big (fun {i j} h => dis i j h) size
    univ w s m (fun j _ => supp j) inc (fun j _ => wt j) (fun j _ => avg j) (fun j _ => cap j)
  refine ⟨univ.biUnion L,fees G L,endp _ (fun j => cost j (mem_univ _)),?_,?_,?_⟩
  · intro i
    rw [← (sub i).2]
    exact card_le_card (subset_inter (subset_biUnion_of_mem L (mem_univ _)) (sub i).1)
  · intro x
    simpa [lost] using bound univ x
  · intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact ⟨i,(sub i).1 hi⟩

end
end MultiTotal.Protect
