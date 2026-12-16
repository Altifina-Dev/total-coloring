import MultiPhysical.Actual
import MultiPhysical.Thin
import MultiGroupBalance.Incidence
import MultiRestriction.Hits

/-! Count the original names after restriction. A physical mask
selects a prescribed subset of those names, without counting private
pairs. Summing the color counts recovers the corresponding incidence
total in the original multigraph. -/

namespace MultiTotal.Physical

open Finset Division
open scoped Classical
noncomputable section

variable {V E I J C : Type} {t : ℕ} (M : Fin t → Finset E)
    (D F : Fin t → Finset (V × V)) (U : Finset E)

def mask : Finset (Name M D F) :=
  univ.filter fun e => ∃ c, ∃ a : ↥(M c), e = ⟨c,.inl a⟩ ∧ a.val ∈ U

theorem mem_mask {e : Name M D F} :
    e ∈ mask M D F U ↔ ∃ c, ∃ a : ↥(M c), e = ⟨c,.inl a⟩ ∧ a.val ∈ U :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem mask_sub : mask M D F U ⊆ actualNames M D F := by
  intro e he
  obtain ⟨c,a,rfl,_⟩ := (mem_mask M D F U).mp he
  exact actual_mem M D F c a

theorem mask_source (e : ↥(actualNames M D F)) :
    e.val ∈ mask M D F U ↔ (source M D F e).2.val ∈ U := by
  rw [mem_mask,source_spec M D F e]
  generalize source M D F e = p
  obtain ⟨b,z⟩ := p
  constructor
  · rintro ⟨c,a,eq,mem⟩
    change (⟨b,.inl z⟩ : Name M D F) = ⟨c,.inl a⟩ at eq
    obtain rfl := (Sigma.mk.inj eq).1
    have same : z = a := Sum.inl.inj (eq_of_heq (Sigma.mk.inj eq).2)
    subst a
    exact mem
  exact fun mem => ⟨b,z,rfl,mem⟩

theorem mask_univ [Fintype E] : mask M D F univ = actualNames M D F := by
  refine Subset.antisymm (mask_sub M D F univ) ?_
  intro e he
  exact (mask_source M D F univ ⟨e,he⟩).mpr (mem_univ _)

variable {M D F U} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [Fintype E] {T : Frame P C}
    {L Z : I → Finset V} {A : Finset E}
    (h : Restriction.Family T L Z A M D F) (K : Finset E)

theorem count_mask (U : Finset E) (S : Finset V) (c : Fin t) :
    GroupBalance.count (coloring h K) S (mask (cut M K) D (emptyPairs V t) U) c =
      ∑ x ∈ S, (G.star (cut (cut M K) U c) x).card := by
  refine sum_congr rfl fun x _ => ?_
  symm
  refine card_bij (fun a ha => ⟨c,.inl ⟨a,(mem_cut.mp (G.mem_star.mp ha).1).1⟩⟩) ?_ ?_ ?_
  · intro a ha
    obtain ⟨mem,inc⟩ := G.mem_star.mp ha
    obtain ⟨inK,inU⟩ := mem_cut.mp mem
    exact mem_filter.mpr ⟨(Graph.mem_star _).mpr
      ⟨(mem_mask _ _ _ _).mpr ⟨c,⟨a,inK⟩,rfl,inU⟩,inc⟩,rfl⟩
  · intro a ha b hb eq
    exact congrArg Subtype.val (Sum.inl.inj (eq_of_heq (Sigma.mk.inj eq).2))
  · intro e he
    obtain ⟨star,col⟩ := mem_filter.mp he
    obtain ⟨mem,inc⟩ := (Graph.mem_star _).mp star
    obtain ⟨b,a,rfl,inU⟩ := (mem_mask _ _ _ _).mp mem
    change b = c at col
    subst b
    exact ⟨a.val,G.mem_star.mpr ⟨mem_cut.mpr ⟨a.property,inU⟩,inc⟩,rfl⟩

theorem count_actual (S : Finset V) (c : Fin t) :
    GroupBalance.count (coloring h K) S (actualNames (cut M K) D (emptyPairs V t)) c =
      ∑ x ∈ S, (G.star (cut M K c) x).card := by
  have eq : cut (cut M K) univ c = cut M K c := by
    ext e
    rw [mem_cut,and_iff_left (mem_univ _)]
  rw [← mask_univ,count_mask,eq]

theorem total_mask (U : Finset E) (S : Finset V) :
    (∑ c, (GroupBalance.count (coloring h K) S (mask (cut M K) D (emptyPairs V t) U) c : ℝ)) =
      Restriction.hits G (cut (cut M K) U) S := by
  simp only [count_mask,Nat.cast_sum,Restriction.hits]

theorem total_actual (S : Finset V) :
    (∑ c, (GroupBalance.count (coloring h K) S (actualNames (cut M K) D (emptyPairs V t)) c : ℝ)) =
      Restriction.hits G (cut M K) S := by
  simp only [count_actual,Nat.cast_sum,Restriction.hits]

end
end MultiTotal.Physical
