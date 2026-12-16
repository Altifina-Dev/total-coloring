import MultiSplit.Plan

/-! Incidences and edge names before and after restoring high degrees. -/

namespace MultiTotal.Division.Plan

open Finset Factor TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E J : Type} {G : Graph V E} {p : ℕ} (P : Plan G J p)
  {A D C : Finset E}

theorem star_sub (G : Graph V E) (sub : C ⊆ A) (x : V) : G.star C x ⊆ G.star A x :=
  fun _ h => G.mem_star.mpr ⟨sub (G.mem_star.mp h).1,(G.mem_star.mp h).2⟩

theorem rows (sub : C ⊆ P.R) (x : V) :
    G.star C x = if x ∈ P.W then row P.u C x else row P.v C x := by
  ext e
  by_cases h : e ∈ C
  · obtain ⟨ends,hw,_,hn,_⟩ := P.reserve e (sub h)
    unfold Graph.Joins at ends
    split <;> simp only [Graph.mem_star,Graph.Inc,row,mem_filter,h,true_and] <;> grind
  · split <;> simp [row,h]

theorem off (sub : C ⊆ P.R) {x : V} (hx : x ∉ P.W) : row P.u C x = ∅ := by
  ext e
  simp only [row,mem_filter,notMem_empty,iff_false]
  intro h
  exact hx (h.2 ▸ (P.reserve e (sub h.1)).2.1)

theorem avoid (sub : C ⊆ P.R) {x : V} (hx : x ∈ P.X) : G.star C x = ∅ := by
  have hw := disjoint_left.mp P.sep hx
  rw [P.rows sub,ite_eq_right hw]
  ext e
  simp only [row,mem_filter,notMem_empty,iff_false]
  intro h
  exact (P.reserve e (sub h.1)).2.2.1 (h.2.symm ▸ hx)

theorem no_mass (sub : C ⊆ P.R) {S : Finset V} (hs : S ⊆ P.X) :
    mass C (inSet G S) = 0 := by
  have eq : part G C S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨h,a,_⟩ := mem_filter.mp he
    have hit := G.mem_star.mpr (show e ∈ C ∧ G.Inc (G.a e) e from ⟨h,.inl rfl⟩)
    rw [P.avoid sub (hs a)] at hit
    exact notMem_empty e hit
  rw [mass_part,eq,card_empty,Nat.cast_zero]

variable [DecidableEq E]

theorem saved_sub (A : Finset E) : P.saved A ⊆ A := inter_subset_left

theorem in_R (A : Finset E) : P.saved A ⊆ P.R := inter_subset_right

theorem pieces (A : Finset E) : P.rest A ∪ P.saved A = A :=
  sdiff_union_of_subset (P.saved_sub A)

theorem apart (A : Finset E) : Disjoint (P.rest A) (P.saved A) :=
  (apart_diff A (P.saved A)).symm

theorem restore_saved (hd : D ⊆ P.rest A) (hc : C ⊆ P.saved A) :
    P.saved (D ∪ C) = C := by
  ext e
  simp only [saved,mem_inter,mem_union]
  constructor
  · rintro ⟨h|h,mem⟩
    · obtain ⟨ha,hn⟩ := mem_sdiff.mp (hd h)
      exact (hn (mem_inter.mpr ⟨ha,mem⟩)).elim
    · exact h
  exact fun h => ⟨Or.inr h,P.in_R A (hc h)⟩

theorem star_add (G : Graph V E) (dis : Disjoint D C) (x : V) :
    (G.star (D ∪ C) x).card = (G.star D x).card + (G.star C x).card := by
  unfold Graph.star
  rw [filter_union,card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))]

theorem cl_add (dis : Disjoint D C) (x : V) (j : Fin p) :
    P.cl (D ∪ C) x j = P.cl D x j + P.cl C x j := by
  unfold cl Graph.star
  rw [filter_union,filter_union,card_union_of_disjoint
    (dis.mono ((filter_subset _ _).trans (filter_subset _ _))
      ((filter_subset _ _).trans (filter_subset _ _)))]

theorem in_X (A : Finset E) {x : V} (hx : x ∈ P.X) :
    (G.star (P.rest A) x).card = (G.star A x).card := by
  have h := star_add G (P.apart A) x
  rwa [P.pieces,P.avoid (P.in_R A) hx,card_empty,add_zero,eq_comm] at h

end
end MultiTotal.Division.Plan
