import MultiFactors.Round

/-! Add both shores of every group to the tests on regular vertices.
A vertex lies on at most one shore, independently of the number of groups. -/

namespace MultiTotal.Iteration

open Finset Division Division.Frame
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} [Fintype V] [DecidableEq V]
    {P : Plan G J p} (T : Frame P C)

theorem separated_groups :
    Pairwise fun i l => Disjoint ((T.layer T.A T.D).B i) ((T.layer T.A T.D).B l) := by
  intro i l ne
  refine disjoint_left.mpr fun x hi hl => ne ?_
  exact Option.some.inj (((T.mem_B i x).mp hi).2.symm.trans ((T.mem_B l x).mp hl).2)

private theorem side_subset (i : J) (b : Bool) :
    part P i b ⊆ (T.layer T.A T.D).B i := by
  intro x hx
  obtain ⟨_,out,cell,_⟩ := mem_filter.mp hx
  exact (T.mem_B i x).mpr ⟨out,cell⟩

variable [Fintype J] (H : Finset (Finset V)) {N a : ℕ}

def withParts (P : Plan G J p) (H : Finset (Finset V)) : Finset (Finset V) :=
  H ∪ (univ.image fun w : J × Bool => part P w.1 w.2)

theorem withParts_sub (P : Plan G J p) (H : Finset (Finset V)) : H ⊆ withParts P H :=
  subset_union_left

theorem withParts_mem (P : Plan G J p) (H : Finset (Finset V)) (i : J) (b : Bool) :
    part P i b ∈ withParts P H :=
  mem_union_right _ (mem_image.mpr ⟨(i,b),mem_univ _,rfl⟩)

theorem withParts_small (np : 0 < N)
    (reg : ∀ Y ∈ H, Y ⊆ P.X ∪ P.W ∧ Y.card ≤ 1001*(N*T.D))
    (bound : ∀ i, ((T.layer T.A T.D).B i).card ≤ T.D) :
    ∀ Y ∈ withParts P H, Y.card ≤ 1001*(N*T.D) := by
  intro Y hY
  rcases mem_union.mp hY with h | h
  · exact (reg Y h).2
  obtain ⟨w,_,rfl⟩ := mem_image.mp h
  have high : T.D ≤ N*T.D := Nat.le_mul_of_pos_left _ np
  exact (card_le_card (side_subset T w.1 w.2)).trans
    ((bound w.1).trans (high.trans (Nat.le_mul_of_pos_left _ (by decide))))

theorem withParts_kind (sz : T.n = N*T.D)
    (reg : ∀ Y ∈ H, Y ⊆ P.X ∪ P.W ∧ Y.card ≤ 1001*(N*T.D)) :
    ∀ Y ∈ withParts P H, (Y ⊆ P.X ∪ P.W ∧ Y.card ≤ 1001*T.n) ∨
      ∃ i, Y ⊆ (T.layer T.A T.D).B i := by
  intro Y hY
  rcases mem_union.mp hY with h | h
  · exact .inl (by rw [sz]; exact reg _ h)
  obtain ⟨w,_,rfl⟩ := mem_image.mp h
  exact .inr ⟨w.1,side_subset T w.1 w.2⟩

theorem withParts_few (big : 2 ≤ T.D)
    (few : ∀ x, (H.filter fun Y => x ∈ Y).card ≤ T.D^a) (x : V) :
    ((withParts P H).filter fun Y => x ∈ Y).card ≤ T.D^(a+2) := by
  have one : ((univ.image fun w : J × Bool => part P w.1 w.2).filter
      fun Y => x ∈ Y).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro Y hy Z hz
    obtain ⟨hY,xy⟩ := mem_filter.mp hy
    obtain ⟨hZ,xz⟩ := mem_filter.mp hz
    obtain ⟨u,_,rfl⟩ := mem_image.mp hY
    obtain ⟨v,_,rfl⟩ := mem_image.mp hZ
    obtain ⟨_,_,cu,su⟩ := mem_filter.mp xy
    obtain ⟨_,_,cv,sv⟩ := mem_filter.mp xz
    have eq : u = v := Prod.ext (Option.some.inj (cu.symm.trans cv)) (su.symm.trans sv)
    rw [eq]
  rw [withParts,filter_union,pow_add]
  have low : 0 < T.D^a := pow_pos (by omega) _
  have two : 2 ≤ T.D^2 := (by decide : 2 ≤ 2^2).trans (Nat.pow_le_pow_left big 2)
  exact (card_union_le _ _).trans ((Nat.add_le_add (few x) one).trans
    ((show T.D^a+1 ≤ T.D^a*2 by omega).trans (Nat.mul_le_mul_left _ two)))

end
end MultiTotal.Iteration
