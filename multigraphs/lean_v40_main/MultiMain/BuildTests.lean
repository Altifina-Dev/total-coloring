import MultiMain.BuildTestsRows

/-!
# A test family for the first stage

Adjoin singletons, both multiplicity rows at every center, the two rows
for boundary and auxiliary names in the center's pad, and all degree
levels of each pad. Pad disjointness makes the additional load at most
3d+1 per vertex. The initial family can specify the sides, exceptional
sets and any further tests needed when restricting to an original copy.
-/

namespace MultiTotal.Stage

open Finset TestBuild
open scoped Classical
noncomputable section

variable {V E I : Type} {d N p : ℕ}

namespace TestBuild

private theorem load_budget (hd : 2 ≤ d) (p : ℕ) :
    d^p + 1 + d + d + d ≤ d^(p+3) := by
  have one : 1 ≤ d^p := Nat.one_le_pow p d (by omega)
  have sq : 4 ≤ d^2 := by nlinarith
  have cube : 2 + 3*d ≤ d^3 := by nlinarith [Nat.mul_le_mul_right d sq]
  rw [pow_add]
  nlinarith [Nat.mul_le_mul_left (d^p) cube]

variable [Fintype V] [DecidableEq V]

private theorem singles_limited {n : ℕ} (pos : 1 ≤ n) :
    Limited (univ.image (fun x : V => ({x} : Finset V))) n 1 := by
  constructor
  · intro U hu
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    rwa [card_singleton]
  · intro x
    have eq {U : Finset V}
        (h : U ∈ (univ.image (fun z : V => ({z} : Finset V))).filter fun S => x ∈ S) :
        U = {x} := by
      obtain ⟨h,hx⟩ := mem_filter.mp h
      obtain ⟨y,_,rfl⟩ := mem_image.mp h
      rw [mem_singleton.mp hx]
    exact card_le_one.mpr fun _ h _ k => (eq h).trans (eq k).symm

variable [Fintype I] {Y : I → Finset V} {c : I → V → ℕ}

def layersAt (Y : I → Finset V) (c : I → V → ℕ) (d : ℕ) :=
  (univ ×ˢ range d).image (fun z : I × ℕ => level (Y z.1) (c z.1) z.2)

omit [Fintype V] in
theorem layers_limited (sep : ∀ i k, i ≠ k → Disjoint (Y i) (Y k))
    (active : ∀ i, (level (Y i) (c i) 0).card ≤ 1001*N*d) :
    Limited (layersAt Y c d) (1001*(N*d)) d := by
  constructor
  · intro U hu
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hu
    have sub : level (Y i) (c i) j ⊆ level (Y i) (c i) 0 := by
      intro x hx
      obtain ⟨hy,hc⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hy,(Nat.zero_le j).trans_lt hc⟩
    rw [← mul_assoc]
    exact (card_le_card sub).trans (active i)
  · intro x
    by_cases hit : ∃ i, x ∈ Y i
    · obtain ⟨i,hi⟩ := hit
      refine le_trans (card_le_card ?_) ((card_image_le (f := level (Y i) (c i))).trans
        (card_range d).le)
      intro U hu
      obtain ⟨hu,hx⟩ := mem_filter.mp hu
      obtain ⟨⟨k,j⟩,hk,rfl⟩ := mem_image.mp hu
      have eq : k = i := by
        by_contra ne
        exact disjoint_left.mp (sep k i ne) (mem_filter.mp hx).1 hi
      subst k
      exact mem_image_of_mem _ (mem_product.mp hk).2
    · have empty : (layersAt Y c d).filter (fun U => x ∈ U) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro U hu
        obtain ⟨hu,hx⟩ := mem_filter.mp hu
        obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hu
        exact hit ⟨i,(mem_filter.mp hx).1⟩
      simp [empty]

variable [DecidableEq E]

def indicated (B : I → Finset E) (Y : I → Finset V) (x : V) :=
  (univ.filter fun i => x ∈ Y i).biUnion B

omit [Fintype V] in
theorem indicated_eq (B : I → Finset E) (sep : ∀ i k, i ≠ k → Disjoint (Y i) (Y k))
    (i : I) (x : V) (hx : x ∈ Y i) : indicated B Y x = B i := by
  ext e
  constructor
  · intro he
    obtain ⟨k,hk,hb⟩ := mem_biUnion.mp he
    have eq : k = i := by
      by_contra ne
      exact disjoint_left.mp (sep k i ne) (mem_filter.mp hk).2 hx
    exact eq ▸ hb
  · exact fun he => mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,he⟩

end TestBuild

variable [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq E]

theorem build_tests (G : Graph V E) (D : Finset E) (B : I → Finset E)
    (Y : I → Finset V) (c : I → V → ℕ) (a : I → ℝ) (U : Finset (Finset V))
    (hd : 2 ≤ d) (np : 0 < N) (deg : ∀ x, (G.star D x).card ≤ d)
    (mu : (G.spanning D).mu ≤ 2) (sub : ∀ i, B i ⊆ D)
    (pads : ∀ i, (Y i).card ≤ 2002*(N*d))
    (sep : ∀ i k, i ≠ k → Disjoint (Y i) (Y k))
    (param : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (degree : ∀ i, ∀ y ∈ Y i, (G.star (B i) y).card ≤ c i y)
    (cap : ∀ i, ∀ y ∈ Y i, c i y ≤ d)
    (weight : ∀ i, ∑ y ∈ Y i, (c i y : ℝ) ≤ a i * (d:ℝ)^2 + 2*d)
    (active : ∀ i, (level (Y i) (c i) 0).card ≤ 1001*N*d)
    (few : ∀ x, (U.filter fun Z => x ∈ Z).card ≤ d^p)
    (size : ∀ Z ∈ U, Z.card ≤ 1001*(N*d)) :
    ∃ T, U ⊆ T ∧ Tests G D T B Y c a d N (p+3) := by
  let W := indicated B Y
  let singles := univ.image (fun x : V => ({x} : Finset V))
  let T := U ∪ singles ∪ rows G (fun _ => D) ∪ rows G W ∪ layersAt Y c d
  have wd (y : V) : W y ⊆ D := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact sub i hi
  have dn : d ≤ 1001*(N*d) :=
    (Nat.le_mul_of_pos_left _ np).trans (Nat.le_mul_of_pos_left _ (by decide))
  have base : Limited U (1001*(N*d)) (d^p) := ⟨size,few⟩
  have start : Limited singles (1001*(N*d)) 1 := singles_limited (by omega)
  have lim : Limited T (1001*(N*d)) (d^p + 1 + d + d + d) :=
    (((base.union start).union (rows_limited deg dn (fun _ => D) (fun _ => Subset.rfl))).union
      (rows_limited deg dn W wd)).union (layers_limited sep active)
  have all : rows G (fun _ => D) ⊆ T := fun _ h =>
    mem_union_left _ (mem_union_left _ (mem_union_right _ h))
  have selected : rows G W ⊆ T := fun _ h => mem_union_left _ (mem_union_right _ h)
  refine ⟨T,fun _ h => mem_union_left _ (mem_union_left _
    (mem_union_left _ (mem_union_left _ h))),?_,?_,lim.size,?_,pads,sep,param,?_⟩
  · exact fun x => mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ x)))))
  · intro x
    refine le_trans (le_of_eq ?_) ((lim.few x).trans (load_budget hd p))
    apply congrArg Finset.card
    ext Z
    simp only [mem_filter]
  · exact fun y => rows_cover mu all rfl Subset.rfl (deg y)
  · intro i
    refine ⟨degree i,cap i,weight i,active i,?_,?_⟩
    · intro y hy _
      exact rows_cover mu selected (indicated_eq B sep i y hy) (sub i) (degree i y hy)
    · intro j hj
      exact mem_union_right _ (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mem_univ i,hj⟩,rfl⟩)

def boundaryCounts (G : Graph V E) (B : I → Finset E) (i : I) (x : V) :=
  (G.star (B i) x).card

theorem build_tests_exact (G : Graph V E) (D : Finset E) (B : I → Finset E)
    (Y : I → Finset V) (a : I → ℝ) (U : Finset (Finset V))
    (hd : 2 ≤ d) (np : 0 < N) (deg : ∀ x, (G.star D x).card ≤ d)
    (mu : (G.spanning D).mu ≤ 2) (sub : ∀ i, B i ⊆ D)
    (pads : ∀ i, (Y i).card ≤ 2002*(N*d))
    (sep : ∀ i k, i ≠ k → Disjoint (Y i) (Y k))
    (param : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (weight : ∀ i, ∑ y ∈ Y i, ((G.star (B i) y).card : ℝ) ≤ a i * (d:ℝ)^2 + 2*d)
    (active : ∀ i, (level (Y i) (boundaryCounts G B i) 0).card ≤ 1001*N*d)
    (few : ∀ x, (U.filter fun Z => x ∈ Z).card ≤ d^p)
    (size : ∀ Z ∈ U, Z.card ≤ 1001*(N*d)) :
    ∃ T, U ⊆ T ∧ Tests G D T B Y (boundaryCounts G B) a d N (p+3) :=
  build_tests G D B Y (boundaryCounts G B) a U hd np deg mu sub pads sep param
    (fun _ _ _ => le_rfl) (fun i y _ =>
      (card_le_card (filter_subset_filter _ (sub i))).trans (deg y)) weight active few size

end
end MultiTotal.Stage
