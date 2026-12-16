import MultiTotalNext.ProtectCharges

/-!
# Polynomial incidence of weighted protection tests

A test reads exactly the trials with an available edge having an
endpoint of nonzero weight. Count in one direction through the support,
and in the other direction through both endpoints of each named edge.
-/

namespace MultiTotal.Protect

open Finset
open scoped Classical
noncomputable section

variable {V E I J : Type} [Fintype V] [Fintype I] [DecidableEq J] {d p : ℕ}
    (G : Graph V E) (S : I → Finset E) (tests : Finset J) (w : J → V → ℝ)

def incidentTrials (x : V) := univ.filter fun i => (G.star (S i) x).Nonempty

def touches (j : J) :=
  (univ.filter fun x => w j x ≠ 0).biUnion (incidentTrials G S)

omit [DecidableEq J] in
theorem touches_read (j : J) : reads G S (w j) (touches G S w j) := by
  intro i x h hit
  exact mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, h⟩,
    mem_filter.mpr ⟨mem_univ _, hit⟩⟩

omit [DecidableEq J] in
theorem touches_count (hd : 2 ≤ d)
    (load : ∀ x, (incidentTrials G S x).card ≤ d ^ p)
    (support : ∀ j ∈ tests, (univ.filter fun x => w j x ≠ 0).card ≤ d ^ p)
    (j : J) (hj : j ∈ tests) : (touches G S w j).card ≤ d ^ (2*p+1) := by
  unfold touches
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _x ∈ univ.filter (fun x => w j x ≠ 0), d ^ p := sum_le_sum fun x _ => load x
    _ = (univ.filter fun x => w j x ≠ 0).card * d ^ p := by simp
    _ ≤ d ^ p * d ^ p := Nat.mul_le_mul_right _ (support j hj)
    _ = d ^ (2*p) := by rw [two_mul, pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)

theorem touches_affected (hd : 2 ≤ d)
    (size : ∀ i, (S i).card ≤ d ^ p)
    (load : ∀ x, (tests.filter fun j => w j x ≠ 0).card ≤ d ^ p)
    (i : I) : (tests.filter fun j => i ∈ touches G S w j).card ≤ d ^ (2*p+1) := by
  let R (x) := tests.filter fun j => w j x ≠ 0
  let U (e : E) := R (G.a e) ∪ R (G.b e)
  have sub : (tests.filter fun j => i ∈ touches G S w j) ⊆ (S i).biUnion U := by
    intro j hj
    obtain ⟨inside, hit⟩ := mem_filter.mp hj
    obtain ⟨x, hx, hi⟩ := mem_biUnion.mp hit
    obtain ⟨e, he⟩ := (mem_filter.mp hi).2
    have read : j ∈ R x := mem_filter.mpr ⟨inside, (mem_filter.mp hx).2⟩
    obtain ⟨he, a | b⟩ := G.mem_star.mp he
    · exact mem_biUnion.mpr ⟨e, he, mem_union_left _ (a.symm ▸ read)⟩
    · exact mem_biUnion.mpr ⟨e, he, mem_union_right _ (b.symm ▸ read)⟩
  have cap (e) : (U e).card ≤ 2 * d ^ p := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (load _) (load _))
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _e ∈ S i, 2 * d ^ p := sum_le_sum fun e _ => cap e
    _ = (S i).card * (2 * d ^ p) := by simp
    _ ≤ d ^ p * (d * d ^ p) :=
      Nat.mul_le_mul (size i) (Nat.mul_le_mul_right _ hd)
    _ = _ := by rw [pow_succ, two_mul p, pow_add]; ring

theorem sparse_reads (hd : 2 ≤ d)
    (size : ∀ i, (S i).card ≤ d ^ p)
    (load : ∀ x, (incidentTrials G S x).card ≤ d ^ p)
    (support : ∀ j ∈ tests, (univ.filter fun x => w j x ≠ 0).card ≤ d ^ p)
    (inc : ∀ x, (tests.filter fun j => w j x ≠ 0).card ≤ d ^ p) :
    (∀ j ∈ tests, (touches G S w j).card ≤ d ^ (2*p+1)) ∧
    (∀ i, (tests.filter fun j => i ∈ touches G S w j).card ≤ d ^ (2*p+1)) ∧
    (∀ j ∈ tests, reads G S (w j) (touches G S w j)) :=
  ⟨touches_count G S tests w hd load support, touches_affected G S tests w hd size inc,
    fun j _ => touches_read G S w j⟩

variable [Fintype E]

omit [Fintype V] [DecidableEq J] in
theorem incident_bound {m : ℕ} (overlap : ∀ e, (univ.filter fun i => e ∈ S i).card ≤ m)
    (x : V) : (incidentTrials G S x).card ≤ G.deg x * m := by
  let B (e : E) := univ.filter fun i => e ∈ S i
  have sub : incidentTrials G S x ⊆ (G.star univ x).biUnion B := by
    intro i hi
    obtain ⟨e, he⟩ := (mem_filter.mp hi).2
    obtain ⟨he, h⟩ := G.mem_star.mp he
    exact mem_biUnion.mpr ⟨e, G.mem_star.mpr ⟨mem_univ _, h⟩,
      mem_filter.mpr ⟨mem_univ _, he⟩⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  refine (sum_le_sum (g := fun _ => m) (fun e _ => overlap e)).trans_eq ?_
  simp [Graph.deg]

omit [Fintype V] [DecidableEq J] in
theorem incident_disjoint (sep : Pairwise fun i j => Disjoint (S i) (S j)) (x : V) :
    (incidentTrials G S x).card ≤ G.deg x := by
  rw [← Nat.mul_one (G.deg x)]
  apply incident_bound
  intro e
  apply card_le_one.mpr
  intro i hi j hj
  by_contra ne
  exact disjoint_left.mp (sep ne) (mem_filter.mp hi).2 (mem_filter.mp hj).2

end
end MultiTotal.Protect
