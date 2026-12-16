import MultiIteration.Regular

/-! Complete the regular tests by adding the singleton tests, the
assigned high vertices and both padding shores. Each of these four
families contributes at most one test at a vertex. -/

namespace MultiTotal.Inputs

open Finset Division Division.Frame Iteration
open scoped Classical

variable {V E I J : Type} [DecidableEq V]

private theorem at_most_one {B : Type} (S : Finset B) (f : B → Finset V)
    (sep : Pairwise fun i j => Disjoint (f i) (f j)) (x : V) :
    ((S.image f).filter fun U => x ∈ U).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro U hu W hw
  obtain ⟨hit,hx⟩ := mem_filter.mp hu
  obtain ⟨mem,hy⟩ := mem_filter.mp hw
  obtain ⟨i,_,rfl⟩ := mem_image.mp hit
  obtain ⟨j,_,rfl⟩ := mem_image.mp mem
  exact congrArg f (by_contra fun ne => disjoint_left.mp (sep ne) hx hy)

private theorem readers {d a : ℕ} (hd : 2 ≤ d) : d^a + d^2 + 4 ≤ d^(a+6) := by
  have one : 0 < d := by omega
  have l : d^a ≤ d^(a+2) := Nat.pow_le_pow_right one (by omega)
  have r : d^2 ≤ d^(a+2) := Nat.pow_le_pow_right one (by omega)
  have base : 4 ≤ d^2 := Nat.pow_le_pow_left hd 2
  have room : 3 ≤ d^4 := (show 3 ≤ 2^4 by decide).trans (Nat.pow_le_pow_left hd 4)
  rw [show a+6 = a+2+4 by omega,pow_add _ (a+2)]
  exact le_trans (by omega) (Nat.mul_le_mul_left _ room)

variable {G : Graph V E} {p : ℕ} [Fintype I] [Fintype J]

theorem make_all_tests (P : Plan G J p) (L Z : I → Finset V) {d N a : ℕ}
    (hd : 2 ≤ d) (np : 1 ≤ N)
    (left : ∀ i, L i ⊆ P.X ∪ P.W ∧ (L i).card ≤ 1001*(N*d))
    (right : ∀ i, Z i ⊆ P.X ∪ P.W ∧ (Z i).card ≤ 1001*(N*d))
    (sepL : Pairwise fun i j => Disjoint (L i) (L j))
    (sepZ : Pairwise fun i j => Disjoint (Z i) (Z j))
    (high : ∀ i, (assigned P i).card ≤ N*d)
    (X Y : Finset (Finset V))
    (xs : ∀ U ∈ X, U ⊆ P.X ∪ P.W ∧ U.card ≤ d)
    (xf : ∀ x, (X.filter fun U => x ∈ U).card ≤ d^a)
    (ys : ∀ U ∈ Y, U ⊆ P.X ∪ P.W ∧ U.card ≤ d)
    (yf : ∀ x, (Y.filter fun U => x ∈ U).card ≤ d^2) :
    ∃ H, X ⊆ H ∧ Y ⊆ H ∧ Regular P L Z H d N (a+6) := by
  let R := P.X ∪ P.W
  let one : V → Finset V := fun x => {x}
  let H := X ∪ Y ∪ R.image one ∪ univ.image (assigned P) ∪ univ.image L ∪ univ.image Z
  have small : N*d ≤ 1001*(N*d) := Nat.le_mul_of_pos_left _ (by decide)
  have cap : d ≤ 1001*(N*d) := (Nat.le_mul_of_pos_left _ np).trans small
  have sep : Pairwise fun i j => Disjoint (assigned P i) (assigned P j) := by
    intro i j ne
    refine disjoint_left.mpr fun x hi hj => ne ?_
    exact Option.some.inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have singles : Pairwise fun i j => Disjoint (one i) (one j) := by
    intro i j ne
    exact disjoint_left.mpr fun _ hi hj =>
      ne ((mem_singleton.mp hi).symm.trans (mem_singleton.mp hj))
  refine ⟨H,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro U hu
    simp [H,hu]
  · intro U hu
    simp [H,hu]
  · intro U hu
    simp only [H,mem_union,mem_image] at hu
    rcases hu with ((((hx | hy) | ⟨x,hx,rfl⟩) | ⟨i,_,rfl⟩) | ⟨i,_,rfl⟩) | ⟨i,_,rfl⟩
    · exact ⟨(xs U hx).1,(xs U hx).2.trans cap⟩
    · exact ⟨(ys U hy).1,(ys U hy).2.trans cap⟩
    · exact ⟨singleton_subset_iff.mpr hx,by rw [show one x = {x} from rfl,card_singleton]; omega⟩
    · exact ⟨(filter_subset _ _).trans subset_union_right,(high i).trans small⟩
    · exact left i
    · exact right i
  · intro x
    simp only [H,filter_union]
    apply le_trans _ (readers (a := a) hd)
    have step {U W : Finset (Finset V)} {u v : ℕ} (m : U.card ≤ u) (n : W.card ≤ v) :
        (U ∪ W).card ≤ u+v := (card_union_le _ _).trans (Nat.add_le_add m n)
    have joined := step (step (step (step (step (xf x) (yf x)) (at_most_one R one singles x))
      (at_most_one univ _ sep x)) (at_most_one univ L sepL x)) (at_most_one univ Z sepZ x)
    exact joined
  · intro x hx
    have mem : {x} ∈ R.image one := mem_image.mpr ⟨x,hx,rfl⟩
    simp only [H,mem_union,mem,or_true,true_or]
  · intro i
    have mem := mem_image_of_mem (assigned P) (mem_univ i)
    simp only [H,mem_union,mem,or_true,true_or]
  · intro i
    have mem := mem_image_of_mem L (mem_univ i)
    simp only [H,mem_union,mem,or_true,true_or]
  · intro i
    exact mem_union_right _ (mem_image_of_mem Z (mem_univ i))

end MultiTotal.Inputs
