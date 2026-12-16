import MultiComparison.Theorem
import MultiPrepare.Neighbors

/-!
Test the neighborhoods of regular vertices seen from each vertex of
the auxiliary graph, together with the original neighborhood tests.
A vertex can occur in an auxiliary test only if it is adjacent to
the center. This controls the number of tests even when some centers
have the same neighborhood.
-/

namespace MultiTotal.Prepare

open Finset Division
open scoped Classical
noncomputable section

private theorem union_count {V : Type} [DecidableEq V]
    (H Z : Finset (Finset V)) (x : V) :
    ((H ∪ Z).filter fun S => x ∈ S).card ≤
      (H.filter fun S => x ∈ S).card + (Z.filter fun S => x ∈ S).card := by
  rw [filter_union]
  exact card_union_le _ _

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (R : Finset V) (H : Finset (Finset V)) {d N : ℕ}

def preTests : Finset (Finset V) := univ.image (nbr G R) ∪ H

theorem nbr_mem_preTests (x : V) : nbr G R x ∈ preTests G R H :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ x))

theorem old_preTests : H ⊆ preTests G R H := subset_union_right

theorem preTests_small (deg : ∀ x, G.deg x ≤ d)
    (size : ∀ S ∈ H, S ⊆ R ∧ S.card ≤ d) :
    ∀ S ∈ preTests G R H, S ⊆ R ∧ S.card ≤ d := by
  intro S hs
  rcases mem_union.mp hs with h | h
  · obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact ⟨inter_subset_left,(nbr_degree G R x).trans (deg x)⟩
  · exact size S h

theorem preTests_few (deg : ∀ x, G.deg x ≤ d)
    (few : ∀ x, (H.filter fun S => x ∈ S).card ≤ d) :
    ∀ x, ((preTests G R H).filter fun S => x ∈ S).card ≤ 2 * d := by
  intro x
  have sub : ((univ.image (nbr G R)).filter fun S => x ∈ S) ⊆
      ((G.view univ).neighborFinset x).image (nbr G R) := by
    intro S hs
    obtain ⟨mem,hx⟩ := mem_filter.mp hs
    obtain ⟨y,_,rfl⟩ := mem_image.mp mem
    refine mem_image_of_mem _ ?_
    rw [SimpleGraph.mem_neighborFinset]
    exact ((mem_nbr G R y x).mp hx).2.symm
  have bound := (card_le_card sub).trans card_image_le
  rw [SimpleGraph.card_neighborFinset_eq_degree] at bound
  rw [two_mul]
  exact (union_count _ H x).trans (Nat.add_le_add
    (bound.trans ((Factor.view_degree G univ x).trans (deg x))) (few x))

theorem preTests_frame {J C : Type} {p : ℕ} {P : Plan G J p} (T : Frame P C)
    (reg : R = P.X ∪ P.W) (deg : ∀ x, G.deg x ≤ T.D)
    (mult : ∀ x ∈ R, ∀ y ∈ R, (G.bundle x y).card ≤ T.μ)
    (dp : 2 ≤ T.D) (np : 1 ≤ N) (sz : T.n = N * T.D)
    (size : ∀ S ∈ H, S ⊆ R ∧ S.card ≤ T.D)
    (few : ∀ x, (H.filter fun S => x ∈ S).card ≤ T.D) :
    T.Tests 2 N (preTests G R H) ∅ ∅ := by
  have sub : P.X ⊆ R := by rw [reg]; exact subset_union_left
  have top : T.D ≤ 1001 * (N * T.D) :=
    (Nat.le_mul_of_pos_left T.D np).trans (Nat.le_mul_of_pos_left _ (by decide))
  have small := preTests_small G R H deg size
  refine ⟨fun x hx y hy => mult x (sub hx) y (sub hy),fun S hs => (small S hs).2.trans top,
    ?_,?_,by simp,by simp,by simp,by simp,by simp⟩
  · intro S hs
    rw [← reg,sz]
    exact Or.inl ⟨(small S hs).1,(small S hs).2.trans top⟩
  · intro x
    rw [pow_two]
    exact (preTests_few G R H deg few x).trans (Nat.mul_le_mul_right T.D dp)

theorem preTests_sample (deg : ∀ x, G.deg x ≤ d) (np : 1 ≤ N)
    (size : ∀ S ∈ H, S ⊆ R ∧ S.card ≤ d)
    (few : ∀ x, (H.filter fun S => x ∈ S).card ≤ d)
    (Z : Finset (Finset V)) (large : ∀ S ∈ Z, (S.card : ℝ) ≤ 2001 * N * d)
    (load : ∀ x, (Z.filter fun S => x ∈ S).card ≤ 2 * d) :
    (∀ S ∈ preTests G R H ∪ Z, (S.card : ℝ) ≤ 2001 * N * d) ∧
    ∀ x, ((preTests G R H ∪ Z).filter fun S => x ∈ S).card ≤ 4 * d := by
  constructor
  · intro S hs
    rcases mem_union.mp hs with h | h
    · have one : (1 : ℝ) ≤ 2001 * N := by exact_mod_cast (show 1 ≤ 2001 * N by omega)
      exact (Nat.cast_le.mpr (preTests_small G R H deg size S h).2).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg d) one)
    · exact large S h
  · intro x
    exact (union_count _ Z x).trans ((Nat.add_le_add
      (preTests_few G R H deg few x) (load x)).trans (by omega))

theorem preTests_sample_nat (deg : ∀ x, G.deg x ≤ d) (np : 1 ≤ N)
    (size : ∀ S ∈ H, S ⊆ R ∧ S.card ≤ d)
    (few : ∀ x, (H.filter fun S => x ∈ S).card ≤ d)
    (Z : Finset (Finset V)) (large : ∀ S ∈ Z, S.card ≤ 2001 * N * d)
    (load : ∀ x, (Z.filter fun S => x ∈ S).card ≤ 2 * d) :
    (∀ S ∈ preTests G R H ∪ Z, (S.card : ℝ) ≤ 2001 * N * d) ∧
    ∀ x, ((preTests G R H ∪ Z).filter fun S => x ∈ S).card ≤ 4 * d :=
  preTests_sample G R H deg np size few Z (fun S hs => by exact_mod_cast large S hs) load

end
end MultiTotal.Prepare
