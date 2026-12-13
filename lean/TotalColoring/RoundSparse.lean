import TotalColoring.RoundCut
import TotalColoring.RoundDelete
import TotalColoring.RoundNeighborhood

/-! Cutting the long components by deleting vertices. In a graph of
maximum degree two, removing a vertex can affect only its own tests
and those of its two neighbors. -/

namespace TotalColoring.Round

open Finset
open scoped Classical
noncomputable section

def cost (p : ℕ) := 3 * (2 * (p + 8) + 2)

theorem cut (p : ℕ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], (∀ x, G.degree x ≤ 2) →
      ∀ A : Finset (Finset V), (∀ T ∈ A, 3 * T.card ≤ d ^ 3) →
        (∀ x, (A.filter fun T => x ∈ T).card ≤ d ^ p) →
        ∃ U : Finset V, (∀ T ∈ A, (T ∩ near G U).card ≤ cost p) ∧
          ∀ S : Finset V, (G.induce (S : Set V)).Connected → Disjoint S U → S.card ≤ 6 * d ^ 8 := by
  obtain ⟨D, ready⟩ := delete (p + 8) (by omega)
  refine ⟨max 4 D, ?_⟩
  intro d hd V _ _ G _ low A small few
  obtain ⟨four, large⟩ := max_le_iff.mp hd
  have pos : 0 < d := by omega
  obtain ⟨B, good, sep, maximal⟩ := pack G (by positivity : 0 < d ^ 8)
  have short (S) (hs : S ∈ A.image (near G)) : S.card ≤ d ^ 3 := by
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hs
    exact (near_small G low T).trans (small T ht)
  have long (S) (hs : S ∈ B) : d ^ 8 ≤ S.card ∧ S.card ≤ d ^ (p + 8) := by
    rw [(good S hs).1]
    exact ⟨le_rfl, Nat.pow_le_pow_right pos (by omega)⟩
  have readers (x : V) :
      (((A.image (near G)) ∪ B).filter fun S => x ∈ S).card ≤ d ^ (p + 8) := by
    have one : (B.filter fun S => x ∈ S).card ≤ 1 := by
      apply card_le_one.mpr
      intro S hs T ht
      obtain ⟨sb, sx⟩ := mem_filter.mp hs
      obtain ⟨tb, tx⟩ := mem_filter.mp ht
      exact by_contra fun ne => disjoint_left.mp (sep S sb T tb ne) sx tx
    have lo : 1 ≤ d ^ p := Nat.one_le_pow p d pos
    rw [filter_union]
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add (near_few G low A few x) one).trans
    calc
      _ ≤ d ^ p * 4 := by omega
      _ ≤ d ^ p * d ^ 8 := Nat.mul_le_mul_left _ (four.trans (Nat.le_self_pow (by decide) d))
      _ = _ := (pow_add _ _ _).symm
  obtain ⟨U, sparse, hit⟩ := ready d large (A.image (near G)) B short long readers
  refine ⟨U, ?_, ?_⟩
  · intro T ht
    exact (near_loss G low U T).trans
      (Nat.mul_le_mul_left _ (sparse (near G T) (mem_image_of_mem _ ht)))
  · intro S conn away
    refine hit_pack G low good sep maximal conn ?_
    intro T ht sub
    obtain ⟨x, hx⟩ := hit T ht
    exact disjoint_left.mp away (sub (mem_inter.mp hx).1) (mem_inter.mp hx).2

end
end TotalColoring.Round
