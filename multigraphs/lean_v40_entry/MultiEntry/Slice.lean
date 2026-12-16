import MultiCopies.Legal

/-! A set of vertices in one slice induces exactly its original
names. Each additional edge joins distinct slices. -/

namespace MultiTotal.Entry

open Finset Layers Factor TotalColoring.Split
open scoped Classical

variable {V E F K : Type} (G : Graph V E) (H : Graph (K × V) F)
    (cross : ∀ f, (H.a f).1 ≠ (H.b f).1) (A : Finset ((K × E) ⊕ F))

include cross

theorem part_slice (k : K) (S : Finset V) :
    Factor.part (graph G H) A (S.map (put k)) =
      (Factor.part G (edgeSlice A k) S).map (edge F k) := by
  ext e
  rcases e with ⟨j,e⟩ | f
  · simp only [Factor.part,mem_filter,inSet,graph_a_inl,graph_b_inl,
      mem_map_put,mem_map_edge,mem_edgeSlice]
    by_cases h : j = k <;> simp [h]
  · have same (x : K × V) (hx : x ∈ S.map (put k)) : x.1 = k := by
      obtain ⟨v,_,rfl⟩ := mem_map.mp hx
      rfl
    have out : ¬inSet (graph G H) (S.map (put k)) (.inr f) := by
      rintro ⟨ha,hb⟩
      exact cross f ((same (H.a f) ha).trans (same (H.b f) hb).symm)
    simp [Factor.part,out]

theorem mass_slice (k : K) (S : Finset V) :
    mass (edgeSlice A k) (inSet G S) =
      mass A (inSet (graph G H) (S.map (put k))) := by
  rw [mass_part,mass_part,part_slice G H cross,card_map]

variable [Fintype K] [Fintype E] [Fintype F] [DecidableEq K] [DecidableEq E] [DecidableEq F]

theorem gap_slice {R : Finset V} {n : ℕ} {c : ℝ}
    (bound : ∀ S ⊆ univ ×ˢ R, S.card ≤ n →
      2 * (((graph G H).inside S ∩ A).card:ℝ) ≤ c*S.card) (k : K) :
    ∀ S ⊆ R, S.card ≤ n → 2 * ((G.inside S ∩ edgeSlice A k).card:ℝ) ≤ c*S.card := by
  intro S sub size
  have within : S.map (put k) ⊆ univ ×ˢ R := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    exact mem_product.mpr ⟨mem_univ _,sub hv⟩
  have le := bound _ within (by rwa [card_map])
  rw [card_map] at le
  rw [← mass_card,mass_slice G H cross,mass_card]
  exact le

end MultiTotal.Entry
