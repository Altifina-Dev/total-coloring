import MultiTotal.Simple
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! A family with parallel edges covered directly by v66. Give one copy
of every edge a total coloring, and use disjoint edge palettes on all
other copies. No decision procedure for the edge index is needed. -/

namespace MultiTotal.Graph

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} (G : Graph V E)

/-- Replace each edge by one distinguished edge and n extra copies. -/
def copies (n : ℕ) : Graph V (E × Option (Fin n)) where
  a e := G.a e.1
  b e := G.b e.1
  ne e := G.ne e.1

variable [Fintype V] [Fintype E] (n : ℕ)

omit [Fintype V] in
theorem deg_copies (x : V) : (G.copies n).deg x = G.deg x * (n + 1) := by
  have eq : (G.copies n).star univ x = (G.star univ x) ×ˢ univ := by
    ext e
    simp [Inc, copies]
  simp [deg, eq]

theorem delta_copies : (G.copies n).delta = G.delta * (n + 1) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro x _
    rw [G.deg_copies]
    exact Nat.mul_le_mul_right _ (G.deg_le x)
  · by_cases h : Nonempty V
    · obtain ⟨x, _, eq⟩ := Finset.exists_mem_eq_sup univ (univ_nonempty (α := V)) G.deg
      change G.delta = G.deg x at eq
      rw [eq, ← G.deg_copies]
      exact (G.copies n).deg_le x
    · have : IsEmpty V := not_nonempty_iff.mp h
      simp [delta]

theorem mu_copies_le : (G.copies n).mu ≤ G.mu * (n + 1) := by
  apply Finset.sup_le
  intro x _
  apply Finset.sup_le
  intro y _
  have eq : (G.copies n).bundle x y = G.bundle x y ×ˢ univ := by
    ext e
    simp only [bundle, mem_product, mem_filter, mem_univ, true_and, and_true]
    rfl
  rw [eq, card_product, card_univ, Fintype.card_option, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (G.bundle_le x y)

theorem chi_copies : (G.copies n).chi ≤ G.chi + n * G.index := by
  obtain ⟨u, c, ⟨hu, adj⟩, proper, ok⟩ := G.total_chi
  obtain ⟨f, hf, hr⟩ := G.edges_index
  let C := Fin G.chi ⊕ (Fin n × Fin G.index)
  let code := fun a : C => (Fintype.equivFin C a).val
  have inj : Function.Injective code := fun _ _ h =>
    (Fintype.equivFin C).injective (Fin.ext h)
  have size (a : C) : code a < G.chi + n * G.index := by
    simpa [C] using (Fintype.equivFin C a).isLt
  let U := fun x => (Sum.inl (⟨u x, hu x⟩ : Fin G.chi) : C)
  let paint : E × Option (Fin n) → C
    | (e, none) => .inl ⟨c e, (ok e).1⟩
    | (e, some i) => .inr (i, ⟨f e, hr e⟩)
  apply Total.chi_le
  refine ⟨fun v => code (U v), fun e => code (paint e),
    ⟨fun _ => size _, fun e h => adj e.1 (congrArg Fin.val (Sum.inl.inj (inj h)))⟩, ?_, ?_⟩
  · rintro x ⟨e, i⟩ he ⟨d, j⟩ hd eq
    have a : e ∈ G.star univ x := G.mem_star.mpr ⟨mem_univ _, ((G.copies n).mem_star.mp he).2⟩
    have b : d ∈ G.star univ x := G.mem_star.mpr ⟨mem_univ _, ((G.copies n).mem_star.mp hd).2⟩
    have same := inj eq
    cases i <;> cases j
    · exact Prod.ext (proper x a b (congrArg Fin.val (Sum.inl.inj same))) rfl
    · exact (Sum.inl_ne_inr same).elim
    · exact (Sum.inr_ne_inl same).elim
    · have both := Sum.inr.inj same
      exact Prod.ext (hf x a b (congrArg (fun z => z.2.val) both))
        (congrArg some (congrArg Prod.fst both))
  · rintro ⟨e, i⟩
    refine ⟨size _, fun v hv h => ?_⟩
    cases i with
    | none => exact (ok e).2 v hv (congrArg Fin.val (Sum.inl.inj (inj h)))
    | some _ => exact Sum.inr_ne_inl (inj h)

/-- The absolute threshold is on the degree of the simple graph and
works for every number of copies. At n = 1 this includes doubled
simple graphs whose edge index equals their maximum degree. -/
theorem class_one_copies :
    ∃ D : ℕ, 0 < D ∧ ∀ {V E : Type} [Fintype V] [Fintype E] (H : Graph V E),
      H.mu ≤ 1 → H.index = H.delta → D ≤ H.delta →
        ∀ r : ℕ, (H.copies r).chi ≤ (H.copies r).delta + 2 := by
  obtain ⟨D, pos, ok⟩ := simple_large
  refine ⟨D, pos, ?_⟩
  intro V E _ _ H hm hindex large r
  have ub := H.chi_copies r
  rw [hindex, Nat.mul_comm r] at ub
  have := ok H hm large
  rw [H.delta_copies, Nat.mul_add, Nat.mul_one]
  omega

end
end MultiTotal.Graph
