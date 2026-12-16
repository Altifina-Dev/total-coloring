import MultiContacts.Pick
import MultiReplacement.Ready

/-! Separate the load estimates for a chosen part from the
proof that the only retained incidences there are original. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host MultiTotal.Group
open scoped Classical
noncomputable section

variable {V E I U F : Type} [Fintype E] {G : Graph V E} {P : Parts I V}
    {d p : ℕ} {θ η : ℝ} {small : I → Prop}
    (M : Graph U F) (D : Finset F) (v : V ↪ U)

theorem part_limit (geo : G.SmallBounds P small d θ η) (size : 2*θ*d ≤ (p:ℝ)/200)
    (i : I) (sm : small i) (raw : ∀ x ∈ P.part i,
      (M.star D (v x)).card ≤ (G.star (G.keptEdges P) x).card) :
    (incidences M D ((P.part i).map v):ℝ) ≤ η*d^2 ∧
    ∀ x ∈ (P.part i).map v, ((M.star D x).card:ℝ) ≤ p/200 := by
  constructor
  · rw [incidences,sum_map,Nat.cast_sum]
    exact (sum_le_sum (fun x hx => Nat.cast_le.mpr (raw x hx))).trans (geo.mass i sm)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact (Nat.cast_le.mpr (raw x hx)).trans ((geo.cap i sm x hx).trans size)

variable [Fintype F] [DecidableEq V] [DecidableEq F]

theorem branch (geo : G.SmallBounds P small d θ η) (size : 2*θ*d ≤ (p:ℝ)/200)
    (i : I) (sm : small i)
    (raw : ∀ x ∈ P.part i ∪ P.part (P.opposite i),
      (M.star D (v x)).card ≤ (G.star (G.keptEdges P) x).card)
    (ordinary : P.opposite i = i → M.inside ((P.part i).map v) ∩ D = ∅)
    (paired : P.opposite i ≠ i → ((((P.part i).card:ℤ)-(P.part (P.opposite i)).card).natAbs:ℝ) ≤ 2*η*d ∧
      100 * |signedLate p (incidences M D ((P.part i).map v)) (incidences M D ((P.part (P.opposite i)).map v)) (((P.part i).card:ℤ)-(P.part (P.opposite i)).card)| ≤ p) :
    Replacement.Branch M D ((P.part i ∪ P.part (P.opposite i)).map v) p d η := by
  obtain ⟨le,cap⟩ := part_limit M D v geo size i sm
    (fun x hx => raw x (mem_union_left _ hx))
  by_cases fixed : P.opposite i = i
  · rw [fixed,union_idempotent]
    refine .ordinary (Eq.trans ?_ (ordinary fixed)) ?_ cap
    · ext e
      simp only [mem_inter]
    linarith only [le,Nat.cast_nonneg (α := ℝ) (incidences M D ((P.part i).map v))]
  obtain ⟨more,other⟩ := part_limit M D v geo size _ (geo.paired i sm)
    (fun x hx => raw x (mem_union_right _ hx))
  obtain ⟨gap,signed⟩ := paired fixed
  refine .paired _ _ _ (map_union _ _) ((disjoint_map _).mpr (P.disjoint _ _ (Ne.symm fixed)))
    ?_ gap ?_ signed
  · rw [Nat.cast_add]
    linarith only [le,more]
  · intro y hy
    rw [map_union,mem_union] at hy
    exact hy.elim (cap y) (other y)

end
end MultiTotal.Contacts
