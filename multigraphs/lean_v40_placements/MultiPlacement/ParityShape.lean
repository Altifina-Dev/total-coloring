import MultiDivision.OrdinaryModel
import MultiDivision.Combine
import MultiFinal.StructureAttach

/-! The two parity classes forced by the missing colors at the center
survive expansion. Internal edges change the coverage by an even number.
No estimate on the size of the boundary is needed. -/

namespace MultiTotal.FinalStep

open Finset
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype E] [Fintype C] {G : Graph V E} {S : Finset V}
    {p : ℕ} {θ : ℝ} (A : G.Painting (Fin p))
    (m : ℕ) (h : C → ℕ) (e : Fin p ↪ C)

theorem Installed.parity_lower {R : Type} [Fintype R] {w : V} {f : R ↪ V}
    {g : R → ℕ} {b z τ : ℕ} (a : Installed G p θ S w f g b z τ)
    (names : ∀ i, ∃ t, h (e i) = ((G.boundary S).filter fun u => A.color u = i).card + 2*t)
    (cap : ∀ i, h (e i) ≤ m) :
    θ*p/2 ≤ ((Ordinary.columns m h).card : ℝ) := by
  let X := univ.map f
  let r := fun i => (X.filter fun x => ¬ A.hit i x).card
  let c := fun i => (({w} : Finset V).filter fun x => ¬ A.hit i x).card
  have one : ∀ i, c i ≤ 1 := fun _ => (card_filter_le _ _).trans (card_singleton _).le
  have center : (∑ i, c i) + G.deg w = Fintype.card (Fin p) := by
    unfold c
    rw [A.coverage_misses,sum_singleton,Fintype.card_fin,a.degree]
    have := a.budget.half
    omega
  have room : (∑ i, r i) ≤ τ := by
    unfold r X
    rw [A.coverage_misses,Fintype.card_fin,sum_map,← a.total]
    refine sum_le_sum fun i _ => ?_
    have eq := a.reps i
    rw [Odd.slack,sub_eq_iff_eq_add] at eq
    have d : p = g i + G.deg (f i) := by exact_mod_cast eq
    omega
  have slack : MultiTotal.Group.Slack (Fintype.card (Fin p)) b θ (G.deg w) τ := by
    rw [Fintype.card_fin,a.degree]
    exact a.budget
  have pair (i) : ∃ t, h (e i) + r i + c i + 2*t = X.card + 2*m + 1 := by
    have sep : Disjoint {w} X := disjoint_singleton_left.mpr a.distinct
    have missed : (S.filter fun x => ¬ A.hit i x).card = c i + r i := by
      have eq : S = insert w X := a.group
      rw [eq,← singleton_union,filter_union,card_union_of_disjoint
        (sep.mono (filter_subset _ _) (filter_subset _ _))]
    have count : A.coverage S i + (S.filter fun x => ¬ A.hit i x).card = X.card + 1 :=
      (card_filter_add_card_filter_not (s := S) (A.hit i)).trans
        ((congrArg Finset.card a.group).trans (card_insert_of_notMem a.distinct))
    rw [A.coverage_boundary,missed] at count
    obtain ⟨j,hj⟩ := names i
    have le := cap i
    exact ⟨((G.inside S).filter fun u => A.color u = i).card + m - j,by omega⟩
  simpa only [Fintype.card_fin] using
    (Ordinary.both m h e r c slack one center room cap pair).1

theorem Shape.parity_lower (a : Shape G p θ S)
    (names : ∀ i, ∃ t, h (e i) = ((G.boundary S).filter fun u => A.color u = i).card + 2*t)
    (cap : ∀ i, h (e i) ≤ m) :
    θ*p/2 ≤ ((Ordinary.columns m h).card : ℝ) := by
  cases a with
  | ordinary inst => exact inst.parity_lower A m h e names cap
  | paired inst => exact inst.parity_lower A m h e names cap

end
end MultiTotal.FinalStep
