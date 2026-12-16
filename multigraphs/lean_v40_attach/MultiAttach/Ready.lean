import MultiAttach.Supply

/-! Local data can be chosen independently, before the simultaneous
assignment. The weight used here counts the original edge names. -/

namespace MultiTotal.Attach

open Finset MultiTotal.Group
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    {p : ℕ} {θ : ℝ} {S A B : Finset V}

def sumAt {C : Type} (S : Finset V) (f : V → C) (i : C) :=
  ∑ x ∈ S.filter (fun v => f v = i), G.deg x

def Ready (S : Finset V) (p : ℕ) (θ : ℝ) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (f : V → C),
    (∀ e, G.a e ∈ S → G.b e ∈ S → f (G.a e) ≠ f (G.b e)) ∧
    Available p (G.boundary S).card θ (sumAt G S f)

omit [Fintype V] in
theorem sumAt_eq {C : Type} [DecidableEq C] (S : Finset V) (f : V → C) :
    sumAt G S f = weight G univ S f := by
  funext i
  unfold sumAt weight loadAt
  refine sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp only [mem_filter]

omit [Fintype V] in
theorem sumAt_some {C : Type} (S : Finset V) (f : V → C) :
    sumAt G S (fun x => some (f x)) = addZero (sumAt G S f) := by
  funext i
  cases i with
  | none => simp [sumAt,addZero]
  | some i =>
    change _ = sumAt G S f i
    unfold sumAt
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter,Option.some.injEq]

omit [Fintype V] in
theorem no_internal (empty : G.inside S = ∅) (e : E)
    (a : G.a e ∈ S) (b : G.b e ∈ S) : False := by
  have he : e ∈ G.inside S := mem_filter.mpr ⟨mem_univ _,a,b⟩
  rw [empty] at he
  exact notMem_empty e he

omit [Fintype V] in
theorem ordinary_cut (empty : G.inside S = ∅) :
    incidences G univ S = (G.boundary S).card := by
  simpa only [incidences,Graph.deg,empty,card_empty,mul_zero,zero_add] using G.sum_inside S

omit [Fintype V] in
theorem ready_one (empty : G.inside S = ∅)
    (small : 50*incidences G univ S < p) : Ready G S p θ := by
  refine ⟨Unit,inferInstance,fun _ => (),fun e a b => (no_internal G empty e a b).elim,
    point_available θ _ ?_⟩
  have eq : sumAt G S (fun _ => ()) () = incidences G univ S := by
    simp [sumAt,incidences,Graph.deg]
  rw [eq]
  have lt : 50 * (incidences G univ S:ℝ) < p := by exact_mod_cast small
  linarith only [lt]

theorem ready_ordinary (empty : G.inside S = ∅) (even : Even p) (pos : 0 < θ)
    (tiny : θ ≤ 1/100) (size : 100 * count (incidences G univ S) p 0 ≤ p)
    (cap : ∀ v ∈ S, (G.deg v:ℝ) ≤ p/200) :
    Ready G S p θ := by
  by_cases small : 50*incidences G univ S < p
  · exact ready_one G empty small
  have big := count_lower (incidences G univ S) p 0
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨f,ok⟩ := ordinary_classes G univ (S := S) pp le_rfl cap
  refine ⟨_,inferInstance,fun v => some (f v),fun e a b => (no_internal G empty e a b).elim,?_⟩
  rw [sumAt_some,sumAt_eq]
  have h := ordinary _ (weight_total G univ S f) ok.1 even size pos tiny
  refine ordinary_available h ok.1 ?_ (by rw [Fintype.card_fin]; exact big)
    (by rwa [Fintype.card_fin])
  rw [← ordinary_cut G empty]
  have le : (p:ℝ) ≤ 50 * (incidences G univ S:ℝ) := by exact_mod_cast le_of_not_gt small
  linarith only [le]

end
end MultiTotal.Attach
