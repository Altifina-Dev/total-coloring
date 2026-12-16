import MultiFixedColor.Pair
import MultiSlot.Realize
import MultiInc.SignedFlip

/-! Make one set of choices per paired core, and read the counts
in the opposite order at its other part. -/

namespace MultiTotal.FixedColor

open Finset TotalColoring.Host Stage
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype I] [Fintype C] {G : Graph V E}
    (P : Parts I V) (A : G.Painting C) (target : I → Prop) (F : I → Finset C)
    {d g : ℕ} {t : ℝ}

def planAt (i : I) (d g : ℕ) (t : ℝ) (L R U W : C → ℕ) :=
  PairedPlan d g (P.part i).card (P.part (P.opposite i)).card t
    (A.offset (P.part i) (P.part (P.opposite i)) (difference P i))
    (F i) (F (P.opposite i)) L R U W

omit [Fintype I] in
theorem flip_plan (i : I) {L R U W : C → ℕ} (p : planAt P A F (P.opposite i) d g t L R U W) :
    planAt P A F i d g t R L W U := by
  unfold planAt at p ⊢
  rw [P.inv] at p
  refine ⟨p.right,p.left,fun c => (p.apart c).symm,?_⟩
  intro c
  have bal := p.balance c
  unfold Graph.Painting.offset difference at bal ⊢
  rw [P.inv] at bal
  omega

theorem consistent (closed : ∀ i, target i → target (P.opposite i))
    (give : ∀ i, target i → P.opposite i ≠ i → ∃ L R U W, planAt P A F i d g t L R U W) :
    ∃ B T : I → C → ℕ, ∀ i, target i → P.opposite i ≠ i →
      planAt P A F i d g t (B i) (B (P.opposite i)) (T i) (T (P.opposite i)) := by
  choose! L R U W h using give
  let e := Fintype.equivFin I
  let side (a b : I → C → ℕ) (i : I) :=
    if e i < e (P.opposite i) then a i else b (P.opposite i)
  refine ⟨side L R,side U W,?_⟩
  intro i hi pair
  have ne : e i ≠ e (P.opposite i) := fun eq => pair (e.injective eq.symm)
  rcases ne.lt_or_gt with lt|gt
  · simp only [side,P.inv i,ite_eq_left lt,ite_eq_right lt.not_gt]
    exact h i hi pair
  · simp only [side,P.inv i,ite_eq_left gt,ite_eq_right gt.not_gt]
    exact flip_plan P A F i (h _ (closed i hi) (by rw [P.inv]; exact pair.symm))

section Rows

open Owners
open private slot_names from MultiSlot.Realize

theorem paired_row {S : Finset V} {F : Finset C} [DecidableEq C] (H : SimpleGraph V) {L U : C → ℕ} (p : SidePlan d g S.card t F L U) :
    ∃ r : Row H S F d g, ∀ f, r.assigned f →
      ∀ c, (S.filter fun x => f x = c).card = L c := by
  obtain ⟨name,count⟩ := slot_names L p.vertex
  let v : Fin S.card ≃ ↥S := (equivFinOfCardEq (rfl : S.card = S.card)).symm
  let boxes (i) : Finset V := {(v i).val}
  have sub (i) : boxes i ⊆ S := singleton_subset_iff.mpr (v i).property
  have apart : Pairwise fun i j => Disjoint (boxes i) (boxes j) :=
    fun _ _ ne => disjoint_singleton.mpr (fun eq => ne (v.injective (Subtype.ext eq)))
  have cover (x) (hx : x ∈ S) : ∃ i, x ∈ boxes i :=
    ⟨v.symm ⟨x,hx⟩,by simp [boxes]⟩
  have ind (i) : ∀ x ∈ boxes i, ∀ y ∈ boxes i, ¬H.Adj x y := by
    intro x hx y hy
    rw [mem_singleton.mp hx,mem_singleton.mp hy]
    exact H.loopless.irrefl _
  have avoid (i) : name i ∉ F := by
    intro bad
    have pos := card_pos.mpr (show (univ.filter fun j => name j = name i).Nonempty from
      ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
    rw [count,p.avoid _ bad] at pos
    omega
  refine ⟨⟨S.card,boxes,name,.inr rfl,sub,apart,cover,fun _ => by simp [boxes],
    ind,avoid,fun c => (count c).trans_le (p.vcap c)⟩,?_⟩
  rintro f ⟨σ,placed⟩ c
  have eq (i) : f (v i).val = name (σ i) := placed i _ (mem_singleton_self _)
  rw [← count]
  symm
  apply card_bij (fun i _ => (v (σ.symm i)).val)
  · intro i hi
    refine mem_filter.mpr ⟨(v _).property,?_⟩
    rw [eq,σ.apply_symm_apply]
    exact (mem_filter.mp hi).2
  · exact fun _ _ _ _ same => σ.symm.injective (v.injective (Subtype.ext same))
  · intro x hx
    obtain ⟨mem,hc⟩ := mem_filter.mp hx
    obtain ⟨i,hi⟩ := v.surjective ⟨x,mem⟩
    refine ⟨σ i,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [← eq,hi]
      exact hc
    · rw [σ.symm_apply_apply,hi]

end Rows
end
end MultiTotal.FixedColor
