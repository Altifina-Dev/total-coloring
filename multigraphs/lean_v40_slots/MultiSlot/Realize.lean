import MultiSlot.Row
import MultiSlot.OrdinaryParity
import MultiSlot.Paired

/-! Express both constructions with a common type of rows. A paired
row has one class per vertex and prescribed color multiplicities. -/

namespace MultiTotal.Owners

open Finset
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype C] [DecidableEq C] {S : Finset V} {F : Finset C}
    {d g : ℕ} (H : SimpleGraph V)

theorem ordinary_row (gg : 7 ≤ g) (h : C → ℕ)
    (p : Ordinary.Plan H S (Ordinary.columns S.card h) F d) :
    ∃ r : Row H S F d g, ∀ f, r.assigned f →
      (∀ x ∈ S, ∀ y ∈ S, H.Adj x y → f x ≠ f y) ∧
      (∀ c, (S.filter fun x => f x = c).card ≤ 2) ∧
      (Ordinary.columns S.card (fun c => h c + (S.filter fun x => f x = c).card)).card ≤
        S.card := by
  have cap (c) : (univ.filter fun i => p.slots i = c).card ≤ 3*g := by
    refine le_trans (card_le_one.mpr ?_) (by omega)
    intro x hx y hy
    exact p.slots.injective ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  refine ⟨⟨_,p.U,p.slots,.inl rfl,p.inside,p.apart,p.cover,p.small,p.independent,p.avoid,cap⟩,?_⟩
  rintro f ⟨σ,placed⟩
  exact ⟨p.proper σ f placed,p.vertices σ f placed,p.parity σ f placed h rfl⟩

private theorem slot_names (L : C → ℕ) {m : ℕ} (size : ∑ c, L c = m) :
    ∃ name : Fin m → C, ∀ c, (univ.filter fun i => name i = c).card = L c := by
  let e : Fin m ≃ Σ c, Fin (L c) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_sigma]; simpa using size.symm)
  refine ⟨fun i => (e i).1,fun c => ?_⟩
  symm
  conv => lhs; rw [← Fintype.card_fin (L c),← card_univ]
  apply card_bij (fun i _ => e.symm ⟨c,i⟩)
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _,by simp only [e.apply_symm_apply]⟩
  · intro _ _ _ _ eq
    exact eq_of_heq (Sigma.mk.inj (e.symm.injective eq)).2
  · intro i hi
    have eq : (e i).1 = c := (mem_filter.mp hi).2
    subst c
    exact ⟨(e i).2,mem_univ _,e.symm_apply_apply _⟩

theorem paired_row {L U : C → ℕ} (p : Slots.SidePlan d g S.card F L U) :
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

end
end MultiTotal.Owners
