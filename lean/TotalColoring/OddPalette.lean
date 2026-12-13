import TotalColoring.KempeKeep

/-! Section 5. Halve the palette by switching independently on two-color
components. A vertex missing a color keeps its gap exactly when the
switch at its component agrees with the bit of that color. -/

namespace TotalColoring.EvenHost

open Finset Kempe Oriented.System
open scoped Classical
noncomputable section

variable {V C I : Type} {G : SimpleGraph V} (M : Classes G C)

def single : Prop := ∀ x c d, M.free c x → M.free d x → c = d

def missed [Fintype V] : Finset V := univ.filter fun x => ∃ c, M.free c x

theorem mem_missed [Fintype V] (x : V) : x ∈ missed M ↔ ∃ c, M.free c x := by
  simp [missed]

private def halfClasses (pair : C ≃ I × Bool) : Classes G I where
  edge i x y := M.edge (pair.symm (i, false)) x y
  sub h := M.sub h
  symm h := M.symm h
  unique h k := M.unique h k
  color h k := congrArg Prod.fst (pair.symm.injective (M.color h k))

variable {M} {pair : C ≃ I × Bool} (H : Pairs M ∅ pair)

private theorem half_free (f : H.Signal → Bool) (x : V) (i : I) :
    (halfClasses (H.altered f) pair).free i x ↔
      M.free (pair.symm (i, f (H.signal i x))) x := by
  change M.free ((action pair (H.choice f) x).symm (pair.symm (i, false))) x ↔ _
  simp only [action, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply, Pairs.choice]
  cases f (H.signal i x) <;> rfl

private theorem pure_end (one : single M) {c : C} {x : V} (hc : M.free c x) {i : I}
    (hi : (pair c).1 = i) :
    used M (pair.symm (i, false)) x ↔ ¬used M (pair.symm (i, true)) x := by
  have missing (b : Bool) : M.free (pair.symm (i, b)) x ↔ b = (pair c).2 := by
    constructor
    · intro hb
      have eq := congrArg pair (one x _ _ hb hc)
      rw [Equiv.apply_symm_apply] at eq
      exact congrArg Prod.snd eq
    · intro hb
      rw [hb, ← hi, Prod.mk.eta, Equiv.symm_apply_apply]
      exact hc
  rw [used_iff_not_free, ← free_iff_not_used, missing, missing]
  cases (pair c).2 <;> simp

variable [Fintype V]

private theorem at_most_two (one : single M) (w : ↥(missed M) → C)
    (hw : ∀ x, M.free (w x) x.val) (b : H.Signal) :
    (univ.filter fun x => H.signal (pair (w x)).1 x.val = b).card ≤ 2 := by
  obtain ⟨i, c⟩ := b
  refine le_trans (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn)
    (chains_ends_le M _ _ (H i) c)
  intro x hx
  have eq := (mem_filter.mp hx).2
  have hi : (pair (w x)).1 = i := congrArg Sigma.fst eq
  unfold Pairs.signal at eq
  rw [hi] at eq
  refine mem_filter.mpr ⟨mem_univ _, eq_of_heq (Sigma.mk.inj eq).2, pure_end one (hw x) hi, ?_⟩
  rintro ⟨y, edge⟩
  obtain ⟨S, hs, _⟩ := (H i).inside edge
  exact notMem_empty S hs

theorem halve (M : Classes G C) (one : single M) (pair : C ≃ I × Bool) :
    ∃ (B : Type) (_ : Fintype B) (v : ↥(missed M) → B) (bit : ↥(missed M) → Bool),
      (∀ b, (univ.filter fun x => v x = b).card ≤ 2) ∧
      ∀ f : B → Bool, ∃ N : Classes G I, single N ∧
        ∀ x, x ∈ missed N ↔ ∃ hx : x ∈ missed M, f (v ⟨x, hx⟩) = bit ⟨x, hx⟩ := by
  obtain ⟨H⟩ := exists_pairs M ∅ (by simp) pair
  choose w hw using fun x : ↥(missed M) => (mem_missed M x.val).mp x.property
  let addr (x : ↥(missed M)) := H.signal (pair (w x)).1 x.val
  let B := univ.image addr
  let v (x : ↥(missed M)) : ↥B := ⟨addr x, mem_image_of_mem addr (mem_univ _)⟩
  let bit (x : ↥(missed M)) := (pair (w x)).2
  refine ⟨↥B, inferInstance, v, bit, ?_, ?_⟩
  · intro b
    refine le_trans (card_le_card ?_) (at_most_two H one w hw b.val)
    intro x hx
    let _ : DecidablePred (fun z => v z = b) := fun _ => Classical.propDecidable _
    exact mem_filter.mpr ⟨mem_univ _, congrArg Subtype.val (mem_filter.mp hx).2⟩
  intro f
  let F (b : H.Signal) := if h : b ∈ B then f ⟨b, h⟩ else false
  have agree (x : ↥(missed M)) : F (addr x) = f (v x) := dite_eq_left (v x).property
  refine ⟨halfClasses (H.altered F) pair, ?_, ?_⟩
  · intro x i j hi hj
    have eq := one x _ _ ((half_free H F x i).mp hi) ((half_free H F x j).mp hj)
    exact congrArg Prod.fst (pair.symm.injective eq)
  intro x
  rw [mem_missed]
  constructor
  · rintro ⟨i, hi⟩
    have orig := (half_free H F x i).mp hi
    have hx := (mem_missed M x).mpr ⟨_, orig⟩
    have eq : pair (w ⟨x, hx⟩) = (i, F (H.signal i x)) := by
      rw [one x _ _ (hw ⟨x, hx⟩) orig, Equiv.apply_symm_apply]
    refine ⟨hx, ?_⟩
    rw [← agree]
    simp only [addr, bit, eq]
  · rintro ⟨hx, hb⟩
    let u : ↥(missed M) := ⟨x, hx⟩
    refine ⟨(pair (w u)).1, (half_free H F x _).mpr ?_⟩
    have eq : F (addr u) = (pair (w u)).2 := (agree u).trans hb
    change M.free (pair.symm ((pair (w u)).1, F (addr u))) x
    rw [eq, Prod.mk.eta, Equiv.symm_apply_apply]
    exact hw u

end
end TotalColoring.EvenHost
