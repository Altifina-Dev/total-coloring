import MultiSide.Local
import MultiAttach.Supply

/-! The two sides of the paired construction are the images of the
two summands. Keeping these images also keeps the orientation of all
internal edges not incident with the extra vertex. -/

namespace MultiTotal.Side

open Finset MultiTotal.Group
open MultiTotal.Attach (representative addZero base_of_filled)
open scoped Classical
noncomputable section

variable (C D : Type) [Fintype C] [Fintype D]

def leftSide : Finset (Option (C ⊕ D)) :=
  univ.map (Function.Embedding.inl.trans (representative (C ⊕ D)))

def rightSide : Finset (Option (C ⊕ D)) :=
  univ.map (Function.Embedding.inr.trans (representative (C ⊕ D)))

omit [Fintype D] in
@[simp] theorem left_card : (leftSide C D).card = Fintype.card C := by
  rw [leftSide,card_map,card_univ]

omit [Fintype C] in
@[simp] theorem right_card : (rightSide C D).card = Fintype.card D := by
  rw [rightSide,card_map,card_univ]

private theorem apply_rep {T : Type} (x : T) : representative T x = some x := rfl

omit [Fintype D] in
@[simp] theorem mem_left (x : C ⊕ D) : some x ∈ leftSide C D ↔ x.isLeft := by
  cases x <;> simp [leftSide,apply_rep]

omit [Fintype C] in
@[simp] theorem mem_right (x : C ⊕ D) : some x ∈ rightSide C D ↔ x.isRight := by
  cases x <;> simp [rightSide,apply_rep]

theorem rep_iff (x : Option (C ⊕ D)) :
    (x ∈ leftSide C D ∨ x ∈ rightSide C D) ↔ x ∈ univ.map (representative (C ⊕ D)) := by
  rcases x with _ | (x | x)
  · simp [leftSide,rightSide,apply_rep]
  · simp [apply_rep]
  · simp [apply_rep]

variable {C D} {E : Type}

theorem spoke_data (H : Graph (Option (C ⊕ D)) E)
    (oriented : ∀ e x y, H.a e = some x → H.b e = some y → x.isLeft ∧ y.isRight) :
    Graph.SpokeData H ∅ (leftSide C D) (rightSide C D) none := by
  let : DecidableEq (Option (C ⊕ D)) := fun a b => Classical.propDecidable (a = b)
  refine ⟨?_,?_,fun e _ => notMem_empty e,?_,?_⟩
  · apply disjoint_left.mpr
    rintro (_ | (x | x))
    · simp [leftSide,apply_rep]
    · simp
    · simp
  · rw [mem_union,rep_iff]
    simp [apply_rep]
  · intro e _
    have ne := H.ne e
    simp only [mem_union,rep_iff]
    cases ha : H.a e with
    | some a => exact Or.inl (mem_map.mpr ⟨a,mem_univ _,rfl⟩)
    | none =>
      cases hb : H.b e with
      | some b => exact Or.inr (mem_map.mpr ⟨b,mem_univ _,rfl⟩)
      | none => exact (ne (ha.trans hb.symm)).elim
  · intro e _ no _
    cases ha : H.a e with
    | none => exact (no (.inl ha)).elim
    | some a =>
      cases hb : H.b e with
      | none => exact (no (.inr hb)).elim
      | some b =>
        have ok := oriented e a b ha hb
        exact .inl ⟨(mem_left C D a).mpr ok.1,(mem_right C D b).mpr ok.2⟩

variable {θ : ℝ} {p bA bB cut : ℕ} {s : ℤ}

theorem paired_available {w : C → ℕ} {u : D → ℕ} (h : Group.Paired p bA bB s θ w u)
    (low : ∀ i, (w i:ℝ) ≤ p/100) (low' : ∀ i, (u i:ℝ) ≤ p/100)
    (enough : (p:ℝ)/50 ≤ cut)
    (bigA : 1000 ≤ Fintype.card C) (bigB : 1000 ≤ Fintype.card D)
    (size : 100 * count (bA+bB) p s.natAbs ≤ p)
    (left : 999 * count (bA+bB) p s.natAbs ≤ 1000*Fintype.card C ∧
      Fintype.card C ≤ count (bA+bB) p s.natAbs)
    (right : 999 * count (bA+bB) p s.natAbs ≤ 1000*Fintype.card D ∧
      Fintype.card D ≤ count (bA+bB) p s.natAbs)
    (diff : (Fintype.card C:ℤ) - Fintype.card D = s) :
    ∃ (E : Type) (_ : Fintype E) (H : Graph (Option (C ⊕ D)) E),
      Paired H p cut (addZero (Sum.elim w u)) θ s (leftSide C D) (rightSide C D) none := by
  let : DecidableEq (Option (C ⊕ D)) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨z,τ,zA,zB,τA,τB,a,g,a',g',E,inst,H,budget,sides,_,bins,_,bins',filled,orient,cross⟩ := h
  have cap : ∀ i, ((Sum.elim w u i : ℕ):ℝ) ≤ p/100 := by
    rintro (i|i)
    · exact low i
    · exact low' i
  have base := base_of_filled filled budget cap enough
  refine ⟨E,inst,H,Attach.Model.paired base sides bins bins' bigA bigB size left right cross,
    spoke_data H orient,?_,rfl,?_,?_,?_⟩
  · ext v
    rw [mem_insert,mem_union,rep_iff]
    have eq := congrArg (fun T => v ∈ T) base.group
    rw [mem_insert] at eq
    rw [← eq]
  · rwa [left_card,right_card]
  · refine ⟨bA+bB,τ,by rw [filled.center]; exact budget,?_⟩
    refine (sum_congr (s₂ := univ.map (representative (C ⊕ D))) ?_ (fun _ _ => rfl)).trans ?_
    · ext v
      rw [mem_union,rep_iff]
    rw [sum_map,← base.total]
    exact sum_congr rfl fun i _ => by
      have := base.reps i
      omega
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp ((rep_iff C D x).mp (mem_union.mp hx))
    exact base.low i

end
end MultiTotal.Side
