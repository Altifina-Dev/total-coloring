import MultiRestriction.Data
import MultiMain.Tally

/-! Counting misses by endpoints. Multiplicities are retained on
the old graph. For a virtual or private pair the two endpoints
are counted in the color in which it was used. -/

namespace MultiTotal.Restriction

open Finset Division Division.Frame Layers TotalColoring.Split Iteration Projection
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V] {t : ℕ}

def hits (G : Graph V E) (M : Fin t → Finset E) (Y : Finset V) :=
  ∑ c, ∑ x ∈ Y, ((G.star (M c) x).card:ℝ)

def pairHits (D : Fin t → Finset (V × V)) (Y : Finset V) :=
  ∑ c, ∑ x ∈ Y, ((pairStar (D c) x).card:ℝ)

theorem covered (G : Graph V E) (M : Fin t → Finset E)
    (D F : Fin t → Finset (V × V)) (Y : Finset V) :
    misses G M D F Y = t*(Y.card:ℝ) - hits G M Y - pairHits D Y - pairHits F Y := by
  simp only [misses,hits,pairHits,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
    card_univ,Fintype.card_fin]

theorem pair_inc (D : Finset (V × V)) (Y : Finset V)
    (ne : ∀ x y, (x,y) ∈ D → x ≠ y) :
    (∑ x ∈ Y, (pairStar D x).card) =
      ∑ e ∈ D, ((if e.1 ∈ Y then 1 else 0) + (if e.2 ∈ Y then 1 else 0)) := by
  have row (x : V) :
      (pairStar D x).card = ∑ e ∈ D, if e.1 = x ∨ e.2 = x then 1 else 0 := by
    rw [← sum_filter]
    simp [pairStar]
  simp_rw [row]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  have split (x : V) : (if e.1 = x ∨ e.2 = x then 1 else 0 : ℕ) =
      (if e.1 = x then 1 else 0) + (if e.2 = x then 1 else 0) := by
    by_cases h : e.1 = x
    · have h' : e.2 ≠ x := fun f => ne _ _ he (h.trans f.symm)
      simp [h,h']
    · simp [h]
  simp_rw [split]
  rw [sum_add_distrib,sum_ite_eq,sum_ite_eq]

theorem pair_cancel (D : Fin t → Finset (V × V)) (Y Z : Finset V)
    (ne : ∀ c x y, (x,y) ∈ D c → x ≠ y)
    (cross : ∀ c x y, (x,y) ∈ D c → (x ∈ Y ↔ y ∈ Z) ∧ (x ∈ Z ↔ y ∈ Y)) :
    pairHits D Y = pairHits D Z := by
  refine sum_congr rfl fun c _ => ?_
  rw [← Nat.cast_sum,← Nat.cast_sum,pair_inc _ _ (ne c),pair_inc _ _ (ne c)]
  apply congrArg Nat.cast
  refine sum_congr rfl fun e he => ?_
  obtain ⟨l,r⟩ := cross c e.1 e.2 he
  simp only [l,r,add_comm]

omit [DecidableEq V] in
theorem hit_split [DecidableEq E] (G : Graph V E) (M : Fin t → Finset E)
    (Y : Finset V) (B : Finset E) :
    hits G M Y = hits G (fun c => M c \ B) Y + hits G (fun c => M c ∩ B) Y := by
  unfold hits
  rw [← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_add]
  exact congrArg Nat.cast (Stage.hits_split G Y (M c) B)

omit [DecidableEq V] in
theorem hit_cancel (G : Graph V E) (M : Fin t → Finset E) (Y Z : Finset V)
    (cross : ∀ c, ∀ e ∈ M c, (G.a e ∈ Y ↔ G.b e ∈ Z) ∧ (G.a e ∈ Z ↔ G.b e ∈ Y)) :
    hits G M Y = hits G M Z := by
  refine sum_congr rfl fun c _ => ?_
  rw [← Nat.cast_sum,← Nat.cast_sum]
  exact congrArg Nat.cast (Stage.hits_opposite G Y Z (M c) (cross c))

end
end MultiTotal.Restriction
