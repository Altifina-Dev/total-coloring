import MultiFixedColor.Bounds
import MultiFixedColor.Colors
import MultiFixedColor.Scale

/-! Exclusions for exposed small parts at the multiplicity threshold. -/

namespace MultiTotal.FixedColor

open Finset Owners
open scoped Classical
noncomputable section

variable {V E C : Type} (G : Graph V E) [DecidableRel G.underlying.Adj]
    {R : Finset E} [Fintype C] (A : (G.spanning R).Painting C) {O : Finset V}
    (f : ↥O → C)

variable [DecidableEq C] {t : ℝ}

theorem many (full : ∀ y ∈ O, ∀ e, G.Inc y e → e ∈ R)
    {d : ℕ} {S : Finset V} {b : ℝ} (hd : 0 < d) (tp : 0 < t)
    (mass : (Group.incidences G R S : ℝ) ≤ b*d^2) :
    ((univ.filter fun i => t*d <
      ((S.filter fun x => i ∈ forbidden G A f x).card : ℝ)).card : ℝ) ≤ cost b t*d := by
  let n (i : C) := (S.filter fun x => i ∈ forbidden G A f x).card
  let bad := univ.filter fun i => t*d < n i
  have top : (∑ i, (n i : ℝ)) ≤ 2 * (Group.incidences G R S : ℝ) := by
    unfold n
    rw [← Nat.cast_sum,forbidden_sum]
    exact_mod_cast forbidden_total G A f full S
  have paid : (bad.card : ℝ) * (t*d) ≤ 2 * (Group.incidences G R S : ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ top
    exact (sum_le_sum (s := bad) (g := fun i => (n i : ℝ))
      (fun i hi => (mem_filter.mp hi).2.le)).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _))
  change (bad.card:ℝ) ≤ _
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < t*d by positivity)
  have eq : cost b t*d*(t*d) = 2*b*d^2 := by
    unfold cost
    field_simp
  rw [eq]
  linarith only [paid,mass]

end
end MultiTotal.FixedColor

namespace MultiTotal.Graph.Extraction

open Finset Selection Stage TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {d n N J μ j r p k : ℕ} {α q : ℕ → ℝ} {β γ w a b η z θ₁ θ₂ κ δ ν t ε : ℝ}
    (X : G.Extraction d n N J α w a β γ) (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first
local notation "C" => Fin r ⊕ Fin p

open Owners Slots

local notation "η₀" => 3*Selection.rate N n

variable {A : (G.spanning (G.keptEdges (X.later.hostParts (X.later.tests c)
    X.bound X.positive X.first))).Painting (Fin r ⊕ Fin p)}
    {f : ↥((X.later.absorb (X.later.tests c)).exterior G d) → Fin r ⊕ Fin p}

variable (concl : X.FixedConclusions c t ε) (reg : ∀ x, G.deg x = d)
    (sc : FixedColor.RowScale d p a w t c.lam c.ρ ν c.θ θ₂ (3*Selection.rate N n))
    (late : X.FixedColors c p r t θ₂ ν q A f)

def fixedExcluded (t : ℝ) (A : (G.spanning (G.keptEdges (P))).Painting (C)) (f : ↥((Z).exterior G d) → C)
    (i : ↥X.A ⊕ X.later.idx) : Finset (C) :=
  if X.smallPart c i ∧ Contacts.Visible G (P) t d i then
    univ.filter fun l => t*d <
      ((((P).part i).filter fun x => l ∈ forbidden G A f x).card:ℝ)
  else ∅

theorem fixed_excluded_visible (i : ↥X.A ⊕ X.later.idx) (h : (X.fixedExcluded c t A f i).Nonempty) :
    X.smallPart c i ∧ Contacts.Visible G (P) t d i := by
  by_contra no
  simp [fixedExcluded,no] at h

theorem fixed_excluded_good (i : ↥X.A ⊕ X.later.idx) (sm : X.smallPart c i) (vis : Contacts.Visible G (P) t d i)
    (l : C) (good : l ∉ X.fixedExcluded c t A f i) :
    ((((P).part i).filter fun x => l ∈ forbidden G A f x).card:ℝ) ≤ t*d := by
  by_contra! many
  apply good
  rw [fixedExcluded,ite_eq_left ⟨sm,vis⟩]
  exact mem_filter.mpr ⟨mem_univ _,many⟩

include concl reg sc in
theorem fixed_excluded_size (i : ↥X.A ⊕ X.later.idx) :
    ((X.fixedExcluded c t A f i).card:ℝ) ≤ FixedColor.cost (η₀) t*d := by
  unfold fixedExcluded
  split
  · rename_i h
    apply FixedColor.many G A f (X.all_exterior c sc.density) X.positive sc.limits.tp
    rw [Group.incidences,Nat.cast_sum]
    exact (X.fixed_small_bounds c concl.2.1 le_rfl reg).mass i h.1
  · rw [card_empty,Nat.cast_zero]
    exact mul_nonneg (sc.en.trans sc.paid) (Nat.cast_nonneg _)


include concl in
theorem fixed_slot_size (i : ↥X.A ⊕ X.later.idx) (ht : X.targetPart c i) :
    7*t*d ≤ (((P).part i).card:ℝ) ∧ (((P).part i).card:ℝ) ≤ 1.06*d := by
  refine ⟨?_,X.trade_target_size c (T) concl.1 concl.2.1 _ ht⟩
  have le := X.fixed_size c concl i
  linarith only [le,Nat.cast_nonneg (α := ℝ) ((P).part i).card]

include concl in
theorem fixed_small_upper (i : ↥X.A ⊕ X.later.idx) (sm : X.smallPart c i) :
    (((P).part i).card:ℝ) ≤ (1-c.ρ/2)*d := by
  rcases i with s | j
  · exact False.elim sm
  exact ((concl.2.1 j).2.2.2.2.2.2.2.1 sm.1 sm.2).1

include late in
theorem fixed_slot_incidence (i : ↥X.A ⊕ X.later.idx) (l : C) :
    (A.coverage ((P).part i) l:ℝ)*d ≤
      (Group.incidences G (G.keptEdges (P)) ((P).part i):ℝ) + w*d^2 := by
  have h := mul_le_mul_of_nonneg_right (late.general i l) (Nat.cast_nonneg (α := ℝ) d)
  rw [add_mul,mul_assoc,mul_assoc,← pow_two,← density_eq G (P) X.positive] at h
  exact h

end
end MultiTotal.Graph.Extraction
