import MultiOwner.Counts
import MultiOwner.Geometry

/-! Lemma 12.1 in the extraction. Supply the incidence estimate of
Theorem 5.6(2) in the form obtained by multiplying by the positive
degree, and the exterior exclusions of part (1). The slot list is
the list already chosen at this part in Section 12. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection Owners
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ z a ν g θ : ℝ} (X : G.Extraction D n N J α z a β γ)
    (c : Cutoffs N n)

local notation "Z" => X.later.absorb (X.later.tests c)
local notation "P" => X.later.hostParts (X.later.tests c) X.bound X.positive X.first

theorem small_mass (concl : X.Conclusions c θ) (reg : ∀ x, G.deg x = D)
    (cost : 3*rate N n ≤ z) (i : ↥X.A ⊕ X.later.idx) (sm : X.smallPart c i) :
    (Group.incidences G (G.keptEdges (P)) ((P).part i) : ℝ) ≤ z*D^2 := by
  rw [Group.incidences,Nat.cast_sum]
  exact ((X.small_bounds c concl reg).mass i sm).trans
    (mul_le_mul_of_nonneg_right cost (sq_nonneg _))

private theorem incidence {h b t : ℝ} (pos : 0 < D)
    (per : h*D ≤ b + z*D^2) (mass : b ≤ t*D^2) :
    h ≤ (t+z)*D := by
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr pos)
  linarith only [per,mass]

variable [Fintype C] [DecidableEq C] {Y : Type} [Fintype Y] [DecidableEq Y]

set_option maxHeartbeats 3200000 in
theorem lemma_12_1 (concl : X.Conclusions c θ) (reg : ∀ x, G.deg x = D)
    (h : Limits a g z c.lam c.ρ ν) (cost : 3*rate N n ≤ z)
    (large : 80 ≤ c.lam/8*D)
    (A : (G.spanning (G.keptEdges (P))).Painting C) (f : ↥((Z).exterior G D) → C)
    (exclude : X.Exclusions c ν f)
    (i : ↥X.A ⊕ X.later.idx) (target : (P).part i ∈ (Z).targets G D X.A)
    (per : ∀ u, (A.coverage ((P).part i) u : ℝ)*D ≤
      (Group.incidences G (G.keptEdges (P)) ((P).part i) : ℝ) + z*D^2)
    (U : Y → Finset V) (slots : Y → C)
    (count : ClassCount ((P).part i).card (Fintype.card Y) D)
    (inside : ∀ x, U x ⊆ (P).part i) (small : ∀ x, (U x).card ≤ 2)
    (apart : Pairwise fun i j => Disjoint (U i) (U j))
    (cap : ∀ u, ((univ.filter fun y => slots y = u).card : ℝ) ≤ 3*g)
    (chosen : X.smallPart c i → Stage.Visible G (P) D i →
      ∀ y, ((((P).part i).filter fun v => slots y ∈ forbidden G A f v).card : ℝ) ≤ D/100) :
    Restricted (allowed U (forbidden G A f) slots) D g z c.lam := by
  have high : 3*rate N n ≤ 100*z := by linarith only [cost,h.root]
  have scale : 2*c.θ ≤ a := by linarith only [c.spread,h.close,h.width,h.positive]
  obtain ⟨degree,mass,cases⟩ := X.owner_geometry c concl reg high scale i target
  have size : 0.48*D ≤ (Fintype.card Y : ℝ) := by
    rcases cases with ⟨near,_⟩ | ⟨low,le,_⟩
    · exact (count.tight near (by linarith only [h.root,h.spread]) c.width).2
    · exact count.small low le
  refine Owners.lemma_12_1 G A f ((P).part i) U slots h X.positive large size inside small apart
    cap (X.all_exterior c high) degree mass ?_
  rcases cases with ⟨near,tight⟩ | ⟨_,_,sm⟩
  · have tested : ∀ j, i = .inr j → (Z).tested j := by
      rintro j rfl
      exact X.target_test c j target
    refine .inl ⟨(count.tight near (by linarith only [h.root,h.spread]) c.width).1,?_,
      X.tight_contact c f exclude i tested tight⟩
    intro u
    exact (incidence X.positive (per u) mass).trans_eq (by ring)
  by_cases vis : Stage.Visible G (P) D i
  · exact .inr (.inr (chosen sm vis))
  refine .inr (.inl ⟨?_,X.little_contact c high f exclude i sm vis⟩)
  intro u
  exact (incidence X.positive (per u) (X.small_mass c concl reg cost i sm)).trans_eq (by ring)

end
end MultiTotal.Graph.Extraction
