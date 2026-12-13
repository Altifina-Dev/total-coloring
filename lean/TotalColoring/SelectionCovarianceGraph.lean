import TotalColoring.SelectionCovarianceReach

/-!
# Vacancy covariance from endpoint and colour incidence

The row at a vertex in a fixed colour contains every path of that
colour ending there. The conflict relation may only use a shared end
or two nearby ends in one colour. An entry from another colour must
therefore use a shared end. These hypotheses give the inverse-degree
bound for the product of the two marginal vacancies.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P A V C : Type*}

/-- V may include private leaves. Give them empty neighbourhoods. -/
structure Incidence (P V C : Type*) where
  ends : P → Finset V
  pair : ∀ p, (ends p).card ≤ 2
  colour : P → C
  closed : V → Finset V

namespace Incidence

variable (I : Incidence P V C)

/-- Conflicts can involve shared ends across colours, or nearby ends
in a single colour. -/
def respects (S : Schedule P A) : Prop :=
  ∀ p q, q ∈ S.adj p →
    (∃ x ∈ I.ends p, x ∈ I.ends q) ∨
    (I.colour q = I.colour p ∧ ∃ x ∈ I.ends p, ∃ y ∈ I.closed x, y ∈ I.ends q)

variable [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]

def incident (x : V) := univ.filter (fun p => x ∈ I.ends p)

def family (c : C) := univ.filter (fun p => I.colour p = c)

def row (x : V) (c : C) := I.incident x ∩ I.family c

def nearby (x : V) (c : C) :=
  (I.family c).filter (fun p => ∃ y ∈ I.closed x, y ∈ I.ends p)

theorem incident_mass [Fintype C] (w : P → ℝ) (hw : ∀ p, 0 ≤ w p)
    {u : ℝ} (hrow : ∀ x c, ∑ p ∈ I.row x c, w p ≤ u) (x : V) :
    ∑ p ∈ I.incident x, w p ≤ Fintype.card C * u := by
  refine row_cover _ (univ : Finset C) (I.row x) w hw ?_ (fun c _ => hrow x c)
  intro p hp
  exact ⟨I.colour p, mem_univ _, mem_inter.mpr ⟨hp, by simp [family]⟩⟩

theorem nearby_mass (w : P → ℝ) (hw : ∀ p, 0 ≤ w p)
    {u : ℝ} (hrow : ∀ x c, ∑ p ∈ I.row x c, w p ≤ u) (x : V) (c : C) :
    ∑ p ∈ I.nearby x c, w p ≤ (I.closed x).card * u := by
  refine row_cover _ _ (fun y => I.row y c) w hw ?_ (fun y _ => hrow y c)
  intro p hp
  obtain ⟨hc, y, hy, hend⟩ := mem_filter.mp hp
  exact ⟨y, hy, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hend⟩, hc⟩⟩

theorem cross_mass (S : Schedule P A) (hs : I.respects S)
    (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) {u : ℝ} (hu : 0 ≤ u)
    (hrow : ∀ x c, ∑ p ∈ I.row x c, w p ≤ u) (c : C) (p : P) (hp : p ∉ I.family c) :
    ∑ q ∈ S.adj p ∩ I.family c, w q ≤ 2 * u := by
  have hc : I.colour p ≠ c := fun h => hp (mem_filter.mpr ⟨mem_univ _, h⟩)
  have he : ((I.ends p).card : ℝ) ≤ 2 := by exact_mod_cast I.pair p
  refine le_trans (row_cover _ (I.ends p) (fun x => I.row x c) w hw ?_
    (fun x _ => hrow x c)) (mul_le_mul_of_nonneg_right he hu)
  intro q hq
  obtain ⟨hadj, hcol⟩ := mem_inter.mp hq
  rcases hs p q hadj with ⟨x, hx, hend⟩ | ⟨heq, _⟩
  · exact ⟨x, hx, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hend⟩, hcol⟩⟩
  · exact False.elim (hc (heq.symm.trans (mem_filter.mp hcol).2))

theorem conflict_mass [Fintype C] (S : Schedule P A) (hs : I.respects S)
    (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) {u Δ : ℝ} (hu : 0 ≤ u)
    (hrow : ∀ x c, ∑ p ∈ I.row x c, w p ≤ u) (hΔ : 2 ≤ Δ)
    (hr : (Fintype.card C : ℝ) ≤ Δ) (hclosed : ∀ x, ((I.closed x).card : ℝ) ≤ Δ + 1)
    (p : P) : ∑ q ∈ S.adj p, w q ≤ 5 * Δ * u := by
  let R (x : V) := I.incident x ∪ I.nearby x (I.colour p)
  have hΔ₀ : 0 ≤ Δ := by linarith only [hΔ]
  have hR (x : V) : ∑ q ∈ R x, w q ≤ (Δ + (Δ + 1)) * u := by
    have h₁ := (I.incident_mass w hw hrow x).trans (mul_le_mul_of_nonneg_right hr hu)
    have h₂ := (I.nearby_mass w hw hrow x (I.colour p)).trans
      (mul_le_mul_of_nonneg_right (hclosed x) hu)
    have h₃ : 0 ≤ ∑ q ∈ I.incident x ∩ I.nearby x (I.colour p), w q :=
      sum_nonneg fun q _ => hw q
    unfold R
    linarith only [h₁, h₂, h₃, sum_union_inter (s₁ := I.incident x)
      (s₂ := I.nearby x (I.colour p)) (f := w)]
  have he : ((I.ends p).card : ℝ) ≤ 2 := by exact_mod_cast I.pair p
  refine le_trans (row_cover _ (I.ends p) R w hw ?_ (fun x _ => hR x)) ?_
  · intro q hq
    rcases hs p q hq with ⟨x, hx, hend⟩ | ⟨hcol, x, hx, y, hy, hend⟩
    · exact ⟨x, hx, mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hend⟩)⟩
    · exact ⟨x, hx, mem_union_right _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hcol⟩, y, hy, hend⟩)⟩
  · refine le_trans (mul_le_mul_of_nonneg_right he (by positivity)) ?_
    linarith only [mul_le_mul_of_nonneg_right hΔ hu]

/-- For the two vacancy events at one vertex, the dependence is at most
a constant divided by Δ. The constant depends only on the row bound Λ
and the number n of rounds. -/
theorem vacancy_product_error [Fintype C] [Fintype A]
    (D : Source P A) (S : Schedule P A) (hs : I.respects S)
    (rate : P → ℝ) (hrate : ∀ p, D.openRate S p ≤ rate p) {Λ Δ : ℝ}
    (hΛ : 0 ≤ Λ) (hΔ : 2 ≤ Δ) (hr : (Fintype.card C : ℝ) ≤ Δ)
    (hclosed : ∀ x, ((I.closed x).card : ℝ) ≤ Δ + 1)
    (hrow : ∀ x c, ∑ p ∈ I.row x c, rate p ≤ Λ / Δ)
    (n : ℕ) (x : V) (c : C) :
    |D.law.prob (fun z => S.vacant n (I.incident x) z ∧ S.vacant n (I.nearby x c) z) -
      D.law.prob (S.vacant n (I.incident x)) * D.law.prob (S.vacant n (I.nearby x c))| ≤
      (2 * Λ + 8 * Λ ^ 2 * (4 * n + 2 + 10 * Λ) ^ (4 * n)) / Δ := by
  let w (p : P) := 2 * rate p
  have hw (p : P) : 2 * D.openRate S p ≤ w p :=
    mul_le_mul_of_nonneg_left (hrate p) (by norm_num)
  have hw₀ := D.weight_nonneg S w hw
  have hΔ₀ : 0 < Δ := by linarith only [hΔ]
  have hu : 0 ≤ 2 * Λ / Δ := by positivity
  have hrow' (y : V) (a : C) : ∑ p ∈ I.row y a, w p ≤ 2 * Λ / Δ := by
    unfold w
    rw [← mul_sum, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hrow y a) (by norm_num)
  have load (p : P) : ∑ q ∈ S.adj p, w q ≤ 10 * Λ := by
    refine le_trans (I.conflict_mass S hs w hw₀ hu hrow' hΔ hr hclosed p) (le_of_eq ?_)
    field_simp
    ring
  have hroot : ∑ p ∈ I.incident x, w p ≤ 2 * Λ := by
    refine le_trans (I.incident_mass w hw₀ hrow' x)
      (le_trans (mul_le_mul_of_nonneg_right hr hu) (le_of_eq ?_))
    field_simp
  have hsub : I.nearby x c ⊆ I.family c := fun _ h => (mem_filter.mp h).1
  have hc : 0 ≤ 2 * (2 * Λ / Δ) := by positivity
  let K := (1 + ((4 * n + 1 : ℕ) : ℝ) + 10 * Λ) ^ (4 * n)
  have hK : 0 ≤ K := by unfold K; positivity
  refine le_trans (D.colour_covariance S w hw _ _ _ hsub (by positivity) hc load
    (I.cross_mass S hs w hw₀ hu hrow' c) n) ?_
  calc
    _ ≤ 2 * Λ / Δ + (2 * Λ) * (2 * (2 * Λ / Δ)) * K :=
      add_le_add (hrow' x c) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hroot hc) hK)
    _ = _ := by
      unfold K
      push_cast
      ring

end Incidence

end

end TotalColoring.Selection
