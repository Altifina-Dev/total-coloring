import MultiHolder.Trials
import MultiSelected.Minimum

/-! A common entry bound and a common degree threshold for every
possible choice of the minimum number of rounds. -/

namespace MultiTotal.Holder

open Finset TotalColoring.Selection TotalColoring.Flow
open scoped Classical
noncomputable section

def ShortPrices (d : ℕ) (z θ ν cap : ℝ) (m : ℕ) : Prop :=
  MenuData.exactThreshold (z^2) ((z^2)^2) (Graph.gain z) m ≤ d ∧
  ∀ {P Z C : Type} [Fintype P] [DecidableEq P]
    [DecidableEq Z] [Fintype C] [DecidableEq C] (W : VacancyData P Z C (m+1)),
    W.degree = d → W.epsilon = (z^2)^2 → W.gamma = Graph.gain z →
    ∃ L δ E m H : ℝ, W.TailNumbers cap θ ν (100*z) L δ E m H

variable {z θ ν cap : ℝ}

theorem finite_prices {P : ℕ → ℝ → ℕ → Prop} (n : ℕ)
    (p : ∀ i, ∃ b : ℝ, 0 < b ∧ ∀ x : ℝ, 0 < x → x ≤ b →
      ∃ D : ℕ, ∀ d ≥ D, P i x d) :
    ∃ b : ℝ, 0 < b ∧ ∀ x : ℝ, 0 < x → x ≤ b →
      ∃ D : ℕ, ∀ d ≥ D, ∀ i ≤ n, P i x d := by
  induction n with
  | zero =>
    obtain ⟨b,bp,good⟩ := p 0
    refine ⟨b,bp,?_⟩
    intro x xp xs
    obtain ⟨D,big⟩ := good x xp xs
    refine ⟨D,?_⟩
    intro d hd i hi
    obtain rfl : i = 0 := by omega
    exact big d hd
  | succ n ih =>
    obtain ⟨a,ap,f⟩ := ih
    obtain ⟨b,bp,g⟩ := p (n+1)
    refine ⟨min a b,by positivity,?_⟩
    intro x xp xs
    obtain ⟨A,u⟩ := f x xp (le_min_iff.mp xs).1
    obtain ⟨B,v⟩ := g x xp (le_min_iff.mp xs).2
    refine ⟨max A B,?_⟩
    intro d hd i hi
    by_cases h : i = n + 1
    · subst i
      exact v d (by omega)
    exact u d (by omega) i (by omega)

structure PaperPrices (d : ℕ) (z θ ν cap : ℝ) : Prop extends Prices d z θ ν cap where
  all : ∀ m ≤ MenuData.stepsAfterFirst ((z^2)^2) (Graph.gain z), ShortPrices d z θ ν cap m

theorem paper_prices (h : TailBase z θ ν) :
    ∃ b : ℝ, 0 < b ∧ ∀ cap : ℝ, 0 < cap → cap ≤ b →
      ∃ D : ℕ, ∀ d ≥ D, PaperPrices d z θ ν cap := by
  have each (i : ℕ) : ∃ b : ℝ, 0 < b ∧ ∀ x : ℝ, 0 < x → x ≤ b →
      ∃ D : ℕ, ∀ d ≥ D, ShortPrices d z θ ν x i := by
    obtain ⟨b,bp,f⟩ := h.entries (i+1)
    refine ⟨b,bp,?_⟩
    intro x xp xs
    obtain ⟨D,big⟩ := f x xp xs
    refine ⟨max D (MenuData.exactThreshold (z^2) ((z^2)^2) (Graph.gain z) i),?_⟩
    intro d hd
    refine ⟨(max_le_iff.mp hd).2,?_⟩
    intro P Z C _ _ _ _ _ W degree eps gamma
    exact big d (max_le_iff.mp hd).1 W degree eps (by rw [gamma]; unfold Graph.gain; norm_num)
  obtain ⟨a,ap,f⟩ := prices h
  obtain ⟨b,bp,g⟩ := finite_prices (P := fun i x d => ShortPrices d z θ ν x i)
    (MenuData.stepsAfterFirst ((z^2)^2) (Graph.gain z)) each
  refine ⟨min a b,by positivity,?_⟩
  intro x xp xs
  obtain ⟨A,u⟩ := f x xp (le_min_iff.mp xs).1
  obtain ⟨B,v⟩ := g x xp (le_min_iff.mp xs).2
  exact ⟨max A B,fun d hd => ⟨u d (max_le_iff.mp hd).1,v d (max_le_iff.mp hd).2⟩⟩

end
end MultiTotal.Holder
