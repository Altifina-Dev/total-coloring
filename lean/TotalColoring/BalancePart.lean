import TotalColoring.BalanceData

/-! Section 6. A toggle constant across the outer pairs is also
constant across the inner pairs. The ordinary and signed counts
therefore stay within the old intervals at their respective scales. -/

namespace TotalColoring.Kempe

open Finset Oriented.System
open scoped Classical

variable {V C : Type} {G : SimpleGraph V}

/-- Each new entry may use a different pair of old entries. -/
theorem preserve_gap {f g : C → ℕ} (old : ∀ i j, f i ≤ f j + 2)
    (between : ∀ i, ∃ a b, min (f a) (f b) ≤ g i ∧ g i ≤ max (f a) (f b)) :
    ∀ i j, g i ≤ g j + 2 := by
  intro i j
  obtain ⟨a, b, _, high⟩ := between i
  obtain ⟨c, d, low, _⟩ := between j
  have ac := old a c
  have ad := old a d
  have bc := old b c
  have bd := old b d
  omega

private theorem switched_gap {f g : C → ℕ} {a b : C}
    (old : ∀ i j, f i ≤ f j + 2)
    (between : (min (f a) (f b) ≤ g a ∧ g a ≤ max (f a) (f b)) ∧
      (min (f a) (f b) ≤ g b ∧ g b ≤ max (f a) (f b)))
    (fixed : ∀ i, i ≠ a → i ≠ b → g i = f i) :
    ∀ i j, g i ≤ g j + 2 := by
  apply preserve_gap old
  intro i
  by_cases ha : i = a
  · subst i
    exact ⟨a, b, between.1⟩
  by_cases hb : i = b
  · subst i
    exact ⟨a, b, between.2⟩
  exact ⟨i, i, by simp [fixed i ha hb]⟩

namespace Double

variable {fine coarse : Finset (Finset V)} {flip : V → Prop} {A B : Classes G C} {a b : C}
    (D : Double fine coarse flip (used A a) (used A b)) (grp : Grouping fine coarse flip)
    (t : V → Prop) (same : ∀ {x y}, D.outer.R x y → (t x ↔ t y))
    (left : used B a = exchange (used A a) (used A b) t)
    (right : used B b = exchange (used A b) (used A a) t)
    (other : ∀ c, c ≠ a → c ≠ b → used B c = used A c)

include grp same left right

theorem count_between (S : Finset V) (hs : S ∈ fine) :
    (min (count A S a) (count A S b) ≤ count B S a ∧
      count B S a ≤ max (count A S a) (count A S b)) ∧
    (min (count A S a) (count A S b) ≤ count B S b ∧
      count B S b ≤ max (count A S a) (count A S b)) := by
  have h := D.inner.counts grp.parts hs t (fun link => same (D.extends_inner link))
  simp only [count, left, right]
  exact ⟨h.left, h.right⟩

theorem score_between (S : Finset V) (hs : S ∈ coarse) :
    (min (score A flip S a) (score A flip S b) ≤ score B flip S a ∧
      score B flip S a ≤ max (score A flip S a) (score A flip S b)) ∧
    (min (score A flip S a) (score A flip S b) ≤ score B flip S b ∧
      score B flip S b ≤ max (score A flip S a) (score A flip S b)) := by
  have h := D.outer.counts grp.cores hs t same
  simp only [score, left, right, signed_exchange]
  exact ⟨h.left, h.right⟩

include other

theorem balanced (bal : Balanced A fine) : Balanced B fine := by
  intro S hs
  apply switched_gap (bal S hs) (D.count_between grp t same left right S hs)
  intro c ca cb
  simp only [count, other c ca cb]

theorem smooth (h : Smooth A fine coarse flip) : Smooth B fine coarse flip := by
  refine ⟨D.balanced grp t same left right other h.1, ?_⟩
  intro S hs
  apply switched_gap (h.2 S hs) (D.score_between grp t same left right S hs)
  intro c ca cb
  simp only [score, other c ca cb]

end Double
end TotalColoring.Kempe
