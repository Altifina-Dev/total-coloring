import MultiTotal.CovarianceTuples
import MultiTotal.CovarianceLocal
import MultiTotal.CovarianceAverage

/-!
# Covariance under local influence for finite product laws

For the version of Lemma 2.9 with finite coordinate alphabets, exchange
two independent runs outside the open neighborhood of the first observed
family. The histories there are unchanged. In the absence of an open walk
joining the two families, histories on the second family agree with those
of the independent copy. The resulting bound has coefficient one.
-/

namespace MultiTotal.Covariance

open Finset TotalColoring.Selection
open scoped Classical
noncomputable section

variable {Q A H : Type} [Fintype Q] [DecidableEq Q] [Fintype A]

private theorem unit_mul {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ a * b ∧ a * b ≤ 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩

theorem joined_covariance (D : Source Q A) (S : Schedule Q A) {n : ℕ}
    {h : (Q → A) → Q → H} {U V : Finset Q} {f g : (Q → A) → ℝ}
    (influence : Influence S.adj S.opened n h)
    (fr : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (gr : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf : Observes h U f) (hg : Observes h V g) :
    |covariance D.law f g| ≤ D.copies.prob (S.joined (2 * n) U V) := by
  rw [coupled D S n U f g]
  exact avg_close D.copies _ _ _ (fun _ => unit_mul (fr _) (gr _))
    (fun _ => unit_mul (fr _) (gr _)) (exchange_value S influence hf hg)

/-- The exchange and opening estimates only use adjacency and the opening
sets. The other fields of the v66 schedule have no effect here. -/
private def environment (adj : Q → Finset Q) (symm : ∀ i j, j ∈ adj i → i ∈ adj j)
    (opened : Q → A → Prop) : Schedule Q A where
  adj := adj
  symm := symm
  opened := opened
  trial _ _ _ := False
  coin _ _ _ := False
  success _ _ _ impossible := impossible.elim
  available _ _ _ := True
  local_rule _ _ _ _ _ _ := Iff.rfl

variable (D : Source Q A) (adj : Q → Finset Q) (opened : Q → A → Prop)
  (p : Q → ℝ) (n : ℕ) (h : (Q → A) → Q → H) (U V : Finset Q)
  (f g : (Q → A) → ℝ)
  (symm : ∀ i j, j ∈ adj i → i ∈ adj j)
  (hp : ∀ q, (∑ a, if opened q a then D.atom q a else 0) ≤ p q)
  (influence : Influence adj opened n h)
  (fr : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (gr : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
  (hf : Observes h U f) (hg : Observes h V g)

include symm hp influence fr gr hf hg

/-- A stronger coefficient for finite product distributions. The sum includes
all conflict walks up to length 2n and counts each distinct object once. -/
theorem path_covariance_one :
    |covariance D.law f g| ≤ pathSum adj U V (2 * n) p := by
  let S := environment adj symm opened
  exact (joined_covariance D S influence fr gr hf hg).trans
    (joined_le D S U V (2 * n) p hp)

/-- The coefficient and right hand side in Lemma 2.9 of v40. -/
theorem path_covariance :
    |covariance D.law f g| ≤ ((n : ℝ) + 1) * pathSum adj U V (2 * n) p := by
  have b := path_covariance_one D adj opened p n h U V f g symm hp influence fr gr hf hg
  exact b.trans (le_mul_of_one_le_left ((abs_nonneg _).trans b)
    (le_add_of_nonneg_left (Nat.cast_nonneg _)))

end
end MultiTotal.Covariance
