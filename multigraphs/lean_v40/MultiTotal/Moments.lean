import MultiTotal.CovarianceLocal
import TotalColoring.ContactMomentsWalk
import TotalColoring.CountInfluence

/-!
# Even moments with local influence on a finite product

This version of Lemma 2.10 uses the recursive constant from the v66
resampling proof. The two steps involving the output relation are charged
separately from the conflict steps. Thus their contribution has exponent
two inside the kth power, independently of the influence length.
-/

namespace MultiTotal.Moments

open Finset TotalColoring.Selection RouteCount Covariance
open scoped Classical
noncomputable section

variable {Q A H Y : Type} [Fintype Q] [DecidableEq Q] [Fintype A]

def environment (adj : Q → Finset Q) (symm : ∀ i j, j ∈ adj i → i ∈ adj j)
    (opened : Q → A → Prop) : Schedule Q A where
  adj := adj
  symm := symm
  opened := opened
  trial _ _ _ := False
  coin _ _ _ := False
  success _ _ _ impossible := impossible.elim
  available _ _ _ := True
  local_rule _ _ _ _ _ _ := Iff.rfl

def Sensitive (y : (Q → A) → Q → Y) (f : (Q → A) → ℝ) (w : Q → ℝ) : Prop :=
  ∀ x x', |f x - f x'| ≤ ∑ q, if y x q ≠ y x' q then w q else 0

def bound (n k : ℕ) (u m r d : ℝ) : ℝ :=
  let j := k * (2 * n + 3)
  Source.budget (fun _ => 1) k *
    (u * ((2 * m + j) * ((2 * (r + 1) + j) ^ 2 * (2 * (d + 1) + j) ^ (2 * n)))) ^ k

omit [Fintype Q] [DecidableEq Q] in
theorem rate_unit (D : Source Q A) (S : Schedule Q A) (q : Q) :
    D.openRate S q ≤ 1 := by
  refine le_trans ?_ (D.total q).le
  exact sum_le_sum fun a _ => by split <;> first | exact le_rfl | exact D.nonneg q a

omit [Fintype Q] in
theorem row_bound (D : Source Q A) (S : Schedule Q A) {p : Q → ℝ}
    (hp : ∀ q, D.openRate S q ≤ p q) (L : Finset Q) (q : Q)
    {d : ℝ} (hd : ∑ t ∈ L, p t ≤ d) :
    ∑ t ∈ insert q L, D.pairRate S t ≤ 2 * (d + 1) := by
  have base : ∑ t ∈ L, D.pairRate S t ≤ 2 * d := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2))
    rw [mul_sum]
    exact sum_le_sum fun t _ => (D.pair_bounds S t).2.trans
      (mul_le_mul_of_nonneg_left (hp t) (by norm_num))
  by_cases h : q ∈ L
  · rw [insert_eq_of_mem h]
    linarith only [base]
  rw [sum_insert h]
  linarith only [base, (D.pair_bounds S q).2, rate_unit D S q]

omit [Fintype A] in
theorem route_change (S : Schedule Q A) {n : ℕ} {h : (Q → A) → Q → H}
    {y : (Q → A) → Q → Y} {f : (Q → A) → ℝ} {w : Q → ℝ}
    {rel : Q → Finset Q} (influence : Influence S.adj S.opened n h)
    (locality : ∀ x x' q, (∀ t ∈ insert q (rel q), h x t = h x' t) → y x q = y x' q)
    (closed : ∀ x x' q, ¬S.opened q (x q) → ¬S.opened q (x' q) → y x q = y x' q)
    (sensitive : Sensitive y f w) (nn : ∀ q, 0 ≤ w q) (i : Q) (z : Copies Q A) :
    |Source.change f i z| ≤ ∑ q, if S.either z q ∧
      ∃ t ∈ insert q (rel q), Link S.adj (S.either z) n t i then w q else 0 := by
  let x := (Source.flipOn {i} z).1
  have same (q) (ne : q ≠ i) : z.1 q = x q := by simp [x, Source.flipOn, ne]
  have cover : S.Covers (S.either z) z.1 x := by
    intro q hq
    rcases hq with old | new
    · exact .inl old
    by_cases ne : q = i
    · subst q
      exact .inr (by simpa [x, Source.flipOn] using new)
    · exact .inl (by rw [same q ne]; exact new)
  refine (sensitive z.1 x).trans (sum_le_sum ?_)
  intro q _
  split
  next changed =>
    have live : S.either z q := by
      by_contra miss
      exact changed (closed _ _ q (fun a => miss (cover q (.inl a)))
        (fun a => miss (cover q (.inr a))))
    have hit : ∃ t ∈ insert q (rel q), Link S.adj (S.either z) n t i := by
      by_contra miss
      apply changed
      apply locality
      intro t ht
      by_contra diff
      exact miss ⟨t, ht, reach_link S.symm cover (influence i _ _ same t diff)⟩
    rw [ite_eq_left ⟨live, hit⟩]
  next =>
    split
    · exact nn q
    · exact le_rfl

theorem path_moments (D : Source Q A) (S : Schedule Q A) {n : ℕ} {h : (Q → A) → Q → H}
    {y : (Q → A) → Q → Y} {f : (Q → A) → ℝ} {w p : Q → ℝ}
    {rel : Q → Finset Q} {u m r d : ℝ}
    (influence : Influence S.adj S.opened n h)
    (locality : ∀ x x' q, (∀ t ∈ insert q (rel q), h x t = h x' t) → y x q = y x' q)
    (closed : ∀ x x' q, ¬S.opened q (x q) → ¬S.opened q (x' q) → y x q = y x' q)
    (sensitive : Sensitive y f w) (hu : 0 ≤ u ∧ u ≤ 1) (hw : ∀ q, 0 ≤ w q ∧ w q ≤ u)
    (hp : ∀ q, D.openRate S q ≤ p q)
    (roots : ∑ q, p q * w q ≤ m) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (sym : ∀ q t, t ∈ rel q → q ∈ rel t)
    (outputs : ∀ q, ∑ t ∈ rel q, p t ≤ r)
    (conflicts : ∀ q, ∑ t ∈ S.adj q, p t ≤ d) (k : ℕ) :
    D.law.avg (fun x => |f x - D.law.avg f| ^ (2 * k)) ≤ bound n k u m r d := by
  let mask : Row Q := fun q => insert q (rel q)
  let row : Row Q := fun q => insert q (S.adj q)
  let L := mask :: (List.replicate n row ++ List.replicate n row ++ [mask])
  let j := k * (2 * n + 3)
  have size : k * (L.length + 1) ≤ j := by
    apply Nat.mul_le_mul_left
    simp only [L, List.length_cons, List.length_append, List.length_replicate, List.length_nil]
    omega
  have rev (q t) : t ∈ mask q ↔ q ∈ mask t := by
    simp only [mask, mem_insert]
    exact or_congr eq_comm ⟨sym q t, sym t q⟩
  have first (q) : ∑ t ∈ mask q, D.pairRate S t ≤ 2 * (r + 1) :=
    row_bound D S hp _ q (outputs q)
  have middle (q) : ∑ t ∈ row q, D.pairRate S t ≤ 2 * (d + 1) :=
    row_bound D S hp _ q (conflicts q)
  have back : Pays D S j [mask] ((2 * (r + 1) + j) * 1) :=
    .cons (by positivity) first .nil
  have pay : Pays D S j L ((2 * (r + 1) + j) ^ 2 * (2 * (d + 1) + j) ^ (2 * n)) := by
    unfold L
    rw [← List.replicate_add, ← two_mul n,
      show (2 * (r + 1) + j) ^ 2 * (2 * (d + 1) + j) ^ (2 * n) =
        (2 * (r + 1) + j) * ((2 * (d + 1) + j) ^ (2 * n) *
        ((2 * (r + 1) + j) * 1)) by ring]
    exact .cons (by positivity) first (back.prepend row (by positivity) middle (2 * n))
  have root : ∑ q, w q * D.pairRate S q ≤ 2 * m := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left roots (by norm_num : (0 : ℝ) ≤ 2))
    rw [mul_sum]
    apply sum_le_sum
    intro q _
    have hq := (D.pair_bounds S q).2.trans
      (mul_le_mul_of_nonneg_left (hp q) (by norm_num : (0 : ℝ) ≤ 2))
    exact (mul_le_mul_of_nonneg_left hq (hw q).1).trans_eq (by ring)
  have hm := (sum_nonneg fun q _ => mul_nonneg (hw q).1 (D.pair_bounds S q).1).trans root
  have est (z : Copies Q A) :
      ∑ i, Source.change f i z ^ 2 ≤ u * starts (S.either z) L w :=
    influence_sq S.adj mask mask (S.either z) n w (fun i => Source.change f i z)
      S.symm rev (fun q => (hw q).1) (fun q => (hw q).2)
      (fun i => route_change S influence locality closed sensitive (fun q => (hw q).1) i z)
  exact pay.resampling_bound f w (fun q => (hw q).1) (fun q => (hw q).2.trans hu.2)
    hm hu.1 root est k size

end
end MultiTotal.Moments
