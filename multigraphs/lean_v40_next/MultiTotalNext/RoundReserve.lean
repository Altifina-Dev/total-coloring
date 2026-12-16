import MultiTotalNext.RoundTrim
import MultiTotalNext.RoundMany
import TotalColoring.ReserveDegrees
import TotalColoring.ReserveScale
import TotalColoring.RoundStart

/-!
# Lemma 7.5. Reserving one of the regular factors

The input A has even degree t equal to d or d−1. Trim to a multiple
of 2^(j+1), then take a single factor and the union of the rest.
The proof uses the numerical estimates of v66 ReserveScale, ReserveDegrees
and ReserveSplit. The counts below are on sets of named edges.
-/

namespace MultiTotal.Factor

open Finset TotalColoring TotalColoring.Split TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I : Type} [DecidableEq E] (G : Graph V E)
    {A T R H : Finset E} {t d j k h N : ℕ} {β L σ : ℝ}

theorem star_sub (sub : T ⊆ A) (x : V) :
    (G.star (A \ T) x).card + (G.star T x).card = (G.star A x).card := by
  have eq : G.star (A \ T) x = G.star A x \ G.star T x := by
    ext e
    simp only [Graph.mem_star, mem_sdiff]
    grind
  rw [eq]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ sub)

omit [DecidableEq E] in
theorem class_sub [DecidableEq I] (sub : T ⊆ A) (lab : V → E → I) (x : V) (i : I) :
    classCount G lab T x i ≤ classCount G lab A x i ∧
    classCount G lab A x i + (G.star T x).card ≤
      classCount G lab T x i + (G.star A x).card := by
  let p (e : E) := lab x e = i
  have inc : G.star T x ⊆ G.star A x := filter_subset_filter _ sub
  refine ⟨card_le_card (filter_subset_filter p inc), ?_⟩
  have a := card_filter_add_card_filter_not (s := G.star A x) p
  have b := card_filter_add_card_filter_not (s := G.star T x) p
  have c := card_le_card (filter_subset_filter (fun e => ¬ p e) inc)
  change ((G.star A x).filter p).card + _ ≤ ((G.star T x).filter p).card + _
  omega

variable [Fintype E]

def count (A : Finset E) (S : Finset V) : ℝ := (G.inside S ∩ A).card

theorem count_sub (sub : T ⊆ A) (S : Finset V) :
    count G (A \ T) S + count G T S = count G A S := by
  have eq : G.inside S ∩ (A \ T) = (G.inside S ∩ A) \ (G.inside S ∩ T) := by
    ext e
    simp only [mem_sdiff, mem_inter]
    grind
  unfold count
  rw [eq, ← Nat.cast_add, card_sdiff_add_card_eq_card (inter_subset_inter Subset.rfl sub)]

theorem count_cap (A : Finset E) (S : Finset V) {q : ℕ}
    (cap : ∀ x ∈ S, (G.star A x).card ≤ q) :
    2 * count G A S ≤ (q : ℝ) * S.card := by
  let T := G.inside S ∩ A
  have eq : (∑ x ∈ S, (G.star T x).card) = 2 * T.card := by
    rw [G.sum_inc]
    calc
      _ = ∑ _e ∈ T, 2 := by
        refine sum_congr rfl fun e he => ?_
        obtain ⟨_, a, b⟩ := mem_filter.mp (mem_inter.mp he).1
        simp [a, b]
      _ = _ := by simp [mul_comm]
  have hi : 2 * T.card ≤ q * S.card := by
    rw [← eq]
    exact (sum_le_sum (g := fun _ => q) fun x hx =>
      (card_le_card (show G.star T x ⊆ G.star A x from
        filter_subset_filter _ inter_subset_right)).trans (cap x hx)).trans_eq (by simp [mul_comm])
  unfold count
  exact_mod_cast hi

private theorem counts {a b x y e : ℝ} {j : ℕ} (mono : b ≤ a) (loss : a - b ≤ e / 2)
    (sum : y + x = b) (near : |x - b / 2 ^ j| ≤ 43 / 2 * e) :
    |x - (1 / (2 : ℝ) ^ j) * a| ≤ 22 * e ∧
    |y - (1 - 1 / (2 : ℝ) ^ j) * a| ≤ 22 * e := by
  have nn : 0 ≤ (a - b) / 2 ^ j := div_nonneg (sub_nonneg.mpr mono) (by positivity)
  have le : (a - b) / 2 ^ j ≤ a - b :=
    div_le_self (sub_nonneg.mpr mono) (one_le_pow₀ (by norm_num))
  obtain ⟨low, high⟩ := abs_le.mp near
  rw [abs_le, abs_le]
  simp only [div_eq_mul_inv] at nn le low high ⊢
  constructor <;> constructor <;> linarith only [low, high, nn, le, loss, sum, mono]

structure Factors [DecidableEq I] (A R H : Finset E) (lab : V → E → I)
    (d N j k h : ℕ) (β : ℝ) : Prop where
  degrees : Degrees d j k h
  jump : R ⊆ A
  start : H ⊆ A
  sep : Disjoint R H
  regR : ∀ x, (G.star R x).card = k
  regH : ∀ x, (G.star H x).card = h
  trim : ∀ x, (G.star (A \ (R ∪ H)) x).card < 2 * 2 ^ j
  classes : ∀ x i,
    |(classCount G lab R x i : ℝ) - share j * classCount G lab A x i| ≤ 4
  closeR : ∀ S : Finset V, S.card ≤ N →
    |count G R S - share j * count G A S| ≤ 22 * err d * S.card
  closeH : ∀ S : Finset V, S.card ≤ N →
    |count G H S - (1 - share j) * count G A S| ≤ 22 * err d * S.card
  gapR : ∀ S : Finset V, S.card ≤ N → 2 * count G R S ≤ (1 - β / 2) * k * S.card
  gapH : ∀ S : Finset V, S.card ≤ N → 2 * count G H S ≤ (1 - β / 2) * h * S.card

def Initial (A : Finset E) (d N : ℕ) (β : ℝ) :=
  ∀ S : Finset V, S.card ≤ N → 2 * count G A S ≤ ((1 - β) * d + 1) * S.card

theorem inherit_gap (start : Initial G A d N β) (bp : 0 < β) (le : β ≤ 1) (sn : 0 ≤ σ) (sl : σ ≤ 1)
    (kh : k ≤ h) (low : σ * d ≤ (h : ℝ) + 2 * ((2^j:ℕ):ℝ) + 1)
    (bound : 44 * err d + 2 * ((2^j:ℕ):ℝ) + 2 ≤ β / 2 * k)
    (approx : ∀ S : Finset V, S.card ≤ N →
      |count G H S - σ * count G A S| ≤ 22 * err d * S.card) :
    ∀ S : Finset V, S.card ≤ N → 2 * count G H S ≤ (1 - β / 2) * h * S.card := by
  have loss : σ * ((1-β)*d + 1) + 44 * err d ≤ (1-β/2)*h := by
    have budget := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr kh) bp.le
    have cost := mul_le_mul_of_nonneg_right low (sub_nonneg.mpr le)
    have extra := mul_nonneg bp.le (show 0 ≤ 2 * ((2^j:ℕ):ℝ) + 1 by positivity)
    linarith only [budget, cost, extra, bound, sl]
  intro S hs
  have old := mul_le_mul_of_nonneg_left (start S hs) sn
  have upper := (abs_le.mp (approx S hs)).2
  linarith only [old, upper, mul_le_mul_of_nonneg_right loss (Nat.cast_nonneg (α := ℝ) S.card)]

theorem factors (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (j : ℕ) (hj : 2 ≤ j) (β L : ℝ) (bp : 0 < β) (le : β ≤ 1) (lp : 0 < L) :
    ∃ B : ℕ, ∀ d ≥ B, ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Graph V E) (A : Finset E) (lab : V → E → I) {t N : ℕ},
      (∀ x, (G.star A x).card = t) → Even t → t ≤ d → d ≤ t + 1 → (N : ℝ) ≤ L*d →
      Initial G A d N β →
      ∃ (R H : Finset E) (k h : ℕ), Factors G A R H lab d N j k h β := by
  obtain ⟨B, split⟩ := MultiTotal.Factor.division I L lp
  obtain ⟨C, scale'⟩ := Reserve.scale j β bp
  refine ⟨max B C, ?_⟩
  intro d hd V E _ _ _ _ G A lab t N reg even td dt cap start
  obtain ⟨db, dc⟩ := max_le_iff.mp hd
  obtain ⟨k, ke, lo, hi⟩ := TotalColoring.Round.even_floor t j
  obtain ⟨lg, pos, budget, limit⟩ := scale' d dc t k dt lo hi
  obtain ⟨T, sub, rt⟩ := trim G reg even (ke.mul_left _) lo
  obtain ⟨P, inst, F, card, part, cov, _⟩ :=
    Divides.many (split d db) cap j pos ke lg (lo.trans td) G rt lab
  obtain ⟨c⟩ : Nonempty P := Fintype.card_pos_iff.mp (by rw [card]; positivity)
  let R := F c
  have inc : R ⊆ T := fun e he => (cov e).mpr ⟨c, he⟩
  let H := T \ R
  have rr : ∀ x, (G.star R x).card = k := (part c).reg
  have rh (x) : (G.star H x).card = 2 ^ j * k - k := by
    have eq := star_sub G inc x
    rw [rr x, rt x] at eq
    unfold H
    omega
  have extra (x) : (G.star (A \ T) x).card < 2 * 2 ^ j := by
    have h := star_sub G sub x
    rw [rt, reg] at h
    rw [Nat.mul_add] at hi
    omega
  have kd : k ≤ d := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ j)).trans (lo.trans td)
  have both (S : Finset V) (hs : S.card ≤ N) := by
    have sn := Nat.cast_nonneg (α := ℝ) S.card
    have sum := count_sub G sub S
    have mono : count G T S ≤ count G A S := by
      exact Nat.cast_le.mpr (card_le_card (inter_subset_inter Subset.rfl sub))
    have loss : count G A S - count G T S ≤ err d * S.card / 2 := by
      have z := count_cap G (A \ T) S (fun x _ => (extra x).le)
      rw [Nat.cast_mul, Nat.cast_ofNat] at z
      have e := mul_le_mul_of_nonneg_right budget sn
      linarith only [z, e, sum, mul_nonneg (show 0 ≤ err d by unfold err; positivity) sn]
    have near : |count G R S - count G T S / 2 ^ j| ≤ 43 / 2 * (err d * S.card) := by
      refine ((part c).dev S hs).trans ?_
      linarith only [mul_le_mul_of_nonneg_right (err_mono kd) sn]
    exact counts mono loss (count_sub G inc S) near
  have smallR (S : Finset V) (hs : S.card ≤ N) :
      |count G R S - share j * count G A S| ≤ 22 * err d * S.card := by
    simpa only [share, mul_assoc] using (both S hs).1
  have smallH (S : Finset V) (hs : S.card ≤ N) :
      |count G H S - (1 - share j) * count G A S| ≤ 22 * err d * S.card := by
    simpa only [H, share, mul_assoc] using (both S hs).2
  have ds := degrees hj ke td dt lo hi
  obtain ⟨sp, sl⟩ := share_small hj
  refine ⟨R, H, k, _, ds, inc.trans sub, sdiff_subset.trans sub, apart_diff T R,
    rr, rh, ?_, ?_, smallR, smallH, ?_, ?_⟩
  · intro x
    unfold H
    rw [union_sdiff_of_subset inc]
    exact extra x
  · intro x i
    obtain ⟨sm, bound⟩ := class_sub G sub lab x i
    have trimmed : classCount G lab A x i ≤ classCount G lab T x i + 2 * 2 ^ j := by
      rw [reg, rt] at bound
      rw [Nat.mul_add] at hi
      omega
    have lo' : (classCount G lab T x i : ℝ) ≤ classCount G lab A x i := by exact_mod_cast sm
    have hi' : (classCount G lab A x i : ℝ) ≤ classCount G lab T x i + 2 * 2 ^ j :=
      by exact_mod_cast trimmed
    have low := mul_le_mul_of_nonneg_left lo' sp.le
    have upper := mul_le_mul_of_nonneg_left hi' sp.le
    have close := abs_le.mp ((part c).classes x i)
    have mul : share j * (2 * 2 ^ j) = 2 := by unfold share; field_simp
    unfold R
    rw [abs_le]
    simp only [share, div_eq_mul_inv] at low upper close mul ⊢
    constructor <;> linarith only [low, upper, close.1, close.2, mul]
  · have one : (1:ℝ) ≤ ((2^j:ℕ):ℝ) := by
      exact_mod_cast (show 1 ≤ (2:ℕ)^j by exact Nat.one_le_pow _ _ (by decide))
    exact inherit_gap G (σ := share j) start bp le sp.le (by linarith only [sl]) le_rfl
      (by linarith only [ds.low, one]) limit smallR
  · exact inherit_gap G start bp le (show 0 ≤ 1 - share j by linarith only [sl])
      (by linarith only [sp]) ds.kh (by linarith only [ds.restLow]) limit smallH

end
end MultiTotal.Factor
