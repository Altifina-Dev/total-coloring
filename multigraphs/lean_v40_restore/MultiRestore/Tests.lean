import MultiRestore.Load
import MultiRestore.Request

/-! A family of tests to impose before rounding. Its order and
incidence bounds are independent of the number of copies. -/

namespace MultiTotal.Restore

open Finset Stage TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V]

variable (G : Graph V E) (R : Finset V) (T : Finset (Request V E)) {D : Finset E}

def tests (d : ℕ) := T.biUnion fun J => pieces R (J.weight G) d

variable {d n : ℕ}

theorem tests_sets (dp : 0 < d) (B : Finset V) (h : B ∈ tests G R T d) :
    B ⊆ R ∧ B.card ≤ d := by
  obtain ⟨J,_,hit⟩ := mem_biUnion.mp h
  exact ⟨fun x hx => (pieces_mem R (J.weight G) dp _ hit x hx).1,
    pieces_size R (J.weight G) dp _ hit⟩

theorem tests_load (dp : 0 < d) (deg : ∀ x, (G.star D x).card ≤ d)
    (names : ∀ J ∈ T, J.names ⊆ D)
    (load : ∀ x, (T.filter fun J => x ∈ J.Y).card ≤ n) (x : V) :
    ((tests G R T d).filter fun B => x ∈ B).card ≤ n*(d+1)*d := by
  apply family_load T (fun J => pieces R (J.weight G) d) (fun J => touch G D J.Y) x
  · intro J hj B hb hx
    exact J.hit G (names J hj) x (pieces_mem R (J.weight G) dp B hb x hx).2
  · exact fun J _ => pieces_load R (J.weight G) dp x
  · refine le_trans (le_of_eq (congrArg Finset.card ?_))
      (touch_count deg T Request.Y (n := n) (fun y => ?_) x)
    · ext J
      simp only [mem_filter]
    · refine le_trans (le_of_eq (congrArg Finset.card ?_)) (load y)
      ext J
      simp only [mem_filter]

def upper (m : V → ℕ) (H : Finset (Finset V)) (r e : ℝ) :=
  ∀ B ∈ H, (∑ x ∈ B, (m x:ℝ)) ≤ r*B.card+e

variable [Fintype V] {m : V → ℕ} {S : V → Finset E} {r e b y : ℝ}

theorem tests_mean (dp : 0 < d) (deg : ∀ x, (G.star D x).card ≤ d)
    (inc : ∀ x, ∀ f ∈ S x, G.Inc x f) (off : ∀ x, x ∉ R → m x = 0)
    (rn : 0 ≤ r) (en : 0 ≤ e) (bp : 0 < b) (miss : upper m (tests G R T d) r e)
    (J : Request V E) (hj : J ∈ T) (sub : J.names ⊆ D)
    (vol : (J.volume G : ℝ) ≤ y) (cap : ∀ x ∈ R, J.weight G x ≤ n) :
    expected S m b (J.event G) ≤ (r*y+(y/d+n)*e)/b := by
  apply (J.expectation G inc m bp).trans
  refine div_le_div_of_nonneg_right ?_ bp.le
  have pay := pieces_total R (J.weight G) dp (fun x _ => J.weight_le G sub deg x) cap en
    (fun B hb => miss B (mem_biUnion.mpr ⟨J,hj,hb⟩)) off
  have bound := (Nat.cast_le (α := ℝ) |>.mpr (J.total G R)).trans vol
  exact pay.trans (add_le_add (mul_le_mul_of_nonneg_left bound rn)
    (mul_le_mul_of_nonneg_right (add_le_add
      (div_le_div_of_nonneg_right bound (Nat.cast_nonneg _)) le_rfl) en))

end
end MultiTotal.Restore
