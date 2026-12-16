import MultiTotalNext.RoundStageErase

/-!
# Named edges at a stage transition

C is the set remaining after all directed erasures. The exchange deletes
a matching K of further names and inserts the fresh virtual graph X.
The remaining deficits q will be filled between copies. Keeping X as a
separate summand allows the original names to be tracked at the next stage.
-/

namespace MultiTotal.Stage

open Finset TotalColoring.Split TotalColoring.Restore
open scoped Classical
noncomputable section

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F] [DecidableEq E]
    {G : Graph V E} {C K : Finset E} {X : Graph V F} {Q : V → Finset E}
    {q : V → ℕ} {d t : ℕ}

structure Exchange (G : Graph V E) (C : Finset E) (Q : V → Finset E)
    (K : Finset E) (X : Graph V F) (q : V → ℕ) : Prop where
  sub : K ⊆ C
  matching : G.Matching K
  simple : X.mu ≤ 1
  fresh : ∀ e, (G.spanning C).bundle (X.a e) (X.b e) = ∅
  balance : ∀ x, X.deg x + q x = (incoming G Q x \ Q x).card + (G.star K x).card

/-- At every vertex the unreciprocated incoming choices account for the
deficit before exchanging virtual edges. -/
def erasedSet (R : Finset E) (Q : V → Finset E) := R \ univ.biUnion Q

structure Erasure (G : Graph V E) (R D : Finset E) (m : V → ℕ) (d : ℕ)
    (Q : V → Finset E) : Prop where
  eligible : ∀ x, Q x ⊆ G.star (R ∩ D) x
  size : ∀ x, (Q x).card = m x
  bound : ∀ x, ((incoming G Q x).card : ℝ) ≤ 2 * err d

theorem Erasure.degrees {R D : Finset E} {m : V → ℕ}
    (a : Erasure G R D m d Q) (reg : ∀ x, (G.star R x).card = t + m x) (x : V) :
    (G.star (erasedSet R Q) x).card + (incoming G Q x \ Q x).card = t :=
  erased reg (fun y => (a.eligible y).trans (filter_subset_filter _ inter_subset_left))
    a.size x

abbrev repaired (G : Graph V E) (C K : Finset E) (X : Graph V F) :=
  (G.spanning (C \ K)).overlay X

abbrev successor (G : Graph V E) (C K : Finset E) (X : Graph V F) (q : V → ℕ)
    (d : ℕ) [NeZero d] :=
  (repaired G C K X).restored (d := d) q

namespace Exchange

variable (b : Exchange G C Q K X q)

include b

theorem degree (reg : ∀ x, (G.star C x).card + (incoming G Q x \ Q x).card = t)
    (x : V) : (repaired G C K X).deg x + q x = t := by
  rw [repaired, Graph.overlay_deg, Graph.spanning_deg, add_assoc, b.balance]
  have sub := Factor.star_sub G b.sub x
  have eq := reg x
  omega

theorem mu (hm : G.mu ≤ 2) : (repaired G C K X).mu ≤ 2 := by
  apply Graph.overlay_mu _ _ ((G.spanning_mu _).trans hm) (b.simple.trans (by decide))
  intro e
  apply eq_empty_of_forall_notMem
  intro u hu
  let v : ↥C := ⟨u.val, (mem_sdiff.mp u.property).1⟩
  have hv : v ∈ (G.spanning C).bundle (X.a e) (X.b e) :=
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
  rw [b.fresh e] at hv
  exact notMem_empty v hv

theorem cost (dp : 0 < d) (bound : ∀ x, ((incoming G Q x).card : ℝ) ≤ 2 * err d)
    (x : V) : (X.deg x : ℝ) + q x ≤ 3 * err d := by
  have hit := (Nat.cast_le (α := ℝ)).mpr (card_le_card
    (show incoming G Q x \ Q x ⊆ incoming G Q x from sdiff_subset))
  have one : ((G.star K x).card : ℝ) ≤ 1 := by exact_mod_cast b.matching x
  have unit : 1 ≤ err d := by simpa [err] using err_mono dp
  rw [← Nat.cast_add, b.balance, Nat.cast_add]
  linarith only [hit, one, unit, bound x]

theorem edits {R D : Finset E} {m : V → ℕ}
    (a : Erasure G R D m d Q) (eq : C = erasedSet R Q)
    (reg : ∀ x, (G.star R x).card = t + m x)
    (miss : ∀ x, (m x : ℝ) ≤ 18 * err d) (dp : 4 ≤ d) (x : V) :
    ((G.star (R \ (C \ K)) x).card : ℝ) + X.deg x + q x ≤ 23 * err d := by
  have sub : C \ K ⊆ R := (sdiff_subset.trans (by rw [eq]; exact sdiff_subset))
  have tot := Factor.star_sub G sub x
  have after := b.degree (t := t) (by rw [eq]; exact a.degrees reg) x
  rw [repaired, Graph.overlay_deg, Graph.spanning_deg] at after
  rw [reg] at tot
  have change : (G.star (R \ (C \ K)) x).card = m x + (X.deg x + q x) := by omega
  have unit : 2 ≤ err d := by
    have high : (4 : ℝ) ≤ d := by exact_mod_cast dp
    calc
      _ ≤ Real.sqrt d := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
      _ ≤ err d := by
        rw [Real.sqrt_eq_rpow, err]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        norm_num
  have hit := (Nat.cast_le (α := ℝ)).mpr (card_le_card
    (show incoming G Q x \ Q x ⊆ incoming G Q x from sdiff_subset))
  have one : ((G.star K x).card : ℝ) ≤ 1 := by exact_mod_cast b.matching x
  have bal := congrArg (Nat.cast (R := ℝ)) (b.balance x)
  rw [change, Nat.cast_add, Nat.cast_add]
  simp only [Nat.cast_add] at bal
  linarith only [hit, one, a.bound x, unit, miss x, bal]

theorem regular [NeZero d] (td : t ≤ d)
    (reg : ∀ x, (G.star C x).card + (incoming G Q x \ Q x).card = t)
    (hm : G.mu ≤ 2) :
    (∀ v, (successor G C K X q d).deg v = t) ∧ (successor G C K X q d).mu ≤ 2 := by
  have low (x) : q x ≤ d := (Nat.le_add_left _ _).trans ((b.degree reg x).le.trans td)
  exact ⟨fun v => ((repaired G C K X).restored_degree q low v.1 v.2).trans (b.degree reg _),
    (repaired G C K X).restored_mu q (b.mu hm) (by decide)⟩

end Exchange
end
end MultiTotal.Stage
