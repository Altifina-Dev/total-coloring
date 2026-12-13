import TotalColoring.Selection
import Mathlib.Data.Finset.Max

/-!
# Deleting medium contacts

In one colour and at one tight part, the deletion rule tests the load
above the small cutoff up to each medium contact. A largest surviving
medium contact controls all the others. Small contacts cancel from
each test, so a change can propagate only through a shared medium part.
-/

namespace TotalColoring.Selection

open Finset
open scoped Classical
noncomputable section

structure ContactData (P V C S : Type) where
  ends : P → Finset V
  pair : ∀ p, (ends p).card ≤ 2
  col : P → C
  weight : S → V → ℝ
  nonneg : ∀ s v, 0 ≤ weight s v
  t : ℝ
  θ : ℝ
  ν : ℝ
  ordered : t ≤ θ
  ν_nonneg : 0 ≤ ν

namespace ContactData

variable {P V C S Ω : Type} (D : ContactData P V C S)

def medium (s : S) (v : V) := D.t < D.weight s v ∧ D.weight s v ≤ D.θ

variable [Fintype P]

def mask (p : P) := univ.filter fun q => D.col q = D.col p ∧
  ∃ s, (∃ v ∈ D.ends p, D.medium s v) ∧ ∃ u ∈ D.ends q, D.medium s u

theorem mem_mask {p q : P} :
    q ∈ D.mask p ↔ D.col q = D.col p ∧
      ∃ s, (∃ v ∈ D.ends p, D.medium s v) ∧ ∃ u ∈ D.ends q, D.medium s u :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩

theorem mask_symm (p q : P) (h : q ∈ D.mask p) : p ∈ D.mask q := by
  obtain ⟨hc, s, hp, hq⟩ := D.mem_mask.mp h
  exact D.mem_mask.mpr ⟨hc.symm, s, hq, hp⟩

variable [DecidableEq C]

def charge (c : C) (s : S) (r : ℝ) (p : P) :=
  if D.col p = c then ∑ v ∈ D.ends p, if D.weight s v ≤ r then D.weight s v else 0 else 0

omit [Fintype P] in
theorem charge_nonneg (c : C) (s : S) (r : ℝ) (p : P) : 0 ≤ D.charge c s r p := by
  unfold charge
  split
  · exact sum_nonneg fun v _ => by split <;> first | exact D.nonneg s v | exact le_rfl
  · exact le_rfl

omit [Fintype P] in
theorem charge_le (c : C) (s : S) {r : ℝ} (hr : 0 ≤ r) (p : P) :
    D.charge c s r p ≤ 2 * r := by
  unfold charge
  split
  · have size : ((D.ends p).card : ℝ) ≤ 2 := by exact_mod_cast D.pair p
    refine le_trans ?_ (mul_le_mul_of_nonneg_right size hr)
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro v _
    split <;> assumption
  · exact mul_nonneg (by norm_num) hr

omit [Fintype P] in
private theorem charge_eq (c : C) (s : S) (r b : ℝ) (p : P)
    (test : D.col p = c → ∀ v ∈ D.ends p, D.weight s v ≤ r ↔ D.weight s v ≤ b) :
    D.charge c s r p = D.charge c s b p := by
  unfold charge
  split
  · rename_i h
    exact sum_congr rfl fun v hv => if_congr (test h v hv) rfl rfl
  · rfl

variable (K : P → Ω → Prop)

def load (c : C) (s : S) (r : ℝ) (x : Ω) :=
  ∑ p, if K p x then D.charge c s r p else 0

theorem load_nonneg (c : C) (s : S) (r : ℝ) (x : Ω) : 0 ≤ D.load K c s r x :=
  sum_nonneg fun p _ => by split <;> first | exact D.charge_nonneg c s r p | exact le_rfl

theorem load_mono {H : P → Ω → Prop} (c : C) (s : S) (r : ℝ) (x : Ω)
    (sub : ∀ p, K p x → H p x) : D.load K c s r x ≤ D.load H c s r x := by
  apply sum_le_sum
  intro p _
  by_cases h : K p x
  · simp [h, sub p h]
  · rw [ite_eq_right h]
    split
    · exact D.charge_nonneg c s r p
    · exact le_rfl

/-- All cutoffs are tested on the same initial path family. -/
def keep (p : P) (x : Ω) := K p x ∧ ∀ v ∈ D.ends p, ∀ s, D.medium s v →
  D.load K (D.col p) s (D.weight s v) x - D.load K (D.col p) s D.t x ≤ D.ν / 2

theorem subset (p : P) (x : Ω) (h : D.keep K p x) : K p x := h.1

theorem lost (p : P) (x : Ω) (hk : K p x) (hdrop : ¬ D.keep K p x) :
    ∃ v ∈ D.ends p, ∃ s, D.medium s v ∧ D.ν / 2 < D.load K (D.col p) s (D.weight s v) x := by
  by_contra no
  apply hdrop
  refine ⟨hk, fun v hv s hm => ?_⟩
  exact (sub_le_self _ (D.load_nonneg K (D.col p) s D.t x)).trans
    (le_of_not_gt fun h => no ⟨v, hv, s, hm, h⟩)

theorem local_keep (p : P) (x y : Ω) (hp : K p x ↔ K p y)
    (hmask : ∀ q ∈ D.mask p, K q x ↔ K q y) : D.keep K p x ↔ D.keep K p y := by
  apply and_congr hp
  refine forall_congr' fun v => forall_congr' fun hv =>
    forall_congr' fun s => imp_congr_right fun hm => ?_
  have eq : D.load K (D.col p) s (D.weight s v) x - D.load K (D.col p) s D.t x =
      D.load K (D.col p) s (D.weight s v) y - D.load K (D.col p) s D.t y := by
    unfold load
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    by_cases h : q ∈ D.mask p
    · simp only [hmask q h]
    · have off : D.charge (D.col p) s (D.weight s v) q = D.charge (D.col p) s D.t q := by
        apply D.charge_eq
        intro hc u hu
        refine ⟨fun le => le_of_not_gt fun gt => ?_, fun le => le.trans hm.1.le⟩
        exact h (D.mem_mask.mpr ⟨hc, s, ⟨v, hv, hm⟩, u, hu, gt, le.trans hm.2⟩)
      rw [off, sub_self, sub_self]
  rw [eq]

/-- At each part a single surviving contact gives the cutoff that
bounds the whole surviving light load. With no medium survivor the
small cutoff itself suffices. -/
theorem light (c : C) (s : S) (x : Ω) (small : D.load K c s D.t x ≤ D.ν / 2) :
    D.load (D.keep K) c s D.θ x ≤ D.ν := by
  let paths := univ.filter (fun p => D.keep K p x ∧ D.col p = c)
  let contacts := (paths.biUnion D.ends).filter (D.medium s)
  obtain ⟨r, low, high, upper, cover⟩ :
      ∃ r, D.t ≤ r ∧ r ≤ D.θ ∧ D.load K c s r x ≤ D.ν ∧
        ∀ v ∈ contacts, D.weight s v ≤ r := by
    rcases contacts.eq_empty_or_nonempty with he | ne
    · exact ⟨D.t, le_rfl, D.ordered, by linarith only [small, D.ν_nonneg],
        fun v hv => (notMem_empty v (he ▸ hv)).elim⟩
    obtain ⟨v, hv, largest⟩ := exists_max_image contacts (D.weight s) ne
    obtain ⟨mem, hm⟩ := mem_filter.mp hv
    obtain ⟨p, hp, hend⟩ := mem_biUnion.mp mem
    obtain ⟨_, kept, eq⟩ := mem_filter.mp hp
    have test := kept.2 v hend s hm
    rw [eq] at test
    exact ⟨D.weight s v, hm.1.le, hm.2, by linarith only [test, small], largest⟩
  have eq : D.load (D.keep K) c s D.θ x = D.load (D.keep K) c s r x := by
    apply sum_congr rfl
    intro p _
    by_cases h : D.keep K p x
    · rw [ite_eq_left h, ite_eq_left h]
      apply D.charge_eq
      intro hc v hv
      refine ⟨fun hθ => ?_, fun hr => hr.trans high⟩
      rcases le_or_gt (D.weight s v) D.t with ht | ht
      · exact ht.trans low
      exact cover v (mem_filter.mpr ⟨mem_biUnion.mpr
        ⟨p, mem_filter.mpr ⟨mem_univ _, h, hc⟩, hv⟩, ht, hθ⟩)
    · simp [h]
  rw [eq]
  exact (D.load_mono (D.keep K) c s r x (fun p => D.subset K p x)).trans upper

end ContactData
end
end TotalColoring.Selection
