import MultiTotal.Counts
import TotalColoring.HostJoin

/-!
## Named edges of a virtual graph

The simple padding graphs use unordered pairs as names. The transfer to
a loopless multigraph preserves each bundle, degree and induced edge count.
-/

namespace MultiTotal.Graph

open Finset SimpleGraph TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V : Type}

private theorem hasEnds (e : Sym2 V) : ∃ p : V × V, s(p.1, p.2) = e := by
  induction e using Sym2.ind with
  | _ x y => exact ⟨(x, y), rfl⟩

private def ends (e : Sym2 V) : V × V := (hasEnds e).choose

private theorem ends_spec (e : Sym2 V) : s((ends e).1, (ends e).2) = e :=
  (hasEnds e).choose_spec

def simpleNames (J : SimpleGraph V) : Graph V J.edgeSet where
  a e := (ends e.val).1
  b e := (ends e.val).2
  ne e := by
    have h : s((ends e.val).1, (ends e.val).2) ∈ J.edgeSet := (ends_spec _).symm ▸ e.property
    exact (J.mem_edgeSet.mp h).ne

variable (J : SimpleGraph V)

theorem simpleNames_pair (e : J.edgeSet) :
    s((simpleNames J).a e, (simpleNames J).b e) = e.val := ends_spec _

theorem simpleNames_adj (e : J.edgeSet) :
    J.Adj ((simpleNames J).a e) ((simpleNames J).b e) := by
  rw [← J.mem_edgeSet, simpleNames_pair]
  exact e.property

variable [Fintype V]

theorem simpleNames_bundle (x y : V) :
    ((simpleNames J).bundle x y).card = if J.Adj x y then 1 else 0 := by
  have mem (e : J.edgeSet) :
      e ∈ (simpleNames J).bundle x y ↔ e.val = s(x, y) := by
    rw [bundle, mem_filter, ← simpleNames_pair J e, Sym2.eq_iff]
    simp only [mem_univ, true_and, Inc]
    have hn := (simpleNames J).ne e
    grind
  split
  next adj =>
    let e : J.edgeSet := ⟨s(x, y), J.mem_edgeSet.mpr adj⟩
    refine card_eq_one.mpr ⟨e, ?_⟩
    ext f
    rw [mem, mem_singleton, Subtype.ext_iff]
  next nonadj =>
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro e he
    exact nonadj (J.mem_edgeSet.mp ((mem e).mp he ▸ e.property))

theorem simpleNames_mu : (simpleNames J).mu ≤ 1 := by
  refine Finset.sup_le fun x _ => Finset.sup_le fun y _ => ?_
  rw [simpleNames_bundle]
  split <;> decide

theorem simpleNames_star {S : Finset V} {x : V} (hx : x ∈ S) :
    ((simpleNames J).star ((simpleNames J).inside S) x).card = (S.filter (J.Adj x)).card := by
  rw [(simpleNames J).star_inside hx, card_filter]
  simp_rw [simpleNames_bundle]
  have no : ¬J.Adj x x := fun h => h.ne rfl
  simpa only [no, ↓reduceIte, Nat.add_zero] using
    sum_erase_add S (fun y => if J.Adj x y then (1 : ℕ) else 0) hx

theorem simpleNames_deg (x : V) : (simpleNames J).deg x = J.degree x := by
  have eq : univ.filter (J.Adj x) = J.neighborFinset x := by ext; simp
  have h := simpleNames_star J (mem_univ x)
  rw [eq, card_neighborFinset_eq_degree] at h
  simpa [deg, inside] using h

theorem simpleNames_sum (U : Finset V) :
    2 * (((simpleNames J).inside U).card : ℝ) = ∑ x ∈ U, degreeTo J U x := by
  have eq := congrArg (Nat.cast : ℕ → ℝ) ((simpleNames J).inside_twice U).symm
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at eq
  rw [eq]
  exact sum_congr rfl fun x hx => congrArg (Nat.cast : ℕ → ℝ) (simpleNames_star J hx)

theorem simpleNames_inside (U : Finset V) :
    ((simpleNames J).inside U).card = (J.induce (U : Set V)).edgeFinset.card := by
  have eq := simpleNames_sum J U
  rw [sum_degreeTo_self] at eq
  exact_mod_cast mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) eq

end
end MultiTotal.Graph
