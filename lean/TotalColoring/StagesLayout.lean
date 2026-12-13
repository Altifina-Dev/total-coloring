import TotalColoring.StagesFamily
import TotalColoring.StagesSizes
import TotalColoring.StagesHostSides
import TotalColoring.StagesWindow

/-! The stage tests on a replacement host include both sides of
every part. For paired parts we take the entire long side as the
row set. Empty rows then contribute nothing to either boundary
count. -/

namespace TotalColoring.Host.Parts

open Finset SimpleGraph Restore Stages
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {L β γ : ℝ} {d N p : ℕ} (R : P.Rows G L d)

theorem layout (reg : G.IsRegularOfDegree d) (r : Ready L d) (h : P.Bounds G d L)
    (realized : P.Realized G R β) (win : Window L d N) (room : 8 ≤ L * γ) (gp : 0 < γ)
    (T : Finset (Finset (P.Vertex G L d)))
    (size : ∀ S ∈ T, S.card ≤ d) (few : ∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p) :
    ∃ A : Finset (Finset (P.Vertex G L d)), T ⊆ A ∧
      (∀ i, P.longSet G L d i ∈ A) ∧ (∀ i, P.shortSet G L d i ∈ A) ∧
      Layout (P.host G R) A (P.pairedLong G L d) (P.pairedShort G L d)
        (P.pairedLong G L d) (P.rowsAt G L d) d (p+5) N γ := by
  have side (i) := P.size_sides G reg r h i
  have left (i) := (side i).1.le.trans win.sides
  have right (i) := (side i).2.1.trans win.sides
  have sub (x) : P.rowsAt G L d x ⊆ (P.host G R).neighborFinset x := by
    intro y hy
    exact ((P.host G R).mem_neighborFinset x y).mpr (.inl
      (((P.base G L d).mem_neighborFinset x y).mp hy))
  have low (x) := (realized.regular x).le
  obtain ⟨A, fam, inc, orig, ls, rs, rows, levels⟩ :=
    Stages.family (P.host G R) (P.longSet G L d) (P.shortSet G L d) (P.rowsAt G L d)
      T (p := p) low (le_trans (by decide) r.large) win.dn win.cap (P.apart G L d) left right
        sub size (by intro x; convert few x using 2; congr! 2)
  have sep := P.paired_apart G L d
  refine ⟨A, inc, ls, rs, low, orig, fam, sep, fun i => ls i.val, fun i => rs i.val, ?_,
    fun i => P.host_pure G R i.val, sep.left, fun i => left i.val, sub,
    fun _ x _ => .inl (rows x), fun i j hj => .inl (levels i.val j hj),
    fun i => P.host_cover G R i.val⟩
  intro i
  have dp : (0 : ℝ) < d := by exact_mod_cast r.pos
  have bound := mul_le_mul_of_nonneg_right (side i.val).2.2.1
    (by positivity : 0 ≤ γ*d/3)
  unfold pairedShort
  linarith only [bound, mul_le_mul_of_nonneg_right room (sq_nonneg (d : ℝ)),
    pow_pos dp 2]

end
end TotalColoring.Host.Parts
