import MultiReserve.Side
import MultiMain.VirtualUse
import MultiCut.Origin

/-! Virtual names and the initial coverage of original vertices.
At a paired part every virtual name is lost when the auxiliary
vertices are removed. A nonvirtual name at an original vertex is
a real edge of the multigraph. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N r : ℕ} (Q : G.PadGraphs P N d)

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)
local notation "W" => Finset.filter (fun z : Graph.EdgeType (H) => Sum.isRight z) Finset.univ

def virtualCount (R : Finset (H).EdgeType) (x : V) : ℝ :=
  (((H).star (R ∩ (W)) (.inl x)).card : ℝ)

theorem real_virtual_card (R : Finset (H).EdgeType) (x : V) :
    ((((H).star R (.inl x)).filter (G.hostReal P Q)).card : ℝ) + virtualCount G P Q R x =
      ((H).star R (.inl x)).card := by
  have eq := card_filter_add_card_filter_not (s := (H).star R (.inl x)) (G.hostReal P Q)
  rw [G.hostReal_complement P Q x R] at eq
  have right : (H).star (R ∩ (W)) (.inl x) =
      ((H).star R (.inl x)).filter (fun e => e.isRight) := by
    ext e
    simp only [mem_star, mem_inter, mem_filter, mem_univ, true_and]
    exact and_right_comm
  rw [virtualCount,right]
  exact_mod_cast eq

theorem pair_active_degree (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (host : ∀ v, (H).deg v = d) {i : I} (hi : P.opposite i ≠ i)
    {x : V} (hx : x ∈ P.part i) :
    ((H₀).deg (original G P N d x) : ℝ) + virtualCount G P Q univ x = d := by
  have count := real_virtual_card G P Q univ x
  have eq := paired_narrow_card G P Q pads univ hi hx
    (show (original G P N d x).val = .inl x from rfl)
  have all : narrow (H) (X) univ = univ := by ext; simp
  rw [all] at eq
  rw [← eq, show ((H).star univ (.inl x)).card = d from host _] at count
  exact count

variable (C : Finset (G.padHost P Q).EdgeType) (J : SimpleGraph (G.PadVertex P N d))
    [DecidableRel J.Adj] (U : Fin r → Finset (↥C ⊕ J.edgeSet))

local notation "B" => onHost G P Q C J

set_option maxHeartbeats 1400000 in
private theorem base_not_virtual (c : Fin r) :
    U c \ virtualUse C (W) J = usedBase G P Q C J U c := by
  ext e
  rw [mem_sdiff, usedBase, mem_inter]
  refine and_congr_right fun _ => ?_
  rw [base_mem]
  rcases e with t | e
  · simp only [old_virtual, mem_filter, mem_univ, true_and]
    have left : ¬ t.val.isRight ↔ t.val.isLeft := by cases t.val <;> simp
    rw [left]
    refine ⟨fun h => ⟨t,rfl,h⟩,?_⟩
    rintro ⟨v,hv,hl⟩
    rw [Sum.inl.inj hv]
    exact hl
  · constructor
    · exact fun h => (h (new_virtual C (W) J e)).elim
    · rintro ⟨t,ht,_⟩
      cases ht

set_option maxHeartbeats 1400000 in
theorem virtual_coverage (R : Finset (H).EdgeType)
    (thin : ∀ c, (B).Matching (U c))
    (virt : ∀ v, (∑ c, (((B).star (U c ∩ virtualUse C (W) J) v).card : ℝ)) ≤
      ((H).star (W) v).card - (((H).star (R ∩ (W)) v).card : ℝ) + allowance d)
    (miss : ∀ v, (Round.missed (B) U v : ℝ) ≤ allowance d) (x : V) :
    (r:ℝ) - virtualCount G P Q univ x + virtualCount G P Q R x - 2*allowance d ≤
      ∑ c, (((B).star (usedBase G P Q C J U c) (.inl x)).card : ℝ) := by
  have decomp (c : Fin r) := Factor.retained (B) (U c) (virtualUse C (W) J) (.inl x)
  simp_rw [base_not_virtual G P Q C J U] at decomp
  have all := sum_congr (rfl : (univ : Finset (Fin r)) = univ) (fun c _ => decomp c)
  rw [sum_add_distrib] at all
  have cov := coverage (B) U thin (.inl x)
  rw [← all] at cov
  have real := congrArg (Nat.cast : ℕ → ℝ) cov
  simp only [Nat.cast_add, Nat.cast_sum] at real
  rw [virtualCount, virtualCount, univ_inter]
  linarith only [real, virt (.inl x), miss (.inl x)]

end
end MultiTotal.Stage
