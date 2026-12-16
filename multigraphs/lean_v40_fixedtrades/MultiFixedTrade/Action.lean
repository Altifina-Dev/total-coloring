import MultiFixedTrade.After
import MultiFixedTrade.Exchange
import MultiInc.Kept

/-! Exchange colors only on a dominated pair whose initial
sum of absolute discrepancies is small. -/

namespace MultiTotal.FixedTrade

open Stage
open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {G : Graph V E}
    [DecidableRel G.underlying.Adj] {P : Parts I V} {p d r μ : ℕ} {t θ θ₂ γ η b : ℝ}
    {O : Finset V} {small : I → Prop}
    {M : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p)}

structure Adjusted (P : Parts I V) (O : Finset V) (small : I → Prop) (d : ℕ) (θ₂ t : ℝ)
    (M N : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p)) : Prop where
  fixed : ∀ e c, N.color e = .inl c ↔ M.color e = .inl c
  exterior : ∀ x ∈ O, ∀ c, N.hit c x ↔ M.hit c x
  penalty : ∀ i c, N.coverage (P.part i) c ≤ M.coverage (P.part i) c + 1
  ordinary : ∀ i, P.opposite i = i → ∀ c, N.coverage (P.part i) c = M.coverage (P.part i) c
  paired : ∀ i, P.opposite i ≠ i →
      (N.offset (P.part i) (P.part (P.opposite i)) (difference P i) =
        M.offset (P.part i) (P.part (P.opposite i)) (difference P i) ∨
        Trade.bounds (N.offset (P.part i) (P.part (P.opposite i)) (difference P i)) d
          (Walk.width (P.part i) (P.part (P.opposite i))) (10^8) ∧
        Trade.mass (N.offset (P.part i) (P.part (P.opposite i)) (difference P i)) < 3*θ₂*p) ∧
    (small i → Contacts.Visible G P t d i →
      θ₂*p/2 ≤ Trade.mass (N.offset (P.part i) (P.part (P.opposite i)) (difference P i)))

set_option maxHeartbeats 3200000 in
theorem adjust (reg : ∀ x, G.deg x = d) (mu : G.mu ≤ μ) (dp : 0 < d)
    (nonempty : ∀ i, (P.part i).Nonempty) (out : ∀ x, P.exterior x ↔ x ∈ O)
    (sc : Attach.Scale p d θ₂ γ η) (pal : r+p = d+2)
    (short : θ < 1) (bp : 0 ≤ b) (tiny : ((μ:ℝ)+1)*b ≤ θ₂*γ) (error : 2 + (d:ℝ)^((9:ℝ)/10)/γ ≤ b*d)
    (supply : ∀ i, small i → P.opposite i ≠ i → ∀ x, P.exterior x →
      (1-θ/2)*d ≤ G.edgeTo (P.part i ∪ P.part (P.opposite i)) x →
      Trade.Supply (G.spanning (G.keptEdges P)) M (P.part i) (P.part (P.opposite i)) x
        p d θ₂ γ b)
    (old : ∀ i, P.opposite i ≠ i →
      (Trade.mass (M.offset (P.part i) (P.part (P.opposite i)) (difference P i)) < θ₂*p →
        Trade.bounds (M.offset (P.part i) (P.part (P.opposite i)) (difference P i)) d
        (Walk.width (P.part i) (P.part (P.opposite i))) (10^8)) ∧
      (Contacts.Pick G P t small d θ i → θ₂*p/2 ≤
        Trade.mass (M.offset (P.part i) (P.part (P.opposite i)) (difference P i)))) :
    ∃ N, Adjusted P O small d θ₂ t M N := by
  let wants (i : I) := small i ∧ P.opposite i ≠ i ∧ Contacts.Visible G P t d i ∧
    Trade.mass (M.offset (P.part i) (P.part (P.opposite i)) (difference P i)) < θ₂*p ∧
    ∃ x, P.exterior x ∧ (1-θ/2)*d ≤ G.edgeTo (P.part i ∪ P.part (P.opposite i)) x
  obtain ⟨J,inst,rep,listed,sep,all⟩ := representatives P wants
  have pair (j : J) := (listed j).2.1
  choose x hit using fun j => (listed j).2.2.2.2
  let A := P.part ∘ rep
  let B := P.part ∘ P.opposite ∘ rep
  have apart (j : J) : Disjoint (A j) (B j) := P.disjoint _ _ (pair j).symm
  have clear (j : J) : Disjoint O (A j ∪ B j) := by
    refine disjoint_left.mpr fun y hy mem => ?_
    have ext := (out y).mpr hy
    exact (mem_union.mp mem).elim (ext _) (ext _)
  have high (j : J) : (d:ℝ)/2 < (G.spanning (G.keptEdges P)).edgeTo (A j ∪ B j) (x j) := by
    rw [kept_edgeTo G P (hit j).1]
    refine lt_of_lt_of_le ?_ (hit j).2
    linarith only [mul_lt_mul_of_pos_right short (Nat.cast_pos.mpr dp : (0:ℝ) < d)]
  have width (j : J) : 0 < Walk.width (A j) (B j) :=
    lt_of_lt_of_le (Nat.cast_pos.mpr (card_pos.mpr (nonempty (rep j)))) (le_max_left _ _)
  have mult (y z : V) := ((G.spanning (G.keptEdges P)).bundle_le y z).trans
    ((G.spanning_mu _).trans mu)
  have colors : p + Fintype.card (Fin r) = d+2 := by rw [Fintype.card_fin,add_comm,pal]
  obtain ⟨N,result⟩ := FixedTrade.exchanges M O A B x (difference P ∘ rep)
    (fun j => Walk.width (A j) (B j)) sc colors bp tiny error width (by positivity : (0:ℝ) ≤ 10^8)
    (kept_le G P reg) mult apart sep clear (fun j => (out _).mp (hit j).1) high
    (fun j => supply _ (listed j).1 (pair j) _ (hit j).1 (hit j).2)
    (fun j => (old _ (pair j)).1 (listed j).2.2.2.1) (fun j => (listed j).2.2.2.1)
  have prior (i : I) (hi : P.opposite i ≠ i)
      (off : ∀ j, i ≠ rep j ∧ i ≠ P.opposite (rep j)) (sm : small i) (vis : Contacts.Visible G P t d i) :
      θ₂*p/2 ≤ Trade.mass (M.offset (P.part i) (P.part (P.opposite i)) (difference P i)) := by
    by_contra! less
    apply less.not_ge
    apply (old i hi).2
    refine ⟨sm,vis,fun y hy => ?_⟩
    by_contra! many
    have low : Trade.mass (M.offset (P.part i) (P.part (P.opposite i)) (difference P i)) <
        θ₂*p := by linarith only [less,sc.room]
    obtain ⟨j,hj⟩ := all i ⟨sm,hi,vis,low,y,hy,many⟩
    exact hj.elim (off j).1 (off j).2
  obtain ⟨pen,ord,bip⟩ := FixedTrade.posttrade P rep pair result prior
  exact ⟨N,result.fixed,result.exterior,pen,ord,bip⟩

end
end MultiTotal.FixedTrade
