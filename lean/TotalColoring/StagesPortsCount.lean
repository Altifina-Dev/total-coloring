import TotalColoring.StagesSides
import TotalColoring.HostBase

/-! Section 5. Each port has one peer. The two sets of peer
incidences on opposite parts are in bijection. A family of
edge-disjoint graphs uses each port edge at most once. -/

namespace TotalColoring.Host.Parts

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V I C : Type} (P : Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj]
    {L : ℝ} {d : ℕ}

def boundaryCount [Fintype V] (J : SimpleGraph (P.Vertex G L d)) (i : I) : ℝ :=
  ∑ x ∈ P.part i, ∑ y : V, if J.Adj (.inl x) (.inl y) then (1 : ℝ) else 0

def portMark (J : SimpleGraph (P.Vertex G L d)) (p : P.End G d) : ℝ :=
  if J.Adj (.inr (.inl p)) (.inr (.inl (P.peer G p))) then 1 else 0

def portCount (J : SimpleGraph (P.Vertex G L d)) (i : I) : ℝ :=
  ∑ p : P.Port G d i, P.portMark G J ⟨i, p⟩

theorem boundaryCount_nonneg [Fintype V] (J : SimpleGraph (P.Vertex G L d)) (i : I) :
    0 ≤ P.boundaryCount G J i := by
  unfold boundaryCount
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

theorem portCount_nonneg (J : SimpleGraph (P.Vertex G L d)) (i : I) :
    0 ≤ P.portCount G J i := by
  unfold portCount portMark
  exact sum_nonneg fun _ _ => by split <;> norm_num

theorem portMark_peer (J : SimpleGraph (P.Vertex G L d)) (p : P.End G d) :
    P.portMark G J p = P.portMark G J (P.peer G p) := by
  unfold portMark
  rw [P.peer_involutive G p, J.adj_comm]

theorem portCount_opposite (J : SimpleGraph (P.Vertex G L d)) (i : I) :
    P.portCount G J i = P.portCount G J (P.opposite i) := by
  let f (p : P.Port G d i) : P.Port G d (P.opposite i) := (P.peer G (d := d) ⟨i, p⟩).2
  have inj : Function.Injective f := by
    intro p q eq
    have same : P.peer G (d := d) ⟨i, p⟩ = P.peer G (d := d) ⟨i, q⟩ :=
      congrArg (Sigma.mk (P.opposite i)) eq
    have h := (P.peer_involutive G).injective same
    simpa using h
  have size : Fintype.card (P.Port G d i) = Fintype.card (P.Port G d (P.opposite i)) := by
    simp only [Port, Fintype.card_prod, Fintype.card_fin, P.factor_opposite, P.retained_opposite]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, size⟩)
  unfold portCount
  exact Fintype.sum_equiv e _ _ fun p => P.portMark_peer G J ⟨i, p⟩

theorem portCount_total [Fintype C] (J : C → SimpleGraph (P.Vertex G L d))
    (sep : Pairwise fun c b => Disjoint (J c) (J b)) (hd : 0 < d) (i : I) :
    ∑ c, P.portCount G (J c) i ≤ 2 * (d : ℝ) := by
  have single (p : P.End G d) : ∑ c, P.portMark G (J c) p ≤ 1 := by
    unfold portMark
    rw [sum_boole]
    have few : (univ.filter fun c => (J c).Adj (.inr (.inl p))
        (.inr (.inl (P.peer G p)))).card ≤ 1 := by
      apply card_le_one.mpr
      intro c hc b hb
      exact by_contra fun ne => SimpleGraph.disjoint_left.mp (sep ne) _ _
        (mem_filter.mp hc).2 (mem_filter.mp hb).2
    exact_mod_cast few
  unfold portCount
  rw [sum_comm]
  apply (sum_le_sum (s := univ) (fun p _ => single ⟨i, p⟩)).trans
  rw [sum_const, nsmul_eq_mul, mul_one, card_univ]
  exact_mod_cast (P.ports_few G hd i).le

end
end TotalColoring.Host.Parts
