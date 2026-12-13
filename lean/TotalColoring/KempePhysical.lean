import TotalColoring.KempeRestrict
import TotalColoring.KempeLight
import TotalColoring.KempePaint
import TotalColoring.KempeMass

/-! Vizing's theorem is applied before the auxiliary edges are
discarded. Rebalance only on the physical graph K, on which a
part's incidences count precisely its boundary edges. -/

namespace TotalColoring.Oriented.System

open Finset Extraction
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R p k m : ℕ} {τ₁ τ w θ B β ν : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {parts : Finset (Finset Z)}
    {j : Z ↪ V} {D : System C S n (τ₁ / d) τ} {h : D.Link G X parts j w θ B}
    {T : (D.menu h).Parameters R} {L : SimpleGraph V} [DecidableRel L.Adj] {M : Classes L C}

theorem Separated.physical (pre : Separated h T M)
    (K : SimpleGraph V) (sub : K ≤ L)
    (same : ∀ x ∈ X, ∀ y, L.Adj (j x) y → K.Adj (j x) y)
    (balance : ∀ v ∈ S, L.degree v + 2 = Fintype.card C + p)
    (outside : ∀ v ∉ S, M.remainder.degree v + 1 ≤ p)
    (scale : Kempe.Scale p d k m β ν θ)
    (Q : Finset (Finset V)) (sep : ∀ U ∈ Q, ∀ W ∈ Q, U ≠ W → Disjoint U W)
    (out : ∀ x ∈ X, ∀ U ∈ Q, j x ∉ U)
    (small : ∀ U ∈ parts, U.card ≤ 2 * d)
    (wait : ∀ U ∈ parts, ∀ x ∈ U, degreeTo G (M.waitingSet X j) x ≤ β ^ 2 * d)
    (deg : ∀ x ∈ X, degreeTo (constraint G d θ X parts) (M.waitingSet X j) x ≤ β ^ 2 * d) :
    ∃ (A : Classes (M.restrict K).remainder (Fin p)) (f : ↥X → C ⊕ Fin p),
      A.covers ∧ Kempe.Balanced A Q ∧ ((M.restrict K).join A).covers ∧
      (∀ x y, (constraint G d θ X parts).Adj x.val y.val → f x ≠ f y) ∧
      (∀ x c, M.paint (j x.val) = some c → f x = .inl c) ∧
      (∀ x, ((M.restrict K).join A).free (f x) (j x.val)) ∧
      ∀ U : parts, ∀ c, (∑ x : X, if f x = .inr c then
        (if contactWeight G d parts U x.val ≤ θ then contactWeight G d parts U x.val else 0)
          else 0) ≤ ν / 2 := by
  obtain ⟨A, full, two⟩ := pre.late_classes balance outside
  let J := constraint G d θ X parts
  let Y := M.waitingSet X j
  let e (x : Y) := j x.val
  let weight (i : parts) (x : Y) := contactWeight G d parts i x.val
  have hd : 0 < d := lt_of_lt_of_le (by decide) h.big
  have inside (x : Y) : x.val ∈ X := (mem_filter.mp x.property).1
  have inj : Function.Injective e := fun _ _ eq => Subtype.ext (j.injective eq)
  have size : Kempe.Scale (Fintype.card (Fin p)) d k m β ν θ := by
    rwa [Fintype.card_fin]
  obtain ⟨A', late, done', bal, free, ok, fine⟩ := Kempe.light (J.induce (Y : Set Z))
    weight Q sep e inj (fun x => out _ (inside x)) size
    (fun i x => contactWeight_nonneg G d parts i x.val) (fun x => h.contacts.weight_row hd x.val)
    (fun x => (induced_degree J Y x).trans_le (deg _ (inside x)))
    (fun i => contactWeight_mass G d parts Y i hd (small _ i.property) (sq_nonneg β)
      (wait _ i.property)) (M.trim K A) (M.trim_cover K A sub full)
    (fun x => M.trim_two K A _ (same x.val (inside x))
      (two _ (h.incl x.val (inside x)) (mem_filter.mp x.property).2))
  have stay (x y) (adj : (M.restrict K).remainder.Adj x y) : M.remainder.Adj x y := by
    refine ⟨sub adj.1, fun c edge => ?_⟩
    exact adj.2 c ⟨edge, adj.1⟩
  let R' := A'.restrict M.remainder
  have move (x c) : R'.free c x ↔ A'.free c x := A'.restrict_free M.remainder x (stay x) c
  obtain ⟨f, good, extendsOld, valid, agree⟩ :=
    pre.paint_from_late h T R' late (fun x => (move _ _).mpr (free x)) ok
  refine ⟨A', f, done', bal, (M.restrict K).join_cover A' done', good, extendsOld, ?_,
    fun i c => ?_⟩
  · intro x
    have old := valid x
    cases eq : f x with
    | inl c =>
      rw [eq] at old
      exact (M.restrict_free K _ (same x.val x.property) c).mpr old
    | inr c =>
      rw [eq] at old
      exact (move _ _).mp old
  exact (M.late_paint_weight j late f agree
    (fun x => if contactWeight G d parts i x ≤ θ then contactWeight G d parts i x else 0)
    c).trans_le (fine i c)

end
end TotalColoring.Oriented.System
