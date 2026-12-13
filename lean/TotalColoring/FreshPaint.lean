import TotalColoring.Fresh
import TotalColoring.PhysicalResult
import TotalColoring.PhysicalHost

/-! Produce a Paint on the original graph. The late classes are
balanced on the physical parts. Unpainted edges are exactly the
deleted edges. The contact conclusion uses the final color names. -/

namespace TotalColoring.Oriented.System

open Finset Selection Extraction
open scoped Classical
noncomputable section

variable {Z V C J : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C]
    {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B b : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} {D : System C S n (τ₁ / d) τ} {h : D.Link G X A j w θ B}
    {T : (D.menu h).Parameters R} {F : D.Zones b} {H : Transfers V C}
    {U : J → Finset (Trial V C n)} {k : J → ℕ}
    {G₀ : SimpleGraph V} {old M : Classes G₀ C} {P₀ : Trial V C n → Prop}
    {weight : ↥A → V → ℝ} {ν : ℝ}
    (after : D.AfterSwitch h T F H (tests C n j X G (constraint G d θ X A)) U k old
      weight θ ν P₀ M)

include after

variable [DecidableRel G₀.Adj] {β μ : ℝ} {p q m : ℕ}

theorem AfterSwitch.render
    (L : SimpleGraph Z) (incl : L ≤ G) (sub : L.map j ≤ G₀)
    (same : ∀ x ∈ X, ∀ y, G₀.Adj (j x) y → (L.map j).Adj (j x) y)
    (reg : ∀ v ∈ S, G₀.degree v = d)
    (card : Fintype.card C + p = d + 2)
    (outside : ∀ v ∉ S, M.remainder.degree v + 1 ≤ p)
    (scale : Kempe.Scale p d q m β ν θ) (eps : T.epsilon ≤ β ^ 2)
    (Q : Finset (Finset V)) (sep : ∀ U ∈ Q, ∀ W ∈ Q, U ≠ W → Disjoint U W)
    (out : ∀ x ∈ X, ∀ U ∈ Q, j x ∉ U)
    (small : ∀ U ∈ A, U.card ≤ 2 * d)
    (nn : ∀ i x, 0 ≤ weight i x)
    (matchWeight : ∀ i x, x ∈ X → weight i (j x) = contactWeight G d A i x)
    (per : ∀ U ∈ A, ∀ x ∈ X, degreeTo G U x ≤ (1 - μ) * d) (hμ : μ ≤ 1)
    (slack : 4 * ν ≤ μ) :
    let E := M.restrict (L.map j)
    ∃ (N : Classes E.remainder (Fin p)) (f : ↥X → C ⊕ Fin p)
      (r : C ⊕ Fin p ≃ Fin (d + 2)) (Z₀ : Rendering G L j (E.join N) X f r),
      N.covers ∧ Kempe.Balanced N Q ∧
      (∀ x y, (constraint G d θ X A).Adj x.val y.val → f x ≠ f y) ∧
      (∀ x c, M.paint (j x.val) = some c → f x = .inl c) ∧
      ∀ P ∈ A, ∀ c, ((P.filter fun v => Z₀.paint.adjacentColor v c).card : ℝ) ≤
        (1 - μ / 2) * d := by
  obtain ⟨N, f, full, bal, cover, good, pre, free, touch⟩ :=
    after.fresh (L.map j) sub same (fun v hv => by rw [reg v hv, card])
      outside scale eps Q sep out small nn matchWeight per hμ
  let r : C ⊕ Fin p ≃ Fin (d + 2) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, card])
  have inside (x y) (adj : (L.map j).Adj (j x) y) : ∃ z, j z = y := by
    obtain ⟨_, z, _, _, eq⟩ := (SimpleGraph.map_adj j L _ _).mp adj
    exact ⟨z, eq⟩
  have proper (x y : X) (adj : G.Adj x.val y.val) : f x ≠ f y :=
    good x y ⟨x.property, y.property, adj.ne, .inl adj⟩
  obtain ⟨Z₀⟩ := ((M.restrict (L.map j)).join N).render j
    (fun _ _ => SimpleGraph.map_adj_apply) inside incl cover X f proper free r
  refine ⟨N, f, r, Z₀, full, bal, good, pre, ?_⟩
  intro P hp c
  obtain ⟨u, rfl⟩ := r.surjective c
  have eq := filter_congr (s := P) (fun v _ => Z₀.contact v u)
  rw [eq]
  exact (touch P hp u).trans
    (mul_le_mul_of_nonneg_right (by linarith only [slack]) (Nat.cast_nonneg _))

end
end TotalColoring.Oriented.System
