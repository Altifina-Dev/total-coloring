import TotalColoring.KernelSystem
import TotalColoring.RouteMenu

/-! Section 8. At an exterior vertex every original neighbor in the
exterior maps to a live host neighbor. The neighborhood test therefore
controls the ordered pairs lost when missed vertices are removed. -/

namespace TotalColoring.Host.Parts

open Finset Extraction
open scoped Classical

theorem link_scale (w₀ : ℝ) (wp : 0 < w₀) :
    ∃ D : ℕ, ∀ d ≥ D, 5 ≤ d ∧ 4 ≤ w₀^2 * d ∧
      2 * (2 * 85^4 * (d:ℝ)^((1:ℝ)/3)) * d ≤ w₀^2 * d^2 / 4 - w₀^2 * d^2 / 10 := by
  let C := 40 * 85^4 / w₀^2
  have cp : 0 < C := by unfold C; positivity
  refine ⟨max 5 ⌈C ^ 3⌉₊, ?_⟩
  intro d hd
  obtain ⟨big, high⟩ := max_le_iff.mp hd
  have one : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have dp := zero_lt_one.trans_le one
  have power : C ^ 3 ≤ (d:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr high)
  have space : C ≤ (d:ℝ)^((2:ℝ)/3) := by
    calc
      C = (C ^ 3) ^ ((1:ℝ)/3) := by
        rw [← Real.rpow_natCast_mul cp.le]
        norm_num
      _ ≤ (d:ℝ)^((1:ℝ)/3) := Real.rpow_le_rpow (by positivity) power (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have bound : C * (d:ℝ)^((1:ℝ)/3) ≤ d := by
    refine (mul_le_mul_of_nonneg_right space (by positivity : 0 ≤ (d:ℝ)^((1:ℝ)/3))).trans_eq ?_
    rw [← Real.rpow_add dp, show (2:ℝ)/3 + 1/3 = 1 by norm_num, Real.rpow_one]
  unfold C at bound
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at bound
  refine ⟨big, ?_, ?_⟩
  · linarith only [bound, Real.one_le_rpow one (by norm_num : (0:ℝ) ≤ 1 / 3)]
  · linarith only [mul_le_mul_of_nonneg_right bound dp.le,
      mul_nonneg (sq_nonneg w₀) (sq_nonneg (d:ℝ))]

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj]

theorem exterior_live (L : ℝ) (d : ℕ) {x : V} (hx : P.exterior x) :
    Sum.inl x ∈ P.liveZone G L d := by
  refine (P.active_cases G L d (x := .inl x) id).resolve_right ?_
  rintro ⟨i, _, hit⟩
  obtain ⟨y, hy, eq⟩ := mem_map.mp hit
  exact hx i (Sum.inl.inj eq ▸ hy)

variable {P G} {L γ η s τ₁ τ w₀ θ : ℝ} {d N j r n : ℕ}
    {R : P.Rows G L d} {X : Finset V} {A : Finset (Finset V)}
    {w : Fin 3 → P.Vertex G L d → P.Vertex G L d → ℝ}

section

variable {F : SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes F (Fin r)}
    (early : P.Early G R B w γ s)
    (D : Oriented.System (Fin r) (P.liveZone G L d) n (τ₁ / d) τ)

include early

theorem Early.link (same : D.good = P.goodAt G B)
    (ext : ∀ x ∈ X, P.exterior x) (contacts : Contacts G d w₀ X A)
    (big : 5 ≤ d) (ht : 0 < θ) (pos : 0 ≤ w₀) (tiny : 100 * w₀ ≤ θ ^ 3 / 100)
    (beta : w₀ ^ 2 ≤ θ) (small : w₀ ^ 2 ≤ 1) (large : 4 ≤ w₀ ^ 2 * d)
    (row : τ + 5 * τ₁ ≤ 1 / 2)
    (loss : 2 * (2 * 85^4 * (d:ℝ)^((1:ℝ)/3)) * d ≤ w₀^2 * d^2 / 4 - w₀^2 * d^2 / 10) :
    D.Link G X A (.inl : V ↪ P.Vertex G L d) w₀ θ (2 * 85^4 * (d:ℝ)^((1:ℝ)/3)) := by
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have nn := D.cap
  rw [le_div_iff₀ dp, zero_mul] at nn
  have live (x) (hx : x ∈ X) := P.exterior_live G L d (ext x hx)
  refine ⟨contacts, live, big, ht, pos, tiny, beta, small, large, nn, row, loss, ?_⟩
  intro x hx c
  let e := (.inl : V ↪ P.Vertex G L d)
  let Y := X.filter fun y => G.Adj x y ∧ ¬D.good c (e y)
  have sub : Y.map e ⊆
      ((P.host G R).neighborFinset (e x) ∩ P.liveZone G L d).filter (B.free c) := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
    obtain ⟨inside, adj, miss⟩ := mem_filter.mp hy
    have edge := (P.original_exterior G R (ext x hx) y).mpr adj
    refine mem_filter.mpr ⟨mem_inter.mpr
      ⟨((P.host G R).mem_neighborFinset _ _).mpr edge, live y inside⟩, ?_⟩
    rw [same] at miss
    exact by_contra fun busy => miss (fun _ => busy)
  have le := card_le_card sub
  rw [card_map] at le
  exact (Nat.cast_le.mpr le).trans (early.spread.size c _ (P.watch_neighbor G R (e x)))

end

namespace WalkInput

variable {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {m e b ε β : ℝ}
    (h : P.WalkInput G R Q N j γ η) (early : P.Early G R B w γ s)
    (half : d ≤ 2*r) (u : TestScale L γ η ε β m e b N d)
    (realized : P.Realized G R β) (mixed : P.Mixed G d L ε β)
    (z : Timing L γ m e b τ₁ τ n d)

theorem link (ext : ∀ x ∈ X, P.exterior x) (contacts : Contacts G d w₀ X A)
    (big : 5 ≤ d) (ht : 0 < θ) (pos : 0 ≤ w₀) (tiny : 100 * w₀ ≤ θ ^ 3 / 100)
    (beta : w₀ ^ 2 ≤ θ) (small : w₀ ^ 2 ≤ 1) (large : 4 ≤ w₀ ^ 2 * d)
    (row : τ + 5 * τ₁ ≤ 1 / 2)
    (loss : 2 * (2 * 85^4 * (d:ℝ)^((1:ℝ)/3)) * d ≤ w₀^2 * d^2 / 4 - w₀^2 * d^2 / 10) :
    (h.system early half u realized mixed z).Link G X A (.inl : V ↪ P.Vertex G L d)
      w₀ θ (2 * 85^4 * (d:ℝ)^((1:ℝ)/3)) :=
  early.link _ rfl ext contacts big ht pos tiny beta small large row loss

end WalkInput
end TotalColoring.Host.Parts
