import MultiPrepare.Charge
import MultiPrepare.Double

/-! The resulting working graph before reserving a factor. Only the
sampled partners use a vertical edge. Regular pairs retain their
multiplicity bound in the doubled graph. -/

namespace MultiTotal.Prepare

open Finset TotalColoring TotalColoring.EvenHost
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (R : Finset V) {d N μ : ℕ}

open Factor

variable {J : Type} (cell : V → Option J) {X W : Finset V}
    {M B F : Finset E} {T : Finset (Finset V)} [DecidableEq E]

structure EvenStart (M B F : Finset E) (W : Finset V) (μ d : ℕ) : Prop where
  regular : ∀ x ∈ R ×ˢ (univ : Finset Bool),
    ((doubleHost G).star (layers (univ \ (M ∪ B ∪ F)) W) x).card = d-1
  mult : ∀ x ∈ R ×ˢ (univ : Finset Bool), ∀ y ∈ R ×ˢ (univ : Finset Bool),
    ((doubleHost G).bundle x y).card ≤ μ
  rep : ∀ x ∉ R, (G.star (M ∪ B ∪ F) x).card ≤ 4
  core : ∀ i (S : Finset V), (∀ x ∈ S, x ∉ R) → (∀ x ∈ S, cell x = some i) →
    (∑ x ∈ S, ((G.star (M ∪ B ∪ F) x).card:ℝ)) ≤ S.card + 40*μ*error d

variable {G R cell}

theorem Repair.even_start (h : Repair G R cell M X T N μ d B F W)
    (reg : ∀ x ∈ R, G.deg x = d) (mp : 0 < μ)
    (mult : ∀ x ∈ R, ∀ y ∈ R, (G.bundle x y).card ≤ μ) :
    EvenStart G R cell M B F W μ d :=
  ⟨double_regular G R _ W reg h.regular,double_mult G R mp mult,h.rep,h.core⟩

end
end MultiTotal.Prepare
