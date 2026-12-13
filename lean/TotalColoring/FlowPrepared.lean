import TotalColoring.FlowHost
import TotalColoring.FlowPrepareTight
import TotalColoring.FlowPalette

/-! Uniform exterior painting on every prepared family. The degree
threshold may depend on the defect parameter ρ, fixed by extraction,
and is independent of the order of the graph. -/

namespace TotalColoring.Host

open Finset Flow Extraction
open scoped Classical
noncomputable section

def Palette (w ν γ : ℝ) : Prop :=
  ∃ D : ℕ, ∀ d ≥ D, ∃ p r k y : ℕ, r + p = d + 2 ∧
    (1 - gain w/2)*d ≤ (r:ℝ) ∧ d ≤ 2*r ∧ r ≤ d ∧
    γ*d ≤ p ∧ (p:ℝ) ≤ d/100 ∧ Kempe.Scale p d k y (w^2) ν (tailTheta w)

def PaintSupply (μ w L ε : ℝ) (α : ℕ → ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ D : ℕ, ∀ d ≥ D,
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree d → ∀ {K J : ℕ} {σ : ℕ → ℝ}
        {A P : Finset (Finset V)} {parts : Finset V → Finset (Finset V)}
        (data : Prepared G d μ w L ρ ε σ α K J A P parts),
      Nonempty (data.f.family.Painted G d (exteriorSet G d μ A P parts)
        (tightFamily G d μ ε A P parts) (μ/4))

variable {γ τ₁ τ t κ w ν l z m e L s ε δ μ : ℝ} {j : ℕ} {α : ℕ → ℝ}

theorem EarlyScale.supply (h : EarlyScale γ τ₁ τ t κ w ν l z m e L s ε)
    (pc : PathConstants w (tailTheta w) ν δ τ₁ τ t) (palette : Palette w ν γ)
    (hj : 2 ≤ j) (eq : Reserve.share j = γ/4) (tiny : κ + 4*δ ≤ γ/1000)
    (positive : ∀ i, 3 ≤ i → 0 < α i)
    (small : ∀ i, 3 ≤ i → α i * (L+2) ≤ L/s)
    (hm : μ/4 ≤ 1) (slack : 4*ν ≤ μ/4) : PaintSupply μ w L ε α := by
  intro ρ hp
  obtain ⟨b,a⟩ := h.settings (pow_pos hp 2)
  obtain ⟨D₁,select⟩ := h.prepare a hj eq positive small
  obtain ⟨D₂,finish⟩ := h.paint (j := j) (μ := μ/4) a pc tiny
  obtain ⟨D₃,colors⟩ := palette
  refine ⟨max D₁ (max D₂ D₃),?_⟩
  intro d hd V _ G _ reg K J σ A P parts data
  obtain ⟨left,right⟩ := max_le_iff.mp hd
  obtain ⟨mid,last⟩ := max_le_iff.mp right
  obtain ⟨p,r,k,y,card,pal,half,rd,low,high,scale⟩ := colors d last
  have room : (r:ℝ) + γ*d ≤ d+2 := by
    have count : (r:ℝ) + p = d+2 := by exact_mod_cast card
    exact (add_le_add le_rfl low).trans_eq count
  have ready := select d left r rd half room G reg data
  exact finish d mid r p k y card pal half rd low high scale data.f.family G data.rows _ _
    ready data.realized (data.mixed reg) data.contacts (fun x hx => (data.exterior x).mpr hx)
    (data.tight_size pc.base.size h.few) data.tight_per hm slack

end
end TotalColoring.Host
