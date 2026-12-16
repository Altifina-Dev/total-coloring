import MultiStages.LayerTests
import MultiStages.Paid

/-! A single protected set works in every original layer. Each reserve
is free to make its own replacements. The degree threshold depends on
the constants but is independent of the vertex, edge and test types. -/

namespace MultiTotal.Protect

open Finset
open scoped Classical
noncomputable section

variable {V E I J B K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
    [Fintype B] [Fintype K] {G : Graph V E} {d N p : ℕ} {θ θ₁ η : ℝ}

def FirstData.LayerChoices (D : FirstData G I J B K d N p θ θ₁ η) (f : V → ℕ) (z a : ℝ) :=
  ∀ {U T : Type} [Fintype U] [Fintype T] (ι : V ↪ U)
      (M : Graph U T) (W R Y : Finset T),
    (∀ y, M.deg y = d) → Disjoint W R →
    (∀ y, (M.star Y y).card ≤ feeAt ι f y) →
    (∀ i, ∀ x ∈ D.high, M.edgeTo ((D.S i).map ι) (ι x) = G.edgeTo (D.S i) x) →
    (∀ v, z*d/4 - a ≤ ((available M R ∅ (D.high.map ι) (D.receivers.map ι) v).card:ℝ)) →
    ∃ A : ↥(D.high.map ι) → Finset T, Paid M W R Y (D.high.map ι) (D.receivers.map ι)
      (fun i => (D.S i).map ι) (feeAt ι f) d z η A

theorem protect_layers (N p : ℕ) (hp : 1 ≤ p) {θ θ₁ z β γ : ℝ}
    (tp : 0 < θ) (ts : θ ≤ 1) (up : 0 < θ₁) (us : θ₁ ≤ 1)
    (zp : 0 < z) (zs : z ≤ 1) (bp : 0 < β) (gp : 0 < γ) (a : ℝ) (ha : 6 ≤ a) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, FeeScale d N θ θ₁ z β γ a ∧
      ∀ {V E I J B K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
        [Fintype B] [Fintype K] {G : Graph V E} {η : ℝ}
        (D : FirstData G I J B K d N p θ θ₁ η), η ≤ 1 →
        ∃ F : Finset E, ∃ f : V → ℕ, D.Protected F f ∧ D.LayerChoices f z a := by
  obtain ⟨D₁,scale⟩ := fee_scale N tp up zp bp gp a ha
  obtain ⟨D₂,first⟩ := first_choice N p hp
  obtain ⟨D₃,second⟩ := replace_groups a ha z zp zs
  refine ⟨max D₁ (max D₂ D₃),?_⟩
  intro d hd
  obtain ⟨lo,hi⟩ := max_le_iff.mp hd
  obtain ⟨l,r⟩ := max_le_iff.mp hi
  have large := scale d lo
  refine ⟨large,?_⟩
  intro V E I J B K _ _ _ _ _ _ G η D es
  obtain ⟨F,f,fd⟩ := first d l D tp.le ts up.le us es large.hd large.logs large.cap
    large.he large.low large.core
  refine ⟨F,f,fd,?_⟩
  intro U T _ _ ι M W R Y reg dis charge link supply
  have single := feeAt_single ι f fd.single
  obtain ⟨A,moves,arrive,bud⟩ := second d r large.room M W R Y
    (D.high.map ι) (D.receivers.map ι) (feeAt ι f) (fun i => (D.S i).map ι) η
    reg dis (D.high_sep ι) es (D.targets ι) (D.part_sep ι)
    (fun i => by rw [card_map]; exact D.size i) charge single supply
    (D.largeWeighted ι f fd M link)
  exact ⟨A,moves,charge,single,arrive,bud⟩

end
end MultiTotal.Protect
