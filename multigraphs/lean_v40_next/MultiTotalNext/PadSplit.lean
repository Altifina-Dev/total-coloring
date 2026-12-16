import MultiTotalNext.PadShore
import MultiTotalNext.PadOdd
import MultiTotalNext.PadLayers
import MultiTotalNext.RoundSplit

/-!
## Lemma 7.5 for the padded multigraph

Choose the incidence labels and the tests on the actual host. Retain
the full regular factors for subsequent matching choices and the
restricted estimates on the original names in each copy.
-/

namespace MultiTotal

open Finset TotalColoring.Host TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

namespace PadClasses

variable {V E I : Type} [Fintype E] [Fintype I] [DecidableEq E] {G : Graph V E}
    {C : PadClasses G I} {d n j k h : ℕ} {τ : ℝ} {lab : V → E → Label τ} {R H : Finset E}

theorem Refines.reserve (ref : C.Refines τ d lab) (split : OnOriginal G R H lab d n j k h)
    {x : V} (hx : C.exterior x) {i : I} (hi : i ∈ C.heavy τ d x) :
    |((R ∩ C.shore x i).card : ℝ) - share j * (C.shore x i).card| ≤ 6 := by
  rcases (C.shore x i).eq_empty_or_nonempty with none | ⟨e, he⟩
  · simp [none]
  have bound := split.classes x (lab x e)
  rw [ref.count hx hi he, ref.count hx hi he, univ_inter] at bound
  exact bound

end PadClasses

namespace Graph

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {X Z : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Z i)]

def PadSplit (G : Graph V E) (A : ∀ i, (X i ⊕ Z i) ↪ V)
    {τ : ℝ} (lab : V → E → PadClasses.Label τ) (N d j : ℕ) (β : ℝ) : Prop :=
  (Even d → ∃ R H k h, Factors G univ R H lab d (N * d) j k h β ∧
    OnOriginal G R H lab d (N * d) j k h) ∧
  (Odd d → ∃ M B Y R H k h,
    G.PadDeletion A N d M B Y ∧
    (doubleHost G).mu ≤ 2 ∧
    (∀ x, ((doubleHost G).star (layers (univ \ (M ∪ B)) Y) x).card = d - 1) ∧
    Copies (doubleHost G) Prod.snd (layers (univ \ (M ∪ B)) Y) (layers univ ∅) ∧
    Factors (doubleHost G) (layers (univ \ (M ∪ B)) Y) R H
      (copyLab lab (false, none)) d (N * d) j k h β ∧
    ∀ i : Bool, OnOriginal G (layerPart R i) (layerPart H i) lab d (N * d) j k h)

/-- The label bound is uniform across all hosts. Use τ = θ₁γ₁. -/
theorem split_padded (τ : ℝ) (hp : 0 < τ) (j N : ℕ) (hj : 2 ≤ j) (np : 0 < N)
    (β : ℝ) (bp : 0 < β) (le : β ≤ 1) :
    (Fintype.card (PadClasses.Label τ) : ℝ) ≤ 400 / τ + 4 ∧
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
      (G : Graph V E) (P : Parts I V) (J : G.PadGraphs P N d) (small : I → Prop),
      (∀ i, PadSpec N d (G.padDemand P N d i) (J i)) →
      (∀ x, (G.padHost P J).deg x = d) → (G.padHost P J).mu ≤ 2 →
      (G.padHost P J).HostGap d N β →
      ∃ lab, (G.hostClasses P J small).Refines τ d lab ∧
        (G.padHost P J).PadSplit (G.padEmbed P N d) lab N d j β := by
  obtain ⟨D, split⟩ := split_host (PadClasses.Label τ) j hj N np β bp le
  refine ⟨PadClasses.label_size hp, max D 2, ?_⟩
  intro d hd V E I _ _ _ G P J small pads reg mu gap
  let K := G.padHost P J
  let A := G.padEmbed P N d
  obtain ⟨low, two⟩ := max_le_iff.mp hd
  obtain ⟨dp, even, odd⟩ := split d low K reg mu gap
  obtain ⟨lab, ref⟩ := (G.hostClasses P J small).labels hp dp (fun x => (reg x).le)
  refine ⟨lab, ref, ?_, ?_⟩
  · intro parity
    obtain ⟨R, H, k, h, data⟩ := even parity lab
    exact ⟨R, H, k, h, data, data.on_original K⟩
  intro parity
  obtain ⟨M, B, Y, m, b, dis, loss, tests, few, mult, regular, copies, choose⟩ :=
    odd parity (K.padTests A)
      (K.padTests_size A np reg (fun i => (pads i).order))
      (K.padTests_load A (G.padEmbed_sep P N d) reg two) (K.padTests_nbr A)
  obtain ⟨R, H, k, h, data⟩ := choose (copyLab lab (false, none))
  have deletion : K.PadDeletion A N d M B Y := by
    refine ⟨m, b, dis, loss, ?_, ?_,
      fun i => tests _ (K.padTests_whole A i), fun p => tests _ (K.padTests_side A p)⟩
    · intro x
      exact few _ (K.padTests_nbr A x)
        ((Nat.le_add_right _ _).trans ((K.neighbor_load x).trans (reg x).le))
    · intro x
      exact few _ (K.padTests_twin A x)
        ((Nat.le_add_left _ _).trans ((K.neighbor_load x).trans (reg x).le))
  exact ⟨M, B, Y, R, H, k, h, deletion, mult, regular, copies, data,
    data.on_layer K copies dp hj⟩

end Graph
end
end MultiTotal
