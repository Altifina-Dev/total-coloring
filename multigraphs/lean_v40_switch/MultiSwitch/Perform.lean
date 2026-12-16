import MultiSwitch.Swaps
import MultiSwitch.Issued
import MultiSwitch.Supply
import MultiRestore.Theorem

/-! The estimates at stage entry, the selected matchings and the
directed erasures suffice for all virtual exchanges. -/

namespace MultiTotal.Switch

open Finset Stage Restore TotalColoring.Split
open scoped Classical
noncomputable section

open Division Division.Frame

variable {V E I J C : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {W S A : Finset E} {p q k g N : ℕ} {P : Plan G J p} {T : Frame P C}
    {L Z : I → Finset V} {β : I → ℝ} {Q : V → Finset E} {j u : ℕ} {b η e γ a : ℝ}
    {B : I → Finset E} {M : Finset (Request V E)} {H : Finset (Finset V)}
    {F : Fin q → Finset E} {X Y : Finset (Finset E)}

set_option maxHeartbeats 600000 in
theorem perform (sel : T.Selection F k N H X Y) (supply : T.Supply A F k)
    (tr : T.Track A g j b e) (gr : T.Ground j b η)
    (legal : T.Legal A) (tol : e ≤ T.ε) (gp : 0 < g) (gd : g ≤ T.D)
    (start : γ*T.D/2 ≤ (g:ℝ)) (budget : (q:ℝ)+a ≤ (g:ℝ)/4)
    (tiny : 20*err T.D ≤ (g:ℝ)/20)
    (cover : A ⊆ W) (past : ∀ x, ((G.star (W \ T.A) x).card:ℝ) ≤ a)
    (stock : Stock G W S L Z) (pads : Pads G (A ∩ T.A) (P.X ∪ P.W) L Z B β M H T.D N)
    (pad : ∀ i, Z i ⊆ T.pad)
    (cross : ∀ i, ∀ z ∈ Z i, ∀ f ∈ G.star (T.A ∩ T.virtual) z, G.other z f ∈ L i)
    (simple : ∀ i, ∀ z ∈ Z i, Set.InjOn (G.other z) ↑(G.star (T.A ∩ T.virtual) z))
    (sc : Restore.Scale T.D N q T.μ g u γ) (sz : T.n = N*T.D)
    (bc : Bounds N T.D q T.μ γ)
    (one : ∀ x ∈ P.X ∪ P.W, {x} ∈ H) (all : tests G (P.X ∪ P.W) M T.D ⊆ H)
    (chosen : Chosen G (A \ univ.biUnion sel.kept) (A ∩ T.A) (P.X ∪ P.W) M
      (need G (P.X ∪ P.W) sel.kept) Q T.D N q T.μ γ)
    (reg : ∀ x ∈ P.X ∪ P.W, (G.star ((A \ univ.biUnion sel.kept) \ univ.biUnion Q) x).card +
      (incoming G Q x \ Q x).card = g-q) :
    let R := (A \ univ.biUnion sel.kept) \ univ.biUnion Q
    ∃ K U r, Switched G R W S (R ∩ (T.A ∩ T.virtual)) (P.X ∪ P.W) Q L Z β T.D q (g-q) γ K U r := by
  intro R
  have demand := selection_demand sel supply sc sz one all
  have sub : R ⊆ A := sdiff_subset.trans sdiff_subset
  have ad : a ≤ T.D := by
    linarith only [budget,Nat.cast_le (α := ℝ) |>.mpr gd,Nat.cast_nonneg (α := ℝ) g,
      Nat.cast_nonneg (α := ℝ) q]
  refine swaps stock pads chosen bc ?_ demand.point rfl reg inter_subset_left (sub.trans cover)
    (current_cap tr gr tol gp gd sub) (issued_cap gr ad past) ?_ ?_ ?_
  · intro Y hy ys
    rw [← sz]
    exact need_sum sel supply Y hy ys
  · intro i z hz
    have used := hit_count (fun i => (sel.good i).2) sel.separate z
    exact virtual_remain tr gr legal tol gp start budget tiny z (pad i hz) (earlier cover past z)
      (Nat.le.intro used) (erase_bound chosen.erase z (demand.point z))
  · intro i z hz f hf
    exact cross i z hz f (filter_subset_filter (G.Inc z) inter_subset_right hf)
  · intro i z hz
    apply (simple i z hz).mono
    exact fun _ hf => filter_subset_filter (G.Inc z) inter_subset_right hf

end
end MultiTotal.Switch
