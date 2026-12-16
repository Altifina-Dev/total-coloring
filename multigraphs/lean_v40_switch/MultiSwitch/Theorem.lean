import MultiSwitch.Next
import MultiSwitch.Perform

/-! Obtain directed erasures and virtual switches from the same
selection. The remaining deficits are zero outside the regular
vertices and small enough for Switched.next. -/

namespace MultiTotal.Switch

open Finset Stage Restore TotalColoring.Split
open scoped Classical
noncomputable section

open Division Division.Frame

variable {V E I J C : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {W S A : Finset E} {p q k g N : ℕ} {P : Plan G J p} {T : Frame P C}
    {L Z : I → Finset V} {β : I → ℝ} {j u : ℕ} {b η e γ a : ℝ}
    {B : I → Finset E} {M : Finset (Request V E)} {H : Finset (Finset V)}
    {F : Fin q → Finset E} {X Y : Finset (Finset E)}

set_option maxHeartbeats 600000 in
theorem after_selection (sel : T.Selection F k N H X Y) (supply : T.Supply A F k)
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
    (fam : Family G (A ∩ T.A) (P.X ∪ P.W) M T.D N T.μ g u)
    (qg : q ≤ g) :
    let A' := A \ univ.biUnion sel.kept
    ∃ Q K U r,
      let R := A' \ univ.biUnion Q
      Chosen G A' (A ∩ T.A) (P.X ∪ P.W) M (need G (P.X ∪ P.W) sel.kept) Q T.D N q T.μ γ ∧
        univ.biUnion Q ⊆ A' ∩ (A ∩ T.A) ∧
        (∀ x, ((G.star (univ.biUnion Q) x).card:ℝ) ≤ 20*err T.D) ∧
        Switched G R W S (R ∩ (T.A ∩ T.virtual)) (P.X ∪ P.W) Q L Z β T.D q (g-q) γ K U r ∧
        ∀ x, r x ≤ T.D := by
  intro A'
  have few (x : V) (_ : x ∈ P.X ∪ P.W) : ((G.star (A \ (A ∩ T.A)) x).card:ℝ) ≤ a := by
    have eq : A \ (A ∩ T.A) = A \ T.A := by ext f; simp
    rw [eq]
    exact earlier cover past x
  obtain ⟨Q,chosen,sub,cost,reg⟩ :=
    delete_after_stage sel supply sc sz fam one all
      (fun x hx => tr.regular x (mem_union.mp hx)) few qg budget
  obtain ⟨K,U,r,s⟩ := perform sel supply tr gr legal tol gp gd start budget tiny
    cover past stock pads pad cross simple sc sz bc one all chosen reg
  refine ⟨Q,K,U,r,chosen,sub,cost,s,s.bound chosen.erase ?_⟩
  linarith only [tiny,Nat.cast_le (α := ℝ) |>.mpr gd,Nat.cast_nonneg (α := ℝ) g]

end
end MultiTotal.Switch
