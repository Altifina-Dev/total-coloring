import MultiMain.Classes
import MultiMain.DoubleInput
import MultiMain.PriorBounded

/-! Run every stage on the actual restoration supplied by the
protection argument. In odd degree this is one construction on
two layers with one common set of protected original names. -/

namespace MultiTotal.Protect.Prior

open Finset Factor Stage TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E C I B J U K O : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {X' Z : C → Type} [∀ i, Fintype (X' i)] [∀ i, Fintype (Z i)] {τ : ℝ}
    {G : Graph V E} {emb : ∀ i, (X' i ⊕ Z i) ↪ V} {lab : V → E → PadClasses.Label τ}
    {d N j : ℕ} [NeZero d] {β : ℝ} (s : Prior G emb lab N d j β)
    (F : Finset E) (H L : Finset V) (S : I → Finset V) (f : V → ℕ)
    (θ θ₁ γ η : ℝ) (D : PadLayout G B) (Y : J → Finset V) (P : U → Finset V)
    (X : K → Finset V) (paired : U → Prop)

def Staged (A : Bool → ↥H → Finset E) (T : Finset (Finset V)) (M Q : O → Finset V)
    (a : O → ℝ) (r : ℕ) : Prop :=
  match s with
  | .even _ R W _ h _ _ =>
    (∀ i, A i = A false) ∧
    ∃ m : Restoration D W R F H L S f d N h (θ*γ) η β (A false),
      Bounds m.q d N θ θ₁ γ η Y P X paired ∧
      Classes G (surviving W F (A false) m.removed) ((R \ incoming H (A false)) ∪ F)
        T M Q a m.q d N r γ
  | .odd _ _ _ _ R W _ h _ _ _ _ _ _ =>
    (∀ i, Paid G (layerPart W i) (layerPart R i) F H L S f d (θ*γ) η (A i)) ∧
    ∃ m : LayerRestoration G D W R F H L S f d N h (θ*γ) η β A,
      (∀ i, Bounds (fun x => m.q (x,i)) d N θ θ₁ γ η Y P X paired) ∧
      Classes (doubleHost G)
        (surviving W (layerEdges (fun _ => F)) (layerMoves A) m.removed)
        ((R \ incoming (H ×ˢ univ) (layerMoves A)) ∪ layerEdges (fun _ => F))
        (both T) (fun z : Bool × O => M z.2 ×ˢ {z.1})
        (fun z => Q z.2 ×ˢ {z.1}) (fun z => a z.2) m.q d N r γ

variable {s F H L S f θ θ₁ γ η D Y P X paired} {A : Bool → ↥H → Finset E}
    [Fintype O] {T : Finset (Finset V)} {M Q : O → Finset V} {a : O → ℝ}
    {u p r t : ℕ} {names : O → Finset E}

theorem Realized.stages (ok : s.Realized F H L S f θ θ₁ (4*share j) η D Y P X paired A)
    (sch : Schedule d N u (p+3) θ (4*share j) β)
    (late : 4*share j*d ≤ t) (split : r + t = d + 2)
    (hd : 2 ≤ d) (reg : ∀ x, G.deg x = d) (mu : G.mu ≤ 2)
    (info : Input G univ T names M Q a d N p) :
    s.Staged F H L S f θ θ₁ (4*share j) η D Y P X paired A T M Q a r := by
  cases s with
  | even _ _ _ _ _ full _ =>
    obtain ⟨eq,m,bounds⟩ := ok
    refine ⟨eq,m,bounds,early_classes sch full.degrees late split m hd
      (fun x => (reg x).le.trans (Nat.le_succ _)) ?_ info⟩
    intro x
    simp [Graph.star]
  | odd _ _ _ _ _ _ _ _ _ _ _ _ full _ =>
    obtain ⟨paid,m,bounds⟩ := ok
    exact ⟨paid,m,bounds,early_classes sch full.degrees late split m hd
      (double_degree G reg) (double_extra G) (info.doubled mu)⟩

end
end MultiTotal.Protect.Prior
