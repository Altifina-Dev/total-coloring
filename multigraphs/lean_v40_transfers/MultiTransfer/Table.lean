import MultiTransfer.Project
import MultiTransfer.Direct
import MultiStep.NarrowRoute
import TotalColoring.FlowMenu

/-! A single random choice at every missed live vertex of every
early color. Projection keeps all positive paths liftable to actual
names. Shortcuts are witnessed separately. -/

namespace MultiTotal.Walk

open Finset TotalColoring.StoppedWalk TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R F : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V} {e : V → Option I}
    {d h n : ℕ} {u γ L g ε ρ : ℝ}

def misses (G : Graph V E) (U : C → Finset E) (S : Finset V) (c : C) :=
  S.filter fun x => ¬(G.star (U c) x).Nonempty

def exceptional (G : Graph V E) (U : C → Finset E) (S : Finset V)
    (e : V → Option I) (c : C) (i : I) :=
  S.filter fun x => ¬(G.star (U c) x).Nonempty ∧ e x = some i

def Liftable (G : Graph V E) (R F : Finset E) (K : Matrix V V ℝ)
    (x : V) (r : PairRoute V n) : Prop :=
  ∃ lab : Labels E r, ∀ i, match lab i with
  | none => 0 < K (endpoints x r i).1 (endpoints x r i).2
  | some a => a ∈ R ∧ a ∉ F ∧ a ∈ G.bundle (endpoints x r i).1 (endpoints x r i).2

structure Mixed (G : Graph V E) (R F : Finset E) (U : C → Finset E)
    (S : Finset V) (A B : I → Finset V) (e : V → Option I) (u ρ : ℝ)
    (T : Table (misses G U S) n) : Prop where
  shortRow : ∀ c, T.direct c = direct G R F (U c) S A B e
  longRow : ∀ c, Allocated (starts G (U c) S e)
    (pairWeight (step A B (actual G R u)) (matchMatrix G (U c) A B) n)
    (T.long c) ρ
  legal : ∀ c x y r, 0 < T.long c x y r →
    let K := short A B (remain (actual G R u))
    Valid (starts G (U c) S e) (matchGood G (U c) S)
      (actual G (R \ F) u + K) (matchMatrix G (U c) A B) x y r ∧
    Liftable G R F K x r

theorem mix (one : ∀ c, SingleLaw G R F (U c) A B e ε u)
    (many : ∀ c, Routed G R F (U c) S A B u (starts G (U c) S e) γ L g h d) :
    ∃ T : Table (misses G U S) (flowLength γ L h),
      Mixed G R F U S A B e u (2048*g/(L*d)) T := by
  choose p hp using fun c => (many c).project
  let T : Table (misses G U S) (flowLength γ L h) :=
    { direct := fun c => direct G R F (U c) S A B e
      long := p
      first := fun c => direct_nn G R F (U c) S A B e
      second := fun c => (hp c).1.nn
      total := by
        intro c x hx
        obtain ⟨live,free⟩ := mem_filter.mp hx
        cases ex : e x with
        | none =>
          have off (y : V) : direct G R F (U c) S A B e x y = 0 := by
            apply direct_zero
            simp [ex]
          rw [sum_eq_zero (fun y _ => off y), zero_add]
          exact (hp c).1.row x (mem_filter.mpr ⟨live,free,ex⟩)
        | some i =>
          have out : x ∉ starts G (U c) S e := by simp [starts,ex]
          rw [(one c).row live free ex]
          simp only [(hp c).1.off x out, sum_const_zero, add_zero] }
  exact ⟨T,fun _ => rfl,fun c => (hp c).1,fun c => (hp c).2⟩

end
end MultiTotal.Walk
