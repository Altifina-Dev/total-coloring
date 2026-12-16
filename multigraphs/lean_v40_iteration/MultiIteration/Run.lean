import MultiIteration.Effect

/-! A record of all choices, indexed by the remaining number of
matchings and the number of stages. Each successor uses enlarged
vertex and edge types and has its own new supply of unused pairs. -/

namespace MultiTotal.Iteration

open Finset Division Division.Frame Layers TotalColoring.Split
open scoped Classical
noncomputable section

open Switch
open TotalColoring.Restore (Copies)

inductive Run (p N j a l : ℕ) (b η z : ℝ) :
    ∀ {V E I J C : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
      [DecidableEq V] [DecidableEq E] [DecidableEq J] {G : Graph V E} {P : Plan G J p},
      Frame P C → (I → Finset V) → (I → Finset V) → (I → ℝ) → Finset (Finset V) →
      Finset E → Finset E → Finset E → ℕ → ℕ → ℕ → ℕ → Prop
  | last {V E I J C : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
      [DecidableEq V] [DecidableEq E] [DecidableEq J] {G : Graph V E} {P : Plan G J p} {T : Frame P C}
      {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
      {g i t k : ℕ}
      (u : Working T L Z A O S g i j l N b η z)
      (gr : T.Ground j b η) (sz : T.n = N*T.D)
      (regular : Regular P L Z H T.D N a) (shores : Shores T L Z w N)
      (short : t ≤ 2^l) (x : Batch T A L Z H N j t k b) :
      Run p N j a l b η z T L Z w H A O S g i t 1
  | more {V E I J C : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
      [DecidableEq V] [DecidableEq E] [DecidableEq J] {G : Graph V E} {P : Plan G J p} {T : Frame P C}
      {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
      {g i t k : ℕ} {m : ℕ} [NeZero T.D]
      (u : Working T L Z A O S g i j l N b η z)
      (gr : T.Ground j b η) (sz : T.n = N*T.D)
      (regular : Regular P L Z H T.D N a) (shores : Shores T L Z w N)
      (long : 2^l < t) (x : Batch T A L Z H N j (2^l) k b)
      (Q : V → Finset E) (K U : Finset E) (r : V → ℕ)
      (c : Effect T L Z w A O S H g j l N k b z x Q K U r)
      (idx : V → Option (Fin p))
      (tail :
        let R := (A \ univ.biUnion x.sel.kept) \ univ.biUnion Q
        let M := artificial T.D r
        let T' := enlarge T M idx
        let A' := active (Copies T.D) ((R \ K) ∪ U) (univ : Finset (JoinName T.D r))
        let S' := Layers.copies (Copies T.D) (JoinName T.D r) (S \ U)
        let O' := active (Copies T.D) (O ∪ U) (univ : Finset (JoinName T.D r))
        let L' := fun ki : Copies T.D × I => (L ki.2).map (put ki.1)
        let Z' := fun ki : Copies T.D × I => (Z ki.2).map (put ki.1)
        Run p N j a l b η z T' L' Z' (fun ki => w ki.2) (repeatTests (Copies T.D) H)
          A' O' S' (g-2^l) (i+1) (t-2^l) m) :
      Run p N j a l b η z T L Z w H A O S g i t (m+1)

end
end MultiTotal.Iteration
