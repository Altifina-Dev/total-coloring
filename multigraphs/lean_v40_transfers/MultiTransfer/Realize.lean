import MultiTransfer.Discrepancy
import MultiTransfer.After
import MultiTransfer.Before
import MultiTransfer.InsertLive
import MultiTransfer.CoreTotal

/-! Simultaneous realization on the original named matchings.
Only surviving reserve names are added. The sign calculation bounds
the changes both per color and over all colors. -/

namespace MultiTotal.Walk

open Finset TotalColoring.StoppedWalk TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R F : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V} {e : V → Option I}
    {d h n : ℕ} {u γ L g ε ρ : ℝ}

variable [Fintype C]

structure Swaps (G : Graph V E) (R F : Finset E) (U : C → Finset E)
    (S : Finset V) (A B : I → Finset V) (u : ℝ)
    (x : Index (misses G U S) → Pick V n) (Y : C → Finset E)
    (d : ℕ) (κ g : ℝ) : Prop where
  names : Y = switched G U (used x)
    (inserted G R F u (short A B (remain (actual G R u))) x)
  simple : ∀ i, (track x i).Nodup
  matchings : ∀ c, G.Matching (Y c)
  separate : Pairwise fun i j => Disjoint (Y i) (Y j)
  allowed : ∀ c, Y c ⊆ U c ∪ (R \ F)
  outside : ∀ c v, v ∉ used x c → G.star (Y c) v = G.star (U c) v
  missed : ∀ c v, v ∈ S → (¬(G.star (Y c) v).Nonempty ↔ v ∈ ends S x c)
  perColor : ∀ k c, |discrepancy G (Y c) (A k) (B k) - discrepancy G (U c) (A k) (B k)| ≤
    (10+2*g)*⌈width (A k) (B k) / d⌉₊
  total : ∀ k, (∑ c, |discrepancy G (Y c) (A k) (B k) -
    discrepancy G (U c) (A k) (B k)|) ≤ κ * width (A k) (B k)

variable {T : Table (misses G U S) n} {D : V → ℝ} {N η t l κ : ℝ} {near : V → V → Prop}

local notation "K" => short A B (remain (actual G R u))

set_option maxHeartbeats 1400000 in
theorem Mixed.realize (law : Mixed G R F U S A B e u ρ T)
    (p : ReserveData G R D A B S d N γ η u t l)
    (hm : ∀ c, G.Matching (U c)) (dis : Pairwise fun i j => Disjoint (U i) (U j))
    (avoid : ∀ c, Disjoint (U c) (R ∪ F))
    (x : Index (misses G U S) → Pick V n)
    (pos : ∀ i, 0 < T.law.atom i (x i))
    (safe : ∀ i j, i ≠ j → ¬conflict S near i (x i) j (x j))
    (counts : TerminalCounts A B d κ g x) :
    ∃ Y, Swaps G R F U S A B u x Y d κ g := by
  have simple (i) : (track x i).Nodup := law.simple p.zones i _ (pos i)
  have data := inserted_switch G R F u (K) x simple safe U hm dis avoid (law.closed hm x pos)
  have inc (i) (v w : V) (mv : moves x i v w) (live : v ∈ S) :=
    law.actual_move p i _ (pos i) mv live
  have cost (k) := data.cost (A k) (B k) safe (law.before p.zones hm x pos simple k)
    (law.after p x pos simple safe k)
  refine ⟨_,rfl,simple,data.matching,data.pairwise,?_,fun _ _ out => data.outside out,
    inserted_misses G R F u (K) x simple safe inc data
      (fun _ _ live miss => mem_filter.mpr ⟨live,miss⟩),
    fun k c => (cost k c).trans ((counts k).1 c),
    fun k => (sum_le_sum fun c _ => cost k c).trans (counts k).2⟩
  intro c b hb
  simp only [switched, mem_union, mem_filter] at hb
  exact mem_union.mpr (hb.imp And.left (fun h => inserted_subset G R F u (K) x c h))

end
end MultiTotal.Walk
