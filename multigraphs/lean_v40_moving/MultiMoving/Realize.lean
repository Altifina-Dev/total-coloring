import MultiTransfer.Discrepancy
import MultiMoving.After
import MultiMoving.Before
import MultiTransfer.InsertLive
import MultiTransfer.CoreTotal

/-! Simultaneous realization on the original named matchings.
Only surviving reserve names are added. The sign calculation bounds
the changes both per color and over all colors. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.StoppedWalk TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V} {e : V → Option I}
    {d h n : ℕ} {u γ L g ε ρ : ℝ}

variable [Fintype C]

structure Swaps (G : Graph V E) (R : Finset E) (U : C → Finset E)
    (S : Finset V) (A B : I → Finset V) (u : ℝ)
    (x : Index (misses G U S) → Pick V n) (Y : C → Finset E)
    (d : ℕ) (κ g : ℝ) : Prop where
  names : Y = switched G U (used x)
    (inserted G R ∅ u (extra A B (remain (actual G R u))) x)
  data : SwitchData G U (used x) (inserted G R ∅ u (extra A B (remain (actual G R u))) x)
  simple : ∀ i, (track x i).Nodup
  matchings : ∀ c, G.Matching (Y c)
  separate : Pairwise fun i j => Disjoint (Y i) (Y j)
  allowed : ∀ c, Y c ⊆ U c ∪ R
  outside : ∀ c v, v ∉ used x c → G.star (Y c) v = G.star (U c) v
  missed : ∀ c v, v ∈ S → (¬(G.star (Y c) v).Nonempty ↔ v ∈ ends S x c)
  perColor : ∀ k, (B k).Nonempty → ∀ c, |discrepancy G (Y c) (A k) (B k) - discrepancy G (U c) (A k) (B k)| ≤
    (10+2*g)*⌈width (A k) (B k) / d⌉₊
  total : ∀ k, (B k).Nonempty → (∑ c, |discrepancy G (Y c) (A k) (B k) -
    discrepancy G (U c) (A k) (B k)|) ≤ κ * width (A k) (B k)

variable {T : Table (misses G U S) n} {μ : ℕ} {κ : ℝ} {near : V → V → Prop}

local notation "K" => extra A B (remain (actual G R u))

set_option maxHeartbeats 1400000 in
theorem Mixed.realize (law : Shortcut.Mixed G R U S A B e u ρ T)
    (p : Data G R A B S d γ u L μ)
    (hm : ∀ c, G.Matching (U c)) (dis : Pairwise fun i j => Disjoint (U i) (U j))
    (avoid : ∀ c, Disjoint (U c) R)
    (x : Index (misses G U S) → Pick V n)
    (pos : ∀ i, 0 < T.law.atom i (x i))
    (safe : ∀ i j, i ≠ j → ¬conflict S near i (x i) j (x j))
    (counts : TerminalCounts A B d κ g x) :
    ∃ Y, Shortcut.Swaps G R U S A B u x Y d κ g := by
  have simple (i) : (track x i).Nodup := law.simple p.zones i _ (pos i)
  have data := inserted_switch G R ∅ u (K) x simple safe U hm dis (by simpa only [union_empty] using avoid) (law.closed hm x pos)
  have inc (i) (v w : V) (mv : moves x i v w) (live : v ∈ S) :=
    law.actual_move p i _ (pos i) mv live
  have cost (k) (pair : (B k).Nonempty) := data.cost (A k) (B k) safe (law.before p.zones hm x pos simple k pair)
    (law.after p x pos simple safe k pair)
  refine ⟨_,rfl,data,simple,data.matching,data.pairwise,?_,fun _ _ out => data.outside out,
    inserted_misses G R ∅ u (K) x simple safe inc data
      (fun _ _ live miss => mem_filter.mpr ⟨live,miss⟩),
    fun k pair c => (cost k pair c).trans ((counts k).1 c),
    fun k pair => (sum_le_sum fun c _ => cost k pair c).trans (counts k).2⟩
  intro c b hb
  simp only [switched, mem_union, mem_filter] at hb
  exact mem_union.mpr (hb.imp And.left (fun h => sdiff_subset (inserted_subset G R ∅ u (K) x c h)))

end
end MultiTotal.Shortcut
