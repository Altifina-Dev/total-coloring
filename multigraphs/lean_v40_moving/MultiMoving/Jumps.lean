import MultiMoving.Support
import MultiPath.Labels
import TotalColoring.FlowPositive
import TotalColoring.FlowMoves

/-! A selected projected path can be realized using a fixed surviving
name at each unordered pair. Any jump without a surviving name is
a shortcut within one core. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.StoppedWalk TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V} {e : V → Option I}
    {d h n : ℕ} {u γ L g ε ρ : ℝ}

variable {T : Table (misses G U S) n} {μ : ℕ}
    (law : Shortcut.Mixed G R U S A B e u ρ T)
    (p : Data G R A B S d γ u L μ)

local notation "K" => extra A B (remain (actual G R u))

include law

theorem Mixed.simple (z : Zones A B S) (i : Index (misses G U S)) (a : Pick V n)
    (pos : 0 < T.law.atom i a) : (i.2.val :: Pick.tail a).Nodup := by
  obtain ⟨y,_ | r⟩ := a
  · have ne : i.2.val ≠ y := by
      intro eq
      exact law.off z i (y,none) pos rfl (eq ▸ (mem_filter.mp i.2.property).1)
    simp [Pick.tail,ne]
  exact (law.legal i.1 i.2.val y r pos).1.simple

include p

theorem Mixed.jump (i : Index (misses G U S)) (a : Pick V n)
    (pos : 0 < T.law.atom i a) {v w : V} (mv : Pick.jump i.2.val a v w) :
    0 < (reserve A B (actual G R u)) v w := by
  obtain ⟨y,_ | r⟩ := a
  · obtain ⟨b,hb,_,edge⟩ := (law.short_support i (y,none) pos rfl).2.2
    have low := actual_lower G R p.up.le hb edge
    have nn := extra_nonneg A B (remain (actual G R u))
      (fun x => sub_nonneg.mpr (p.base_kernel.row x))
    have pair : 0 < (reserve A B (actual G R u)) i.2.val y :=
      add_pos_of_pos_of_nonneg ((one_div_pos.mpr p.up).trans_le low) (nn _ _)
    rcases Pick.jump_none.mp mv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact pair
    rwa [p.rows.1.flip]
  have ok := (law.legal i.1 i.2.val y r pos).1
  exact Pick.jump_positive p.rows.1 ok.first ok.rest mv

theorem Mixed.shortcut (i : Index (misses G U S)) (a : Pick V n)
    (pos : 0 < T.law.atom i a) {v w : V} (mv : Pick.jump i.2.val a v w)
    (no : pick G R ∅ u (K) v w = none) :
    ∃ k, Link A B k v w := by
  have hit := law.jump p i a pos mv
  have valid := pick_valid G R ∅ u (K) (σ := 0) (z := 0) (by norm_num) v w
    (by simpa only [reserve,sdiff_empty,damped,zero_mul,sub_zero,one_smul] using hit)
  rw [no] at valid
  exact MultiTotal.Shortcut.support (show 0 < (K) v w from valid).ne'

theorem Mixed.actual_move (i : Index (misses G U S)) (a : Pick V n)
    (pos : 0 < T.law.atom i a) {v w : V} (mv : Pick.jump i.2.val a v w)
    (live : v ∈ S) : (pick G R ∅ u (K) v w).isSome := by
  cases eq : pick G R ∅ u (K) v w with
  | some => rfl
  | none =>
    obtain ⟨k,hk⟩ := law.shortcut p i a pos mv eq
    exact (p.zones.out v live k hk.start).elim

end
end MultiTotal.Shortcut
