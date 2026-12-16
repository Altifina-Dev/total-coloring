import MultiTransfer.Support
import MultiPath.Labels
import TotalColoring.FlowPositive
import TotalColoring.FlowMoves

/-! A selected projected path can be realized using a fixed surviving
name at each unordered pair. Any jump without a surviving name is
a shortcut within a paired core. -/

namespace MultiTotal.Walk

open Finset TotalColoring.StoppedWalk TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R F : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V} {e : V → Option I}
    {d h n : ℕ} {u γ L g ε ρ : ℝ}

variable {T : Table (misses G U S) n} {D : V → ℝ} {N η t l : ℝ}
    (law : Mixed G R F U S A B e u ρ T)
    (p : ReserveData G R D A B S d N γ η u t l)

local notation "K" => short A B (remain (actual G R u))

theorem ReserveData.cleaned (F : Finset E) (data : ReserveData G R D A B S d N γ η u t l) :
    Kernel (actual G (R \ F) u + (K)) := by
  have mono := actual_mono G data.scale.up.le (sdiff_subset : R \ F ⊆ R)
  have nn := short_nonneg A B (remain (actual G R u))
    (fun x => sub_nonneg.mpr (data.kbase.row x))
  refine ⟨?_,?_,?_⟩
  · intro x y
    exact add_nonneg (actual_nonneg G _ data.scale.up.le x y) (nn x y)
  · rw [Matrix.transpose_add, actual_sym, short_sym]
  · intro x
    exact (sum_le_sum fun y _ => add_le_add (mono x y) (le_refl ((K) x y))).trans (data.loss.1.row x)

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
    0 < (actual G (R \ F) u + (K)) v w := by
  obtain ⟨y,_ | r⟩ := a
  · obtain ⟨b,hb,hf,edge⟩ := (law.short_support i (y,none) pos rfl).2.2
    have low := actual_lower G (R \ F) p.scale.up.le (mem_sdiff.mpr ⟨hb,hf⟩) edge
    have nn := short_nonneg A B (remain (actual G R u))
      (fun x => sub_nonneg.mpr (p.kbase.row x))
    have pair : 0 < (actual G (R \ F) u + (K)) i.2.val y :=
      add_pos_of_pos_of_nonneg ((one_div_pos.mpr p.scale.up).trans_le low) (nn _ _)
    rcases Pick.jump_none.mp mv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact pair
    rwa [(p.cleaned F).flip]
  have ok := (law.legal i.1 i.2.val y r pos).1
  exact Pick.jump_positive (p.cleaned F) ok.first ok.rest mv

theorem Mixed.shortcut (i : Index (misses G U S)) (a : Pick V n)
    (pos : 0 < T.law.atom i a) {v w : V} (mv : Pick.jump i.2.val a v w)
    (no : pick G R F u (K) v w = none) :
    ∃ k, (v ∈ A k ∧ w ∈ B k) ∨ (v ∈ B k ∧ w ∈ A k) := by
  have hit := law.jump p i a pos mv
  have valid := pick_valid G R F u (K) (σ := 0) (z := 0) (by norm_num) v w
    (by simpa only [damped,zero_mul,sub_zero,one_smul] using hit)
  rw [no] at valid
  exact MultiTotal.Walk.short_support A B _ (show 0 < (K) v w from valid).ne'

theorem Mixed.actual_move (i : Index (misses G U S)) (a : Pick V n)
    (pos : 0 < T.law.atom i a) {v w : V} (mv : Pick.jump i.2.val a v w)
    (live : v ∈ S) : (pick G R F u (K) v w).isSome := by
  cases eq : pick G R F u (K) v w with
  | some => rfl
  | none =>
    obtain ⟨k,⟨hv,_⟩|⟨hv,_⟩⟩ := law.shortcut p i a pos mv eq
    · exact (p.zones.out v live k (mem_union_left _ hv)).elim
    exact (p.zones.out v live k (mem_union_right _ hv)).elim

end
end MultiTotal.Walk
