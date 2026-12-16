import MultiIteration.Regular
import MultiIteration.Shores
import MultiIteration.Parts
import MultiIteration.Extras
import MultiSwitch.Pads

/-! All directed requests are fixed from the graph at entry. The
exceptional names are the original nonvirtual edges still available. -/

namespace MultiTotal.Iteration

open Finset Division Division.Frame Layers TotalColoring.Split
open scoped Classical
noncomputable section

open Restore

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}

omit [Fintype V] [DecidableEq V] in
theorem exception_sub (A : Finset E) (T : Frame P C) :
    A ∩ (T.A \ T.virtual) ⊆ A ∩ T.A :=
  inter_subset_inter (Subset.refl _) sdiff_subset

omit [Fintype V] in
theorem Shores.exception_volume (s : Shores T L Z w N) (A : Finset E) (i : I) :
    ((∑ x ∈ L i ∪ Z i, (G.star (A ∩ (T.A \ T.virtual)) x).card:ℕ):ℝ) ≤
      w i*(T.D:ℝ)^2+T.D := by
  refine le_trans (Nat.cast_le.mpr ?_) (s.volume i)
  exact sum_le_sum fun x _ => card_le_card (filter_subset_filter _ inter_subset_right)

variable [Fintype I] [Fintype J]

def tasks (T : Frame P C) (A : Finset E) (L Z : I → Finset V) (H : Finset (Finset V)) :=
  requests (A ∩ T.A) H (extras (A ∩ T.A) (T.layer T.A T.D).B L Z
    (fun _ => A ∩ (T.A \ T.virtual)))

theorem tasks_recv (T : Frame P C) (A : Finset E) (L Z : I → Finset V)
    {Y : Finset V} (h : Y ∈ H) : recv (A ∩ T.A) Y ∈ tasks T A L Z H :=
  requests_recv _ _ _ h

theorem tasks_group (T : Frame P C) (A : Finset E) (L Z : I → Finset V)
    (H : Finset (Finset V)) (i : J) :
    recv (A ∩ T.A) ((T.layer T.A T.D).B i) ∈ tasks T A L Z H :=
  requests_extra _ _ _ (extras_recv _ _ _ _ _ i)

theorem task_pads (A : Finset E) (s : Shores T L Z w N)
    (h : Regular P L Z H T.D N a) (pad : T.pad ⊆ P.X)
    {M : Finset (Finset V)} (sub : H ⊆ M) :
    Switch.Pads G (A ∩ T.A) (P.X ∪ P.W) L Z (fun _ => A ∩ (T.A \ T.virtual))
      w (tasks T A L Z H) M T.D N := by
  refine ⟨fun i => (s.left i).trans (pad.trans subset_union_left),
    fun i => (s.right i).trans (pad.trans subset_union_left),
    s.sepL,s.sepZ,s.sep,s.size,?_,s.order,s.offset,s.nonneg,s.small,?_,
    s.exception_volume A,fun i => sub (h.left i),fun i => sub (h.right i),
    fun i => tasks_recv _ _ _ _ (h.left i),fun i => tasks_recv _ _ _ _ (h.right i),
    fun i => requests_extra _ _ _ (extras_out _ _ _ _ _ i),
    fun i => requests_extra _ _ _ (extras_into _ _ _ _ _ i)⟩
  · intro i
    rw [mul_assoc]
    exact (s.high i).trans (Nat.mul_le_mul_right _ (by decide : 1001 ≤ 2002))
  · intro i f hf outside
    obtain ⟨ha,ht⟩ := mem_inter.mp hf
    exact s.opp i f ht (fun h' => outside (mem_inter.mpr ⟨ha,h'⟩))

end
end MultiTotal.Iteration
