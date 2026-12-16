import MultiProjection.Data
import MultiIteration.Batch
import MultiIteration.GroupMiss

/-! Unrestricted estimates for one batch, with its private pairs.
The regular vertices see no private names. -/

namespace MultiTotal.Projection

open Finset Division Division.Frame Layers TotalColoring.Split Iteration
open scoped Classical
noncomputable section

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    {t s : ℕ} {δ : ℝ} {M : Fin t → Finset E} {D : Fin t → Finset (V × V)}
    [Fintype E] [Fintype J] [DecidableEq J] [Fintype I] {k : ℕ}
    (x : Batch T A L Z H N j t k b)

theorem first_pack (S : Finset E) : Pack T A S x.sel.kept (pairs x.sel) :=
  ⟨fun c => ((x.sel.good c).1.trans (x.supply.sub c)).trans subset_union_left,
    x.sel.separate,pair_bound x.sel,pairs_spec x.sel⟩

theorem first_slots (dis : Disjoint A S) (y : V) : used G x.sel.kept S y = 0 := by
  apply sum_eq_zero
  intro c _
  have sub := (x.sel.good c).1.trans (x.supply.sub c)
  rw [disjoint_iff_inter_eq_empty.mp (dis.mono_left sub)]
  simp [Graph.star]

theorem first_loss (Y : Finset V) :
    missing G x.sel.kept (pairs x.sel) Y = pooledLoss x.sel Y :=
  sum_congr rfl fun c _ => auxiliary_losses x.sel c Y

theorem first_regular (h : Regular P L Z H T.D N a) (Y : Finset V) (hy : Y ∈ H) :
    |missing G x.sel.kept (pairs x.sel) Y - t*((Y.card:ℝ)/T.n)| ≤ 17*err T.D := by
  rw [first_loss]
  have sub := (h.sets _ hy).1
  have bound := pooledLoss_close x.sel (complete_sub T A L Z H hy)
  have eq : Rounding.goal (fun c => (x.sel.law c).m) Y = t*((Y.card:ℝ)/T.n) := by
    unfold Rounding.goal
    have reg : ∀ c, Y ⊆ (T.layers x.F k c).M := fun _ => sub
    rw [sum_congr rfl (fun c _ => Distribution.Layer.regular_miss
      (P := T.layers x.F k c) (x.sel.law c).assigned (reg c))]
    change (∑ _ : Fin t, (Y.card:ℝ)/T.n) = _
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  rw [eq] at bound
  exact bound

theorem first_side (h : Regular P L Z H T.D N a) (i : I) :
    |(missing G x.sel.kept (pairs x.sel) (L i) - t*(((L i).card:ℝ)/T.n)) -
      (missing G x.sel.kept (pairs x.sel) (Z i) - t*(((Z i).card:ℝ)/T.n))| ≤ 34*err T.D :=
  (abs_sub _ _).trans ((add_le_add (first_regular x h _ (h.left i))
    (first_regular x h _ (h.right i))).trans_eq (by ring))

theorem first_total (i : J) :
    |missing G x.sel.kept (pairs x.sel) (part P i true) +
      missing G x.sel.kept (pairs x.sel) (part P i false) -
        t*(1.25*(T.size i:ℝ)/T.D)| ≤ 34*err T.D := by
  rw [first_loss,first_loss]
  exact group_miss x.sel x.supply i (complete_part T A L Z H i true)
    (complete_part T A L Z H i false)

theorem first_gap (gr : T.Ground j b η) (i : J) (ne : (part P i false).Nonempty) :
    |missing G x.sel.kept (pairs x.sel) (part P i true) -
      missing G x.sel.kept (pairs x.sel) (part P i false)| ≤
        t*(b+T.ε+2*η) + 34*err T.D := by
  rw [first_loss,first_loss]
  exact group_gap x.sel x.tracks gr i ne (complete_part T A L Z H i true)
    (complete_part T A L Z H i false)

end
end MultiTotal.Projection
