import MultiMain.Transport
import MultiMain.Paired
import MultiMain.VirtualBlock
import MultiMain.RestoreChargesData

/-! Applying the charge tests on the host. A short neighbor and its
center have the same block. Only undersized ordinary blocks can receive
a replacement, so a short vertex in any other block is unaffected. -/

namespace MultiTotal.Protect

open Finset Graph Factor TotalColoring.Host TotalColoring.Reserve TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    {G : Graph V E} {P : Parts I V} {d N p j : ℕ} {Q : G.PadGraphs P N d}
    {X : K → Finset (G.PadVertex P N d)} {θ θ₁ η β τ : ℝ}
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))

private theorem same_filter {W : Type} {u v : W → Prop} {du : DecidablePred u} {dv : DecidablePred v}
    {Y : Finset W} (h : ∀ x, u x ↔ v x) : @Finset.filter W u du Y = @Finset.filter W v dv Y := by
  ext x
  simp only [mem_filter,h]

theorem host_conditions {s : Setting G P Q X p θ₁ η} {F : Finset E} {f : V → ℕ}
    (fd : (s.tests θ).Protected F f) (pair : PairedFee P d η f)
    (away : ∀ k, ∀ x ∈ X k, x ∉ (G.pruneLayout pads).short) :
    Conditions (G.pruneLayout pads) ((high P d G θ).map (orig G P N d))
      ((receivers P d).map (orig G P N d)) (feeAt (orig G P N d) f)
      d N θ θ₁ η (regionNeighbors G P Q) (padSet (G.padEmbed P N d)) X
      (fun i => P.opposite i ≠ i) (underPart P d) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,away,exceptional_sum fd⟩
  · intro y
    exact ⟨_, fun x hx hs => G.short_neighbor_block P Q pads y x (mem_filter.mp hx).1 hs⟩
  · intro y
    rw [fee_preimage]
    refine Eq.trans_le (congrArg (fun T => ∑ x ∈ T, (f x:ℝ)) ?_) (fd.low y)
    refine Eq.trans ?_ (low_region G P Q θ y)
    exact congrArg (originals (orig G P N d)) (same_filter (fun _ => Iff.rfl))
  · intro y
    rw [fee_preimage]
    refine Eq.trans_le (congrArg (fun T => ∑ x ∈ T, (f x:ℝ)) ?_) (fd.core y)
    refine Eq.trans ?_ (under_region G P Q y)
    exact congrArg (originals (orig G P N d)) (same_filter (fun _ => Iff.rfl))
  · intro i hi x hx _ y hy same
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    obtain ⟨t,fix,small,hit⟩ := (receivers_iff P d v).mp hv
    have eq : some t = some i :=
      (block_original G P N d hit).symm.trans (same.trans ((block_pad G P x i).mp hx))
    have valid : underPart P d i := Option.some.inj eq ▸ (show underPart P d t from ⟨fix,small⟩)
    exact hi.elim (fun h => h valid.1) (fun h => h valid)
  · intro i _
    exact ⟨some i,fun x hx _ => (block_pad G P x i).mp hx⟩
  · intro i hi
    rw [fee_preimage,pad_orig]
    rcases hi with h | h
    · exact pair i h
    · simpa [Setting.tests,h] using fd.pad i
  · intro i _ h
    rw [fee_preimage,pad_orig]
    simpa [Setting.tests,h] using fd.pad i

end
end MultiTotal.Protect
