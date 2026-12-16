import MultiMain.Families
import MultiMain.Input
import MultiMain.ActualWeights
import MultiMain.Geometry

/-! Supply the stage procedure with the actual bipartite padding
blocks. The normalized load is the sum of non-retained degrees on
the part divided by d². A new pair may only be added to a block
whose opposite part is different. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype E] (G : Graph V E) (P : Parts I V) {d N p : ℕ}

abbrev PairedIndex := { i // P.opposite i ≠ i }

def side (N d : ℕ) (b : Bool) (i : PairedIndex P) :=
  padSide (G.padEmbed P N d) (i.val,b)

def density (d : ℕ) (i : I) := (G.partLoad P i : ℝ) / (d:ℝ)^2

theorem density_eq (hd : 0 < d) (i : I) :
    (G.partLoad P i : ℝ) = density G P d i * (d:ℝ)^2 :=
  (div_mul_cancel₀ _ (by positivity : (d:ℝ)^2 ≠ 0)).symm

theorem density_bound {θ η : ℝ} (hd : 0 < d) (geom : G.Geometry P N d θ η)
    (i : PairedIndex P) : 0 ≤ density G P d i.val ∧ density G P d i.val ≤ η := by
  refine ⟨by unfold density; positivity,(div_le_iff₀ (by positivity : 0 < (d:ℝ)^2)).mpr ?_⟩
  rw [partLoad,Nat.cast_sum]
  exact geom.paired i.val i.property

variable [Fintype V] [Fintype I] [Fintype K] (Q : G.PadGraphs P N d)
    (X : K → Finset (G.PadVertex P N d))

theorem actual_input {θ η : ℝ} (hd : 2 ≤ d) (r : Ready N d)
    (bounds : G.PadBounds P N d) (geom : G.Geometry P N d θ η) (small : η ≤ 1)
    (reg : ∀ x, G.deg x = d) (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (host : ∀ v, (G.padHost P Q).deg v = d) (mu : (G.padHost P Q).mu ≤ 2)
    (size : ∀ k, (X k).card ≤ d) (few : ∀ x, (univ.filter fun k => x ∈ X k).card ≤ d^p) :
    Input (G.padHost P Q) univ (families G P Q X) (fun _ => univ.filter fun e => e.isLeft)
      (side G P N d true) (side G P N d false) (fun i => density G P d i.val) d N (p+3) := by
  have load (i) := (density_eq G P r.pos i).le
  have g := actual_pads G P Q r bounds reg pads load
    (fun i => family_side G P Q X i true) (fun i => family_side G P Q X i false)
  have both (i : PairedIndex P) := actual_weights G P Q r bounds reg i.val (load i.val)
  refine ⟨fun x => (host x).le,((G.padHost P Q).spanning_mu univ).trans mu,
    fun _ => subset_univ _,?_,?_,?_,?_,?_,family_size G P Q X r bounds host size⟩
  · exact ⟨fun i => g.left i.val,fun i => g.right i.val,
      fun _ _ h => g.sepL (fun e => h (Subtype.ext e)),
      fun _ _ h => g.sepZ (fun e => h (Subtype.ext e)),
      fun i j => g.sep i.val j.val,fun i => g.order i.val,fun i => g.offset i.val,
      fun i => g.size i.val,fun i => g.cross i.val,fun i => g.simple i.val,
      fun i => g.opposite i.val⟩
  · intro i
    have lim := density_bound G P r.pos geom i
    exact ⟨lim.1,lim.2.trans small⟩
  · intro i
    rw [whole_eq]
    exact (both i).1
  · intro i
    rw [whole_eq]
    exact (both i).2
  · intro x
    refine le_trans (le_of_eq ?_) (family_few G P Q X hd host few x)
    apply congrArg Finset.card
    ext S
    simp only [mem_filter]

end
end MultiTotal.Stage
