import MultiFactors.Ground
import MultiFactors.Track

/-! Every short-side vertex retains enough of its original virtual
names. This uses the tracked virtual class at entry, and pays for
all earlier additions, selected edges and erasures there. -/

namespace MultiTotal.Switch

open Finset TotalColoring.Split
open scoped Classical
noncomputable section

open Division Division.Frame

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Z : Frame P C}
    {A M B : Finset E} {g j q : ℕ} {b η e γ a : ℝ}

theorem virtual_entry (tr : Z.Track A g j b e) (gr : Z.Ground j b η)
    (legal : Z.Legal A) (tol : e ≤ Z.ε) (gp : 0 < g) (x : V) (hx : x ∈ Z.pad) :
    0.975*g ≤ ((G.star (A ∩ Z.virtual) x).card:ℝ) := by
  obtain ⟨i,hi,ok⟩ := legal.virt x hx
  have est := (abs_le.mp (tr.classes x (Or.inl (gr.pad hx)) i)).1
  rw [hi,ok A (Subset.refl _)] at est
  have small : (Z.layer Z.A Z.D).δ ≤ 0.05 := by
    change 1/(20*(Z.μ:ℝ)) ≤ _
    have mp : (1:ℝ) ≤ Z.μ := by exact_mod_cast (show 1 ≤ Z.μ from gr.mp)
    rw [div_le_iff₀ (by linarith only [mp])]
    linarith only [mp]
  apply (le_div_iff₀ (Nat.cast_pos.mpr gp)).mp
  linarith only [est,tol,small,gr.large x hx,show 0 ≤ (1:ℝ)/Z.n by positivity]

theorem virtual_remain (tr : Z.Track A g j b e) (gr : Z.Ground j b η)
    (legal : Z.Legal A) (tol : e ≤ Z.ε) (gp : 0 < g)
    (start : γ*Z.D/2 ≤ (g:ℝ)) (budget : (q:ℝ)+a ≤ (g:ℝ)/4)
    (tiny : 20*err Z.D ≤ (g:ℝ)/20)
    (x : V) (hx : x ∈ Z.pad)
    (old : ((G.star (A \ Z.A) x).card:ℝ) ≤ a)
    (used : (G.star M x).card ≤ q) (lost : ((G.star B x).card:ℝ) ≤ 20*err Z.D) :
    γ*Z.D/3 ≤ ((G.star (((A \ M) \ B) ∩ (Z.A ∩ Z.virtual)) x).card:ℝ) := by
  let T := G.star (((A \ M) \ B) ∩ (Z.A ∩ Z.virtual)) x
  have cover : G.star (A ∩ Z.virtual) x ⊆ T ∪ G.star (A \ Z.A) x ∪ G.star M x ∪ G.star B x := by
    intro f hf
    obtain ⟨hit,inc⟩ := G.mem_star.mp hf
    obtain ⟨ha,hv⟩ := mem_inter.mp hit
    simp only [T,Graph.mem_star,mem_union,mem_inter,mem_sdiff]
    tauto
  have bound : (G.star (A ∩ Z.virtual) x).card ≤
      T.card + (G.star (A \ Z.A) x).card + (G.star M x).card + (G.star B x).card :=
    (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have raw := Nat.cast_le (α := ℝ) |>.mpr bound
  simp only [Nat.cast_add] at raw
  change _ ≤ (T.card:ℝ)
  linarith only [raw,virtual_entry tr gr legal tol gp x hx,old,
    Nat.cast_le (α := ℝ) |>.mpr used,lost,tiny,budget,start,Nat.cast_nonneg (α := ℝ) g]

end
end MultiTotal.Switch
