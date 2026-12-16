import MultiInputs.Double
import MultiInputs.Scale
import MultiRestriction.Theorem
import MultiEntry.Reserve

/-! The matching construction on the actual working factor.
The reserve and the projected matchings refer to the same copy. -/

namespace MultiTotal.Inputs

open Finset Graph TotalColoring.Host Prepare Division Division.Frame Iteration
open scoped Classical
noncomputable section

open Layers Entry Restriction

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    [Fintype E] [Fintype J] {l i : ℕ} {θ z : ℝ}
    {V₀ E₀ : Type} {G₀ : Graph V₀ E₀} [Fintype V₀] [Fintype E₀]
    [DecidableRel G₀.underlying.Adj] {n m : ℕ} {α : ℕ → ℝ} {β γ ρ ξ : ℝ}
    [DecidableEq J] [Fintype I]

variable {Y : G₀.Extraction T.D n N m α ρ ξ β γ} {Z₀ : Y.later.Tests}
variable [Fintype C] [DecidableEq C]

variable {D : Finset E} {W : Finset V} {d' k : ℕ} {R : Finset ((Bool × E) ⊕ V)}
    {idx : V → Option (Fin p)}
local notation "T₁" => enlarge T (Entry.pair V) idx

set_option maxHeartbeats 1600000 in
theorem matched (t : ℕ) (h : Setting T Y Z₀ L Z w H j a l (3*b) η θ z)
    (all : T.A = univ) (tags : ∀ x y, T.tag x = T.tag y)
    (mult : ∀ x ∈ P.X ∪ P.W, ∀ y ∈ P.X ∪ P.W, (G.bundle x y).card ≤ T.μ)
    (sc : Scale p a T.μ N j T.D T.g b η θ z β)
    (low : T.D ≤ d'+1) (up : d' ≤ T.D)
    (lay : (T₁).Layout Y Z₀ η θ)
    (split : FirstSplit (T₁) (active Bool (univ \ D) W) R d' k j (2*(3*b)/3)
      (5/((T.D-1:ℕ):ℝ)+(T.D:ℝ)^(-(1:ℝ)/8)/z) z)
    (target : (t:ℝ) ≤ (1-20*z)*T.D+2)
    (small : ∀ i, w i ≤ η) (reg : W ⊆ P.X ∪ P.W)
    (left : ∀ i, ((W ∩ L i).card:ℝ) ≤ 2002*N*(T.D:ℝ)^((7:ℝ)/8))
    (right : ∀ i, ((W ∩ Z i).card:ℝ) ≤ 2002*N*(T.D:ℝ)^((7:ℝ)/8)) (c : Bool) :
    ∃ (M : Fin t → Finset E), ∃ D' F,
      Family T L Z (univ \ edgeSlice R c) M D' F ∧
      Restriction.Bounds T L Z H W N (20*z) η b M D' F := by
  obtain ⟨past,ends,cap⟩ := double_inputs T idx all h.shore h.s.mp mult tags
  have room := sc.room d' k t low split.le split.near target
  have kd : d'-k ≤ T.D := (Nat.sub_le _ _).trans up
  have td : t ≤ T.D := by
    have zp := h.s.zp
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (le_add_of_nonneg_left (show 0 ≤ 10*z*T.D by positivity)).trans
      (room.trans (Nat.cast_le.mpr kd))
  have sub : active Bool (univ \ D) W \ R ⊆ active Bool univ W := by
    refine sdiff_subset.trans ?_
    rintro (⟨u,e⟩|v) he
    · exact (inl_mem_active _ _ _ _).mpr (mem_univ _)
    · simpa only [inr_mem_active] using he
  obtain ⟨M,D',F,f,num⟩ := restrict_all t h lay split.work_legal split.work_track kd
    split.other room past ends cap sub h.v.error (fun s hs => sc.costs t s td hs)
    small reg left right c
  refine ⟨M,D',F,⟨?_,f.disjoint,f.degree,f.pairs,f.fresh,f.separate⟩,num⟩
  intro i e he
  have hit := (mem_edgeSlice _ c e).mp (f.subset i he)
  exact mem_sdiff.mpr ⟨mem_univ _,fun hr => (mem_sdiff.mp hit).2
    ((mem_edgeSlice R c e).mp hr)⟩

end
end MultiTotal.Inputs
