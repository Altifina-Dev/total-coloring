import MultiSide.Plan
import MultiDivision.Recover

/-! Recover the local placement on the original edge names. An
embedding that retains every incidence of each selected set preserves
both its boundary count and the loads of all its representatives. -/

namespace MultiTotal.Side

open Finset Attach
open scoped Classical
noncomputable section

variable {V E T D I : Type} {G : Graph V E} {K : Graph T D} {j : V ↪ T}
    {C F : I → Type} {loc : T → Option (Σ i, C i)} {H : ∀ i, Graph (C i) (F i)}
    {p : ℕ} {θ b : ℝ}

private theorem side_image (j : V ↪ T) (loc : T → Option (Σ i, C i)) (i : I)
    (A : Finset (C i)) (x : V) :
    target (loc ∘ j) x ∈ A.map (node V C i) ↔ target loc (j x) ∈ A.map (node T C i) := by
  simp only [mem_map]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  exact eq_comm.trans ((target_right (loc ∘ j) x ⟨i,a⟩).trans
    ((target_right loc (j x) ⟨i,a⟩).symm.trans eq_comm))

variable [Fintype V] [Fintype E] [Fintype T] [Fintype D]
    [∀ i, Fintype (C i)] [∀ i, Fintype (F i)]

theorem recover (h : Projection G K j) (S U W : I → Finset V)
    (paired : I → Prop) (s : I → ℤ)
    (full : ∀ i, ∀ x ∈ S i, ∀ e, K.Inc (j x) e → ∃ t, h.name t = e)
    (given : Placement K (fun i => (S i).map j) (fun i => (U i).map j)
      (fun i => (W i).map j) paired s p θ b loc H) :
    Placement G S U W paired s p θ b (loc ∘ j) H := by
  refine ⟨?_,?_,?_,given.plain,?_⟩
  · intro i
    ext x
    have eq : x ∈ part (loc ∘ j) i ↔ j x ∈ part loc i := by rw [part_iff,part_iff]; rfl
    rw [eq,given.parts,mem_map']
  · ext x
    have eq : x ∈ stays (loc ∘ j) ↔ j x ∈ stays loc := by rw [mem_stays,mem_stays]; rfl
    rw [eq,given.stays]
    simp only [Odd.untouched,mem_filter,mem_map',mem_univ]
  · intro i
    rw [h.cut S full,h.weights loc S full given.parts]
    exact given.model i
  · intro i pair
    obtain ⟨A,B,z,data,ha,hb,left,right⟩ := given.both i pair
    refine ⟨A,B,z,?_,?_,?_,left,right⟩
    · rw [h.cut S full,h.weights loc S full given.parts]
      exact data
    · intro x
      exact (side_image j loc i A x).trans ((ha (j x)).trans (mem_map' j))
    · intro x
      exact (side_image j loc i B x).trans ((hb (j x)).trans (mem_map' j))

end
end MultiTotal.Side

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk
open scoped Classical
noncomputable section

variable {V E I J : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N : ℕ} (Q : G.PadGraphs P N d)

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)
local notation "f" => original G P N d

/-- After discarding the padding edges at the selected sets, every
remaining incidence there has an original name. -/
theorem project (W : J → Finset (↥(X))) (Y : Finset (H₀).EdgeType) (S : J → Finset V)
    (eq : ∀ l, W l = (S l).map (f)) :
    ∃ h : Attach.Projection (G.spanning (translate G P Q Y))
      ((H₀).spanning (discard G P Q W Y)) (f),
      ∀ i, ∀ x ∈ S i, ∀ e, ((H₀).spanning (discard G P Q W Y)).Inc ((f) x) e →
        ∃ t, h.name t = e := by
  let D := discard G P Q W Y
  let L := translate G P Q Y
  let a (e : L) : ↥(G.keptEdges P) := ⟨e.val,translate_sub G P Q _ e.property⟩
  let g (e : L) : D := ⟨activeName G P Q (a e),
    real_discard G P Q W ((translate_at G P Q Y (a e)).mp e.property) trivial⟩
  have inj : Function.Injective g := by
    intro e t h
    have he : G.keptName P Q (a e) = G.keptName P Q (a t) := congrArg (fun z : D => z.val.val) h
    exact Subtype.ext (congrArg (fun b : G.keptEdges P => b.val) ((G.keptName P Q).injective he))
  let h : Attach.Projection (G.spanning L) ((H₀).spanning D) (f) :=
    ⟨⟨g,inj⟩,fun _ => rfl,fun _ => rfl⟩
  refine ⟨h,?_⟩
  intro i x hx e inc
  have hw : (f) x ∈ W i := (eq i).symm ▸ (mem_map' (f)).mpr hx
  have real := discard_at G P Q e.property hw inc
  obtain ⟨z,hz⟩ : ∃ t : G.keptEdges P, e.val.val = .inl (.inl t) := by
    generalize e.val.val = t at real ⊢
    rcases t with (t | t) | t
    · exact ⟨t,rfl⟩
    · exact real.elim
    · exact real.elim
  have az : activeName G P Q z = e.val := Subtype.ext hz.symm
  have hz' : z.val ∈ L := (translate_at G P Q Y z).mpr
    (az.symm ▸ discard_sub G P Q W Y e.property)
  exact ⟨⟨z.val,hz'⟩,Subtype.ext az⟩

end
end MultiTotal.Stage
