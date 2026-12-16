import MultiDivision.Projection
import MultiSurvive.Incidence

/-! Drop all remaining padding edges from the multigraph in
Lemma 11.1. The local graphs, loads and cuts survive unchanged. -/

namespace MultiTotal.Attach

open Finset Graph
open scoped Classical
noncomputable section

variable {V E W D I : Type} [Fintype W] [Fintype V] [Fintype E] [Fintype D]
    [Fintype I] {G : Graph V E} {K : Graph W D} {j : V ↪ W} {p : ℕ} {θ : ℝ}

theorem Projection.colored (h : Projection G K j) (S : I → Finset V)
    (full : ∀ i, ∀ x ∈ S i, ∀ e, K.Inc (j x) e → ∃ t, h.name t = e)
    (given : Colored K (fun i => (S i).map j) p θ) : Colored G S p θ := by
  obtain ⟨C,F,fin,inst,loc,sep,H,c,parts,stay,data,ok,_⟩ := given
  let M : (assemble K loc sep H).Painting (Fin p) :=
    ⟨c,fun {x _ _} a b => ok x ((assemble K loc sep H).mem_star.mpr ⟨mem_univ _,a⟩)
      ((assemble K loc sep H).mem_star.mpr ⟨mem_univ _,b⟩)⟩
  obtain ⟨A⟩ := h.assembled loc sep H M
  have good : ∀ x, Set.InjOn A.color ((assemble G (loc ∘ j) (h.separate loc sep) H).star univ x) :=
    fun _ _ he _ hf => A.proper ((assemble G (loc ∘ j) (h.separate loc sep) H).mem_star.mp he).2
      ((assemble G (loc ∘ j) (h.separate loc sep) H).mem_star.mp hf).2
  refine ⟨C,F,fin,inst,loc ∘ j,h.separate loc sep,H,A.color,?_,?_,?_,good,
    restore _ _ _ _ good⟩
  · intro i
    ext x
    have eq : x ∈ part (loc ∘ j) i ↔ j x ∈ part loc i := by rw [part_iff,part_iff]; rfl
    rw [eq,parts,mem_map']
  · ext x
    have eq : x ∈ stays (loc ∘ j) ↔ j x ∈ stays loc := by rw [mem_stays,mem_stays]; rfl
    rw [eq,stay]
    simp only [Odd.untouched,mem_filter,mem_map',mem_univ]
  · intro i
    rw [h.cut S full,h.weights loc S full parts]
    exact data i

end
end MultiTotal.Attach

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk
open scoped Classical
noncomputable section

variable {V E I J : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J] (G : Graph V E)
    (P : Parts I V) {d N p : ℕ} (Q : G.PadGraphs P N d) {θ : ℝ}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)
local notation "f" => original G P N d

set_option maxHeartbeats 1500000 in
theorem recover (W : J → Finset (↥(X))) (Y : Finset (H₀).EdgeType) (S : J → Finset V)
    (eq : ∀ l, W l = (S l).map (f))
    (given : Attach.Colored ((H₀).spanning (discard G P Q W Y)) W p θ) :
    Attach.Colored (G.spanning (translate G P Q Y)) S p θ := by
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
  refine h.colored S ?_ ?_
  · intro i x hx e inc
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
  · rw [← (show W = fun i => (S i).map (f) from funext eq)]
    exact given

end
end MultiTotal.Stage
