import MultiPhysical.Actual
import MultiPhysical.Thin

/-! Delete the unused pairs and join the retained names to the host.
At every regular vertex the private pairs are absent. -/

namespace MultiTotal.Physical

open Finset Division Iteration
open scoped Classical
noncomputable section

variable {V E X F W I J C : Type} {t p : ℕ} [Fintype F] [Fintype W] [DecidableEq W]
    {B : Graph W F} {P : Plan B J p} {A : Frame P C}
    {L Z : I → Finset W} {M : Fin t → Finset F} {D Y : Fin t → Finset (W × W)}
    {U : Finset F} (h : Restriction.Family A L Z U M D Y) (K : Finset F)

abbrev unionGraph (h : Restriction.Family A L Z U M D Y) (K : Finset F) :=
  graph B (cut M K) D (emptyPairs W t) (private_ne h) (empty_ne W t)

abbrev surviving (M : Fin t → Finset F) (D : Fin t → Finset (W × W)) (K : Finset F) :=
  actualNames (cut M K) D (emptyPairs W t)

theorem stays_actual (x : W) (hx : x ∈ P.X ∪ P.W)
    (e : Name (cut M K) D (emptyPairs W t)) (inc : (unionGraph h K).Inc x e) :
    e ∈ surviving M D K := by
  rcases e with ⟨c,e | e | e⟩
  · exact actual_mem _ _ _ c e
  · have eq := pairStar_regular (T := A) (h.pairs c) x hx
    have mem : e.val ∈ pairStar (D c) x := mem_filter.mpr ⟨e.property,inc⟩
    rw [eq] at mem
    exact (notMem_empty _ mem).elim
  · exact (notMem_empty _ e.property).elim

omit [Fintype F] in
theorem cut_le (M : Fin t → Finset F) (K : Finset F) : ∀ c, cut M K c ⊆ K :=
  fun _ _ he => (mem_cut.mp he).2

include h in
theorem cut_disjoint : Pairwise fun i j => Disjoint (cut M K i) (cut M K j) :=
  fun _ _ ne => Disjoint.mono (filter_subset _ _) (filter_subset _ _) (h.disjoint ne)

variable (H : Graph X F) (T : Finset X)

abbrev embed (H : Graph X F) (T : Finset X) (E : Type) (h : Restriction.Family A L Z U M D Y) :=
  actualMap (cut M (kept H T)) D (emptyPairs W t) H T E (cut_le _ _) (cut_disjoint h _)

theorem lift_names (G : Graph V E) (v : V ↪ ↥T) (f : X → W)
    (a : ∀ e, B.a e = f (H.a e)) (b : ∀ e, B.b e = f (H.b e)) :
    Expand.Names (hostGraph G H T v) (unionGraph h (kept H T)) (fun x => f x.val)
      (surviving M D (kept H T)) (embed H T E h) :=
  endpoints _ _ _ _ _ _ _ _ _ _ _ _ _ a b

variable [DecidableEq F] {O : Finset F}

theorem avoids (E : Type) (fam : Restriction.Family A L Z (univ \ O) M D Y) :
    Disjoint (univ.map (embed H T E fam)) (select H T E O) := by
  apply reserve_disjoint
  intro c
  exact disjoint_left.mpr fun _ he => (mem_sdiff.mp (fam.subset c (mem_cut.mp he).1)).2

end
end MultiTotal.Physical
