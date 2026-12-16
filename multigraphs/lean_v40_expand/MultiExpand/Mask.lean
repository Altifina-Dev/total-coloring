import MultiExpand.Names

/-! A boundary test can select only some of the retained names.
Restrict the edge embedding to those names before lifting the count. -/

namespace MultiTotal.Expand.Names

open Finset
open scoped Classical

variable {V E W F : Type} [DecidableEq E] {G : Graph V E} {H : Graph W F}
    {f : V → W} {K : Finset F} {j : ↥K ↪ E} {r : ℕ}

theorem mask (h : Names G H f K j) (Y : H.Painting (Fin r))
    (A : Finset V) (B : Finset W) (eq : ∀ x, x ∈ A ↔ f x ∈ B)
    (D : Finset F) (sub : D ⊆ K) (P : Finset E)
    (iff : ∀ e : ↥K, j e ∈ P ↔ e.val ∈ D) (c : Fin r) :
    Shortcut.boundaryHits G P (classes K j Y c) A = (GroupBalance.count Y B D c : ℝ) := by
  let i : ↥D ↪ ↥K :=
    ⟨fun e => ⟨e.val,sub e.property⟩,
      fun _ _ same => Subtype.ext (congrArg (fun a : ↥K => a.val) same)⟩
  have restrict : Names G H f D (i.trans j) :=
    ⟨fun e => h.a (i e),fun e => h.b (i e)⟩
  have selected : classes K j Y c ∩ P = classes D (i.trans j) Y c := by
    ext a
    rw [mem_inter,mem_classes,mem_classes]
    constructor
    · rintro ⟨⟨e,col,rfl⟩,mem⟩
      exact ⟨⟨e.val,(iff e).mp mem⟩,col,rfl⟩
    · rintro ⟨e,col,rfl⟩
      exact ⟨⟨i e,col,rfl⟩,(iff (i e)).mpr e.property⟩
  rw [← restrict.boundary Y A B eq c,Shortcut.boundaryHits,Shortcut.boundaryHits,
    selected,inter_eq_left.mpr (classes_subset D (i.trans j) Y c)]

end MultiTotal.Expand.Names
