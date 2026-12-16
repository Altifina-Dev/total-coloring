import MultiBalance.Regional

/-! Transport of the weight test and the missing-color bounds.
The vertex map only needs to be injective on the tested set. -/

namespace MultiTotal.Expand

open Finset
open scoped Classical
noncomputable section

variable {V W E F : Type} {S T : Finset V} {f : V → W} {w : V → V → ℝ}
    {d r : ℕ} {M : Graph V E} {M' : Graph W F}

def lift (S : Finset V) (f : V → W) (w : V → V → ℝ) (x y : W) : ℝ :=
  if h : ∃ a ∈ S, f a = x then
    if k : ∃ b ∈ S, f b = y then w h.choose k.choose else 0
  else 0

theorem lift_apply (inj : Set.InjOn f (↑S : Set V)) (w : V → V → ℝ)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) : lift S f w (f x) (f y) = w x y := by
  have a : ∃ t ∈ S, f t = f x := ⟨x,hx,rfl⟩
  have b : ∃ t ∈ S, f t = f y := ⟨y,hy,rfl⟩
  rw [lift,dite_eq_left a,dite_eq_left b,
    inj a.choose_spec.1 hx a.choose_spec.2,inj b.choose_spec.1 hy b.choose_spec.2]

theorem lift_test [DecidableEq W] {a : W → ℕ} (inj : Set.InjOn f (↑S : Set V))
    (test : Graph.WeightTest S w (fun x => a (f x)) d) :
    Graph.WeightTest (S.image f) (lift S f w) a d := by
  constructor
  · intro x hx y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    rw [lift_apply inj w hv ht,lift_apply inj w ht hv]
    exact test.sym v hv t ht
  · intro x hx y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    rw [lift_apply inj w hv ht]
    exact test.valid v hv t ht
  · intro x hx pos
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    rw [sum_image inj]
    refine le_trans (sum_le_sum ?_) (test.rows v hv pos)
    intro y hy
    rw [lift_apply inj w hv hy]

theorem free_count (Y : M.Painting (Fin r)) (B : M'.Painting (Fin r))
    (hit : ∀ c, ∀ x ∈ S, Y.hit c x ↔ B.hit c (f x))
    (x : V) (hx : x ∈ S) : Y.freeCount x = B.freeCount (f x) := by
  unfold Graph.Painting.freeCount
  exact congrArg Finset.card (filter_congr fun c _ => not_congr (hit c x hx))

variable [DecidableEq W]

theorem miss_image (Y : M.Painting (Fin r)) (B : M'.Painting (Fin r))
    (hit : ∀ c, ∀ x ∈ S, Y.hit c x ↔ B.hit c (f x))
    (sub : T ⊆ S) (c : Fin r) :
    (T.image f).filter (fun y => ¬B.hit c y) = (T.filter fun x => ¬Y.hit c x).image f := by
  ext y
  constructor
  · intro hy
    obtain ⟨mem,miss⟩ := mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,mt (hit c x (sub hx)).mp miss⟩,rfl⟩
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨mem,miss⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_image.mpr ⟨x,mem,rfl⟩,mt (hit c x (sub mem)).mpr miss⟩

theorem miss_count (inj : Set.InjOn f (↑S : Set V))
    (Y : M.Painting (Fin r)) (B : M'.Painting (Fin r))
    (hit : ∀ c, ∀ x ∈ S, Y.hit c x ↔ B.hit c (f x))
    (sub : T ⊆ S) (c : Fin r) :
    (T.filter fun x => ¬Y.hit c x).card = ((T.image f).filter fun y => ¬B.hit c y).card := by
  rw [miss_image Y B hit sub c]
  exact (card_image_of_injOn fun _ hx _ hy =>
    inj (sub (mem_filter.mp hx).1) (sub (mem_filter.mp hy).1)).symm

theorem distributed (inj : Set.InjOn f (↑S : Set V))
    (Y : M.Painting (Fin r)) (B : M'.Painting (Fin r))
    (hit : ∀ c, ∀ x ∈ S, Y.hit c x ↔ B.hit c (f x))
    {tests : Finset (Finset W)}
    (good : B.Distributed (S.image f) (lift S f w) tests d) :
    Y.Distributed S w ∅ d := by
  constructor
  · intro c x hx miss
    have le := good.rows c (f x) (mem_image.mpr ⟨x,hx,rfl⟩) (mt (hit c x hx).mpr miss)
    have sub : S.filter (fun y => ¬Y.hit c y) ⊆ S := filter_subset _ _
    have rest : Set.InjOn f (↑(S.filter fun y => ¬Y.hit c y) : Set V) :=
      fun _ hy _ hz => inj (sub hy) (sub hz)
    rw [miss_image Y B hit (Subset.refl S) c, sum_image rest] at le
    refine le_trans (sum_le_sum ?_) le
    intro y hy
    rw [lift_apply inj w hx (sub hy)]
  · intro c T hT
    exact (notMem_empty _ hT).elim

end
end MultiTotal.Expand
