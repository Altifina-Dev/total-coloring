import MultiPhysical.Watch
import MultiPhysical.Host
import MultiWalk.Actual

/-! Every selected reserve edge projects to an edge of the host.
The same neighborhood therefore controls the count in each color
and the total weight used in the choice of the coloring. -/

namespace MultiTotal.Physical

open Finset Graph TotalColoring.Host Inputs Restriction Prepare
open scoped Classical
noncomputable section

private theorem from_bundle {V E : Type} [Fintype E] {G : Graph V E}
    {x y : V} {e : E} (he : e ∈ G.bundle x y) : G.Joins e x y := by
  obtain ⟨ne,ax,ay⟩ := (mem_filter.mp he).2
  unfold Inc at ax ay
  unfold Joins
  grind

theorem reserve_contact {V E X F W : Type} [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F] (G : Graph V E) (H : Graph X F)
    (T : Finset X) (v : V ↪ ↥T) (J : Graph W F) (f : X → W)
    (ha : ∀ e, J.a e = f (H.a e)) (hb : ∀ e, J.b e = f (H.b e))
    (O : Finset F) (x y : ↥T)
    (hit : (select H T E O ∩ (hostGraph G H T v).bundle x y).Nonempty) :
    (J.view univ).Adj (f x.val) (f y.val) := by
  obtain ⟨e,he⟩ := hit
  obtain ⟨mem,edge⟩ := mem_inter.mp he
  obtain ⟨a,_,rfl⟩ := (selected H T _ _).mp mem
  refine ⟨a.val,mem_univ _,?_⟩
  rw [Joins,ha,hb]
  rcases from_bundle edge with ⟨p,q⟩ | ⟨p,q⟩
  · exact Or.inl ⟨congrArg f (congrArg Subtype.val p),congrArg f (congrArg Subtype.val q)⟩
  exact Or.inr ⟨congrArg f (congrArg Subtype.val p),congrArg f (congrArg Subtype.val q)⟩

private theorem in_neighbors {V E : Type} [Fintype V] [Fintype E]
    {G : Graph V E} {U : Finset V} {x y : V}
    (hx : x ∈ U) (adj : (G.view univ).Adj y x) : x ∈ GroupBalance.neighbors G U y :=
  mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr adj,hx⟩

variable {V₀ E₁ : Type} [Fintype E₁] [DecidableEq E₁]
    {G₀ : Graph V₀ E₁} {R₀ : Finset E₁} {u : ℝ} {live : Finset V₀}

theorem adj {W F : Type} [Fintype W] [Fintype F] [DecidableEq W]
    {f : V₀ → W} {J : Graph W F} (sides : Finset (Finset W))
    (links : ∀ x, ∀ y ∈ live, (R₀ ∩ G₀.bundle x y).Nonempty → (J.view univ).Adj (f x) (f y)) :
    ∀ x, ∃ X ∈ insert ∅ (GroupBalance.watch J (live.image f) sides),
      ∀ y ∈ live, (R₀ ∩ G₀.bundle x y).Nonempty → f y ∈ X :=
  fun x => ⟨_,mem_insert_of_mem (GroupBalance.watch_neighbors J _ sides (f x)),
    fun y hy hit => in_neighbors (mem_image_of_mem f hy) (links x y hy hit)⟩

variable {V E I J W E₀ : Type} {P : Parts I V} {G : Graph V E}
    [Fintype V] [Fintype E] [DecidableEq V] [Fintype W] [Fintype J] [DecidableEq E₀]
    {μ d p t N : ℕ} {θ δ η b : ℝ} {C : Grouping P J} {B : Packing C G μ d θ}
    {H : Graph (V ⊕ W) E₀} {A : Finset E₀} {S : Support C G H A d}
    (R : Setup B S p) {f : V₀ → B.Point W}

theorem projected_test (sub : live.image f ⊆ R.regularSet)
    (links : ∀ x, ∀ y ∈ live, (R₀ ∩ G₀.bundle x y).Nonempty →
      ((S.graph B).view univ).Adj (f x) (f y)) :
    ∀ x, ∃ X ∈ R.neighborhoods, ∀ y ∈ live, (R₀ ∩ G₀.bundle x y).Nonempty → f y ∈ X :=
  fun x => ⟨_,R.aux_mem (f x),fun y hy hit =>
    (mem_nbr _ _ _ _).mpr ⟨sub (mem_image_of_mem f hy),links x y hy hit⟩⟩

variable {K K' : Type} {L Z : K → Finset (B.Point W)} {Y Y' : K' → Finset (B.Point W)}
    {X : Finset (Finset (B.Point W))} {O : Finset ↥A}
    {M : Fin t → Finset ↥A} {D F : Fin t → Finset (B.Point W × B.Point W)}
    (h : Estimates R.frame L Z Y Y' X R.neighborhoods O N δ η b M D F)
    {a : B.Point W → ℝ}

include h in
theorem old (inj : Set.InjOn f (↑live : Set V₀))
    (eq : ∀ x ∈ live.image f, a x = misses (S.graph B) M D F {x})
    (covered : ∀ x, ∃ Z ∈ R.neighborhoods,
      ∀ y ∈ live, (R₀ ∩ G₀.bundle x y).Nonempty → f y ∈ Z) :
    ∀ x, ∃ T : Finset V₀, T ⊆ live ∧
      (∀ y ∈ live, Walk.actual G₀ R₀ u x y ≠ 0 → y ∈ T) ∧
      (∑ y ∈ T, a (f y)) ≤ (100+100/δ)*d/N := by
  intro x
  obtain ⟨Z,hZ,cover⟩ := covered x
  let T := live.filter fun y => f y ∈ Z
  have sub : T ⊆ live := filter_subset _ _
  have rest : Set.InjOn f (↑T : Set V₀) := fun _ hx _ hy => inj (sub hx) (sub hy)
  refine ⟨T,sub,?_,?_⟩
  · intro y hy nz
    refine mem_filter.mpr ⟨hy,cover y hy ?_⟩
    by_contra fail
    exact nz (by rw [Walk.actual_apply,not_nonempty_iff_eq_empty.mp fail,card_empty,
      Nat.cast_zero,zero_div])
  · have small : T.image f ⊆ Z := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hy).2
    have bound := watch_near R h (a := a) (U := T.image f)
      (fun z hz => eq z (image_subset_image sub hz)) small hZ
    rw [sum_image rest] at bound
    exact bound

end
end MultiTotal.Physical
