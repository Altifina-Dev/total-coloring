import MultiShortcut.Estimates
import MultiHolder.Scale
import MultiHolder.VacancyHost
import MultiBalance.Weights

/-! The neighborhood tests and the free-color count give the two
missing-color bounds for the path selection on the expanded graph. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Oriented
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype I] [Fintype E] [DecidableEq E]
    {G : Graph V E} {R : Finset E} {A B : I → Finset V} {S : Finset V}
    {d r μ m : ℕ} {u z γ τ₁ τ : ℝ} {U : Fin r → Finset E}
    {X : System (Fin r) S m (τ₁/d) τ}
    (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)

include spec

theorem PathEstimates.multilink {P : Type} [Fintype P]
    {H : SimpleGraph P} [DecidableRel H.Adj] {O : Finset P} {L : Finset (Finset P)}
    {j : P ↪ V} {w θ ν : ℝ} {W : Finset (Finset V)}
    (contacts : First.Contacts H d w O L)
    (incl : ∀ x ∈ O, j x ∈ S) (price : Holder.Prices d w θ ν τ₁)
    (row : τ + 5*τ₁ ≤ 1/2)
    (neighbor : ∀ x ∈ O, ∃ Z ∈ W, (O.filter (H.Adj x)).map j ⊆ Z)
    (blocked : ∀ c, ∀ Y ∈ W, ((misses G U S c ∩ Y).card : ℝ) ≤ Stage.menuMiss d) :
    X.Multilink H O L j w θ (Stage.menuMiss d) := by
  refine ⟨contacts,incl,price.size.big,price.base.ht,price.base.wp.le,price.base.tiny,
    price.base.beta,price.base.small,price.size.large,price.entry.le,row,price.size.loss,?_⟩
  intro x hx c
  obtain ⟨Z,hZ,sub⟩ := neighbor x hx
  let T := O.filter fun y => H.Adj x y ∧ ¬X.good c (j y)
  have bound : T.map j ⊆ misses G U S c ∩ Z := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    obtain ⟨inside,edge,miss⟩ := mem_filter.mp hy
    rw [(spec.names.2.2 c).2.2.2] at miss
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨incl y inside,fun hit => miss (fun _ => hit)⟩,
      sub (mem_map.mpr ⟨y,mem_filter.mpr ⟨inside,edge⟩,rfl⟩)⟩
  have card := card_le_card bound
  rw [card_map] at card
  exact (Nat.cast_le.mpr card).trans (blocked c Z hZ)

theorem PathEstimates.absent_bound {E₀ : Type} {M : Graph V E₀} {Z : M.Painting (Fin r)}
    (hit : ∀ c, ∀ x ∈ S, (G.star (U c) x).Nonempty ↔ Z.hit c x)
    (few : ∀ x ∈ S, (Z.freeCount x : ℝ) ≤ Stage.allowance d) :
    ∀ x ∈ S, ((X.absent x).card : ℝ) ≤ Stage.allowance d := by
  intro x hx
  have eq : (X.absent x).card = Z.freeCount x := by
    unfold System.absent Graph.Painting.freeCount
    apply congrArg Finset.card
    ext c
    rw [mem_filter,mem_filter,(spec.names.2.2 c).2.2.2]
    simp [matchGood,hx,hit c x hx]
  rw [eq]
  exact few x hx

end
end MultiTotal.Shortcut
