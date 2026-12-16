import MultiDivision.Labels
import MultiEarly.Estimates

/-! Early matchings and the exterior vertex labels on the original graph.
The label can be absent, in which case two late colors remain available. -/

namespace MultiTotal.Placement

open Finset Graph TotalColoring.Host TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] [DecidableEq E]
    {G : Graph V E} [DecidableRel G.underlying.Adj] {P : Parts I V}
    {d r p : ℕ} {θ ε ν : ℝ} {M : Fin r → Finset E} {D : Finset E}
    {Z : Finset V} {L : Finset (Finset V)} {f : V → Option (Fin r)}

structure Early (G : Graph V E) [DecidableRel G.underlying.Adj] (P : Parts I V)
    (M : Fin r → Finset E) (D : Finset E) (Z : Finset V) (L : Finset (Finset V))
    (d p : ℕ) (θ ε ν : ℝ) (f : V → Option (Fin r)) : Prop where
  sub : ∀ c, M c ⊆ G.keptEdges P
  rest : D = G.keptEdges P \ univ.biUnion M
  matchings : ∀ c, G.Matching (M c)
  separate : Pairwise fun i j => Disjoint (M i) (M j)
  label : ∀ x, P.exterior x → ∀ c, f x = some c ↔ ¬(G.star (M c) x).Nonempty
  late : ∀ x, P.exterior x → f x = none → (G.star D x).card = p - 2
  proper : ∀ x y, (constraint G.underlying d θ Z L).Adj x y → ∀ c,
    ¬(f x = some c ∧ f y = some c)
  light : ∀ c (s : ↥L), ∑ x ∈ Z.filter (fun x => f x = some c),
    (if degreeTo G.underlying s.val x / d ≤ θ then degreeTo G.underlying s.val x / d else 0) ≤ 2*ν
  waiting : ∀ x (i : Bool),
    (((Z.filter ((if i then G.underlying else constraint G.underlying d θ Z L).Adj x)).filter
      fun y => f y = none).card : ℝ) ≤ ε*d

namespace Early

variable (h : Early G P M D Z L d p θ ε ν f)

include h

theorem unique (x : V) (hx : P.exterior x) (c e : Fin r)
    (hc : ¬(G.star (M c) x).Nonempty) (he : ¬(G.star (M e) x).Nonempty) : c = e :=
  Option.some.inj (((h.label x hx c).mpr hc).symm.trans ((h.label x hx e).mpr he))

theorem heavy (c : Fin r) (s : ↥L) :
    ((Z.filter (fun x => f x = some c)).filter
      (fun x => θ*d < degreeTo G.underlying s.val x)).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨ax,bx⟩ := mem_filter.mp hx
  obtain ⟨ay,by'⟩ := mem_filter.mp hy
  obtain ⟨zx,cx⟩ := mem_filter.mp ax
  obtain ⟨zy,cy⟩ := mem_filter.mp ay
  exact by_contra fun ne => h.proper x y
    ⟨zx,zy,ne,.inr ⟨_,s.property,bx,by'⟩⟩ c ⟨cx,cy⟩

theorem waiting_degree (i : Bool) (H : SimpleGraph V) [DecidableRel H.Adj]
    (eq : (if i then G.underlying else constraint G.underlying d θ Z L) = H) (x : V) :
    degreeTo H (Bits.waiting Z f) x ≤ ε*d := by
  refine le_trans (le_of_eq ?_) (h.waiting x i)
  unfold degreeTo Bits.waiting
  refine congrArg (fun T : Finset V => (T.card : ℝ)) ?_
  ext y
  simp only [mem_filter,eq]
  tauto

theorem painting :
    ∃ A : (G.spanning (univ.biUnion M)).Painting (Fin r),
      (∀ e c, A.color e = c ↔ e.val ∈ M c) ∧
      (∀ x c, A.hit c x ↔ (G.star (M c) x).Nonempty) ∧
      ∀ x, P.exterior x → ∀ c, f x = some c ↔ ¬A.hit c x := by
  let R := univ.biUnion M
  have pick (e : R) : ∃ c, ∀ i, c = i ↔ e.val ∈ M i := by
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp e.property
    exact ⟨c,fun i => ⟨fun eq => eq ▸ hc,
      fun hi => by_contra fun ne => disjoint_left.mp (h.separate ne) hc hi⟩⟩
  choose color spec using pick
  have proper {x} {e g : R} (a : (G.spanning R).Inc x e) (b : (G.spanning R).Inc x g)
      (eq : color e = color g) : e = g :=
    Subtype.ext (card_le_one.mp (h.matchings (color g) x) _
      (G.mem_star.mpr ⟨(spec e _).mp eq,a⟩) _ (G.mem_star.mpr ⟨(spec g _).mp rfl,b⟩))
  let A : (G.spanning R).Painting (Fin r) := ⟨color,proper⟩
  have hit (x c) : A.hit c x ↔ (G.star (M c) x).Nonempty := by
    constructor
    · rintro ⟨e,he,eq⟩
      exact ⟨e.val,G.mem_star.mpr ⟨(spec e c).mp eq,he⟩⟩
    · rintro ⟨e,he⟩
      obtain ⟨hc,hx⟩ := G.mem_star.mp he
      have mem : e ∈ R := mem_biUnion.mpr ⟨c,mem_univ _,hc⟩
      exact ⟨⟨e,mem⟩,hx,(spec ⟨e,mem⟩ c).mpr hc⟩
  exact ⟨A,spec,hit,fun x hx c => (h.label x hx c).trans (not_congr (hit x c).symm)⟩

theorem join (outside : ∀ x ∈ Z, P.exterior x)
    {Y : (G.spanning D).Painting (Fin p)} {g : ↥Z → Fin r ⊕ Fin p}
    (labels : Bits.Extended G.underlying d θ ν Z L f (Function.Embedding.refl V) Y g) :
    ∃ A, Bits.Joined G (G.keptEdges P) D M G.underlying d θ ν Z L f Y A g :=
  Bits.join G _ _ _ h.sub h.rest h.matchings h.separate labels
    (fun x hx c => (h.label x (outside x hx) c).mp)

end Early
end
end MultiTotal.Placement
