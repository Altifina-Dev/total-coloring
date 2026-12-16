import MultiReconcile.PackLift
import MultiReconcile.PackShore
import MultiAccounting.Theorem

/-! Proposition 14.3 with the representative counts at lines 7048–7086.

Use the unaltered accounting proof on the active representatives, then
put back equally many empty representatives on both shores, pairing
each added couple privately in every matching. The regular vertices,
test sets and edge names have their original indices. The transport
identities quantify over all sets of active and added points, so they
apply also to unions of cells and to individual representative stars. -/

namespace MultiTotal.Printed

open Finset Graph TotalColoring.Host Inputs Restriction Division Division.Frame Iteration Accounting
open scoped Classical
noncomputable section

variable {V E I J U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}
    [Fintype V] [Fintype U] [Fintype J] [DecidableEq F] {p : ℕ}
    {B : Packing C G μ d θ} {S : Support C G H A d} (R : Setup B S p)

local notation "H₀" => Support.graph S B
local notation "H₁" => graph (Packing.NewKeys B) (Support.graph S B)
local notation "K" => Packing.NewKeys B
local notation "W₀" => Packing.Point B U

/-- All edge names and the two ends of each old name have the same indices.
At added points both stars used in the degree comparison are empty. -/
structure FullReserve (R : Setup B S p) (O : Finset ↥A) (k N j : ℕ) (z : ℝ) : Prop where
  active : Entry.Reserved R.frame O k N j z
  totals : ReservedTotals B S O k
  degree : ∀ x, |(((H₁).star O x).card:ℝ) - (k:ℝ)/d*((H₁).star univ x).card| ≤
    a₁ p z+2+(Real.log d)^2
  shore : ∀ i w, |(∑ x ∈ B.fullShore U i w, (((H₁).star O x).card:ℝ)) -
      (k:ℝ)*(Grouping.weight (P := P) G (if w then C.L i else C.R i)/(d:ℝ)^2)*d| ≤
        d*(Real.log d)^3
  signed : ∀ i, (C.R i).Nonempty →
    |(∑ x ∈ B.fullShore U i true, (((H₁).star O x).card:ℝ)) -
      (∑ x ∈ B.fullShore U i false, (((H₁).star O x).card:ℝ)) -
      (k:ℝ)*(((C.L i).card:ℝ) - (C.R i).card)| ≤ d*(Real.log d)^3
  induced : ∀ (Y : Finset W₀) (W : Finset (K × Bool)), (H₁).inside (Y.disjSum W) = (H₀).inside Y
  selected : ∀ I : Finset J, I.card ≤ j → ∀ Y ⊆ R.plan.X, ∀ W : Finset (K × Bool),
    ((Entry.region R.plan I Y).disjSum W).card ≤ R.frame.n →
    |TotalColoring.Split.mass O (Factor.inSet (H₁) ((Entry.region R.plan I Y).disjSum W)) -
      (k:ℝ)/d*TotalColoring.Split.mass univ
        (Factor.inSet (H₁) ((Entry.region R.plan I Y).disjSum W))| ≤ 4*N*(d:ℝ)^((7:ℝ)/4)

set_option maxHeartbeats 1200000 in
theorem lift_reserve {O : Finset ↥A} {k N j : ℕ} {z : ℝ} (pos : 0 < z)
    (h : Entry.Reserved R.frame O k N j z) (u : ReservedTotals B S O k) :
    FullReserve R O k N j z := by
  refine ⟨h,u,?_,?_,?_,same_inside (H₀),?_⟩
  · rintro (x | x)
    · rw [star_old,star_old]
      exact h.rep x
    rw [star_new,star_new,card_empty,Nat.cast_zero,mul_zero,sub_zero,abs_zero]
    have := Plan.cost_pos p pos
    positivity
  · intro i w
    rw [Packing.fullShore,same_load]
    exact u.shore i w
  · intro i hi
    rw [Packing.fullShore,Packing.fullShore,same_load,same_load]
    exact u.signed i hi
  · intro I few Y sub W bound
    rw [card_disjSum] at bound
    rw [same_mass,same_mass]
    exact h.selected I few Y sub ((Nat.le_add_right _ _).trans bound)

variable {t : ℕ} (B S)
local notation "liftD" D => (fun c => aux K (D c))
local notation "liftF" X => (fun c => keep K (X c))

/-- The extension is an actual matching on the full point type.
The universal miss identity includes every regular test set, every
neighborhood and both full shores. The new points have no neighbors. -/
structure FullMatchings
    (M : Fin t → Finset ↥A) (D X : Fin t → Finset (W₀ × W₀)) (a : ℝ) : Prop where
  degree : ∀ c x, ((H₁).star (M c) x).card + (pairStar (aux K (D c)) x).card +
    (pairStar (keep K (X c)) x).card ≤ 1
  missed : ∀ (Y : Finset W₀) (W : Finset (K × Bool)),
    misses (H₁) M (liftD D) (liftF X) (Y.disjSum W) = misses (H₀) M D X Y
  hit : ∀ (Y : Finset W₀) (W : Finset (K × Bool)), hits (H₁) M (Y.disjSum W) = hits (H₀) M Y
  single : ∀ i, P.opposite (C.head i) = C.head i →
      misses (H₁) M (liftD D) (liftF X) (B.fullShore U i true) ≤ 1.4*(P.part (C.head i)).card
  paired : ∀ i, P.opposite (C.head i) ≠ C.head i →
    misses (H₁) M (liftD D) (liftF X) (B.fullShore U i true) +
      misses (H₁) M (liftD D) (liftF X) (B.fullShore U i false) ≤
      2.9 * max ((P.part (C.head i)).card:ℝ) (P.part (P.opposite (C.head i))).card ∧
    (∀ c x y, (x,y) ∈ aux K (D c) →
      (x ∈ B.fullShore U i true ↔ y ∈ B.fullShore U i false) ∧
      (x ∈ B.fullShore U i false ↔ y ∈ B.fullShore U i true)) ∧
    |hits (H₁) M (B.fullShore U i true) - hits (H₁) M (B.fullShore U i false) -
      t*(((P.part (C.head i)).card:ℝ) - (P.part (P.opposite (C.head i))).card)| ≤ 5*a*d

variable {B S}

omit [Fintype V] [Fintype U] [DecidableEq F] in
set_option maxHeartbeats 1200000 in
theorem lift_matchings {M : Fin t → Finset ↥A} {D X : Fin t → Finset (W₀ × W₀)} {a : ℝ}
    (deg : ∀ c x, ((H₀).star (M c) x).card + (pairStar (D c) x).card +
      (pairStar (X c) x).card ≤ 1) (u : Grouped B S M D X a) :
    FullMatchings B S M D X a := by
  refine ⟨fun c => matching K (H₀) (M c) (D c) (X c) (deg c),
    same_misses K (H₀) M D X,same_hits K (H₀) M,?_,?_⟩
  · intro i hi
    rw [Packing.fullShore,same_misses]
    exact (u.single i hi).2
  · intro i hi
    obtain ⟨_,cap,cross,sign⟩ := u.paired i hi
    refine ⟨?_,?_,?_⟩
    · simp only [Packing.fullShore,same_misses]
      exact cap
    · intro c x y h
      rcases (aux_mem K (D c) x y).mp h with ⟨u,v,uv,rfl,rfl⟩ | ⟨k,rfl,rfl⟩
      · simpa only [Packing.fullShore,inl_mem_disjSum] using cross c u v uv
      · simp [Packing.fullShore]
    · simp only [Packing.fullShore,same_hits]
      exact sign

open Prepare Projection

structure FullTests (R : Setup B S p) (O : Finset ↥A) (N : ℕ) (δ : ℝ)
    (M : Fin t → Finset ↥A) (D X : Fin t → Finset (W₀ × W₀)) : Prop where
  virtual : ∀ x, used (H₁) M R.frame.virtual x + added (liftF X) x +
    ((H₁).star (O ∩ R.frame.virtual) x).card ≤
      (((H₁).star R.frame.virtual x).card:ℝ) + (d:ℝ)^((4:ℝ)/5)
  near : ∀ x, misses (H₁) M (liftD D) (liftF X)
      (nbr (H₁) (R.regularSet.disjSum ∅) x) ≤ (100+100/δ)*d/N

set_option maxHeartbeats 1200000 in
theorem full_tests {M : Fin t → Finset ↥A} {D X : Fin t → Finset (W₀ × W₀)}
    {N : ℕ} {δ : ℝ} {O : Finset ↥A} (pos : 0 < δ)
    (virtual : ∀ x, used (H₀) M R.frame.virtual x + added X x +
      ((H₀).star (O ∩ R.frame.virtual) x).card ≤
        (((H₀).star R.frame.virtual x).card:ℝ) + (d:ℝ)^((4:ℝ)/5))
    (near : ∀ Y ∈ R.neighborhoods, misses (H₀) M D X Y ≤ (100+100/δ)*d/N) :
    FullTests R O N δ M D X := by
  constructor
  · rintro (x | x)
    · simp only [used,added,star_old,keep_old]
      simpa only [used,added,keep,card_map] using virtual x
    · simp only [used,added,star_new,keep_new,card_empty,Nat.cast_zero,sum_const_zero,
        add_zero,zero_add]
      positivity
  · rintro (x | x)
    · have eq : nbr (H₁) (R.regularSet.disjSum ∅) (.inl x) =
          (nbr (H₀) R.regularSet x).disjSum (∅ : Finset (K × Bool)) := by
        ext y
        cases y <;> simp [mem_nbr,Graph.view,Graph.Joins,graph]
      rw [eq,same_misses]
      exact near _ (nbr_mem_preTests _ _ _ x)
    · have empty : nbr (H₁) (R.regularSet.disjSum ∅) (.inr x) = ∅ := by
        ext y
        simp [mem_nbr,Graph.view,Graph.Joins,graph]
      rw [empty]
      simp only [misses,sum_empty,sum_const_zero]
      positivity

/- The padding type has a specialized equality decision. The generic
support above uses classical equality on the sum of vertices. -/
private def pointEq (B : Packing C G μ d θ) (U : Type) :
    DecidableEq (B.Point U) := inferInstance

variable [inst : DecidableEq (B.Point U)]

theorem reserve_for {O : Finset ↥A} {k N j : ℕ} {z : ℝ} (pos : 0 < z)
    (h : Entry.Reserved R.frame O k N j z) (u : ReservedTotals B S O k) :
    FullReserve R O k N j z := by
  have eq : inst = pointEq B U := Subsingleton.elim _ _
  subst inst
  exact lift_reserve R pos h u

theorem active_for {O : Finset ↥A} {k N j : ℕ} {z : ℝ} (h : FullReserve R O k N j z) :
    Entry.Reserved R.frame O k N j z := by
  have eq : inst = pointEq B U := Subsingleton.elim _ _
  subst inst
  exact h.active

omit [Fintype V] [Fintype U] [DecidableEq F] in
theorem matchings_for {M : Fin t → Finset ↥A} {D X : Fin t → Finset (W₀ × W₀)} {a : ℝ}
    (deg : ∀ c x, ((H₀).star (M c) x).card + (pairStar (D c) x).card +
      (pairStar (X c) x).card ≤ 1) (u : Grouped B S M D X a) :
    FullMatchings B S M D X a := by
  have eq : inst = pointEq B U := Subsingleton.elim _ _
  subst inst
  exact lift_matchings deg u

theorem tests_for {M : Fin t → Finset ↥A} {D X : Fin t → Finset (W₀ × W₀)}
    {N : ℕ} {δ : ℝ} {O : Finset ↥A} (pos : 0 < δ)
    (virtual : ∀ x, used (H₀) M R.frame.virtual x + added X x +
      ((H₀).star (O ∩ R.frame.virtual) x).card ≤
        (((H₀).star R.frame.virtual x).card:ℝ) + (d:ℝ)^((4:ℝ)/5))
    (near : ∀ Y ∈ R.neighborhoods, misses (H₀) M D X Y ≤ (100+100/δ)*d/N) :
    FullTests R O N δ M D X := by
  have eq : inst = pointEq B U := Subsingleton.elim _ _
  subst inst
  exact full_tests R pos virtual near

end
end MultiTotal.Printed

namespace MultiTotal.Accounting

open Finset Graph TotalColoring.Host Inputs Printed
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p t : ℕ} {θ : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}

variable [Fintype J] {degree : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q degree) p)
    {j e : ℕ} {z η b : ℝ}

/-- The reserve is fixed before the tests. All tests are indexed by
regular vertices, whose set is unchanged by the empty pairs. -/
def PrintedConclusion (t j e : ℕ) (z η b : ℝ) : Prop :=
  ∃ k O, FullReserve R O k N j z ∧
    ∀ X : Finset (Finset (B.Point (C.Aux G N d))),
      (∀ U ∈ X, U ⊆ R.regularSet ∧ U.card ≤ d) →
      (∀ x, (X.filter fun U => x ∈ U).card ≤ d^e) →
      ∃ (M : Fin t → Finset ↥(G.activePad P C.K C.opp Q)), ∃ D F,
        Estimates R.frame (longSide B N) (shortSide B N) (left B N) (right B N)
          X R.neighborhoods O N (20*z) η b M D F ∧
        Boundary C G Q M (20*z) η ∧ Grouped B (C.support G Q degree) M D F b ∧
        FullMatchings B (C.support G Q degree) M D F b ∧ FullTests R O N (20*z) M D F

set_option maxHeartbeats 2400000 in
theorem lift_conclusion (pos : 0 < z) (h : Conclusion R t j e z η b) :
    PrintedConclusion R t j e z η b := by
  obtain ⟨k,O,h,u,f⟩ := h
  refine ⟨k,O,reserve_for R pos h u,?_⟩
  intro X sub few
  obtain ⟨M,D,F,est,bound,group⟩ := f X sub few
  exact ⟨M,D,F,est,bound,group,matchings_for est.family.degree group,
    tests_for R (by positivity) est.virtual est.near⟩

set_option maxHeartbeats 2400000 in
theorem PrintedConclusion.active (h : PrintedConclusion R t j e z η b) :
    Conclusion R t j e z η b := by
  obtain ⟨k,O,h,f⟩ := h
  refine ⟨k,O,active_for R h,h.totals,?_⟩
  intro X sub few
  obtain ⟨M,D,F,est,bound,group,_⟩ := f X sub few
  exact ⟨M,D,F,est,bound,group⟩

end
end MultiTotal.Accounting

namespace MultiTotal.Graph.Extraction

open Accounting Finset Division Division.Frame Prepare Inputs Selection TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableEq V] [DecidableRel G.underlying.Adj]
    {N d n m μ j e : ℕ} {α : ℕ → ℝ} {β γ r a θ η τ g b z : ℝ}

set_option maxHeartbeats 3200000 in
theorem proposition_14_3_printed (Y : G.Extraction d n N m α r a β γ) (L : Y.later.Tests)
    (c : Cutoffs N n) (parts : Y.later.FixedPartBounds c L a (fixedScale μ))
    (t : ℕ) (s : Parameters μ N j g (3*b) η θ z β γ)
    (np : 8 ≤ N) (tp : 0 < θ) (rate_bound : 3*rate N n ≤ η)
    (scale : Scale (⌈400/τ⌉₊+8) (exponent e j) μ N j d g b η θ z β)
    (degree : G.delta = d) (reg : ∀ x, G.deg x = d) (odd : G.OddCuts)
    (mult : G.mu ≤ μ) (ready : Ready N d)
    (large : 100*μ ≤ d) (hr : 100*r ≤ 1) (ha : a ≤ 1/10000)
    (small : a ≤ 1/(100*μ:ℝ)) (tiny : 2*c.θ ≤ 1/(100*μ:ℝ))
    (tc : c.θ ≤ θ) (hp : 0 < τ)
    (target : (t:ℝ) ≤ (1-20*z)*d+2) :
    ∃ Z : Y.Host L μ j g (3*b) θ η τ,
      Z.built.setup.ExactLabels ∧
      (∀ i, PrintedChoice G (C := Y.grouping L) i (Z.packing.label i)) ∧
      (∀ i, Z.packing.PrintedSizes ((Y.grouping L).Aux G N d) i) ∧
      PrintedConclusion Z.built.setup t j e z η b := by
  let C := Y.grouping L
  obtain ⟨B,h⟩ := Grouping.packing_printed (C := C) (G := G) s.mp Y.positive tp reg
    (Y.group_point L c parts tc) (group_ne Y L)
  obtain ⟨Q,pads,deg,mul⟩ := G.fixed_padHost C.pads ready reg
    (G.padBounds_subParts _ C.K C.opp (Y.pad_bounds L c parts hr ha)) s.mp mult
  have padding := C.padding G Q pads s.mp large (Y.pad_point L c parts small tiny)
  obtain ⟨built,labels⟩ := build_exact_layout B (C.support G Q deg) Y L (G.virt C.pads Q)
    (G.ports C.pads Q) j g (3*b) hp s.mp reg mul padding (fun x => (Y.group_exterior L x).mp)
    (fun i => ⟨_,Y.group_body L i⟩) (Y.group_size L c parts) (Y.group_weight L rate_bound)
  let Z : Y.Host L μ j g (3*b) θ η τ := ⟨B,Q,pads,deg,mul,built⟩
  refine ⟨Z,labels,h,fun i => B.printed_sizes _ i s.mp Y.positive tp reg (group_ne Y L i) (h i),?_⟩
  exact lift_conclusion Z.built.setup s.zp
    (Z.stages t s np tp rate_bound scale degree reg odd mult ready
      (Y.pad_bounds L c parts hr ha) target)

set_option maxHeartbeats 2400000 in
/-- Forget the added private pairs when using the active indices
in later stages. All active matchings and the reserve stay fixed. -/
theorem proposition_14_3_active (Y : G.Extraction d n N m α r a β γ) (L : Y.later.Tests)
    (c : Cutoffs N n) (parts : Y.later.FixedPartBounds c L a (fixedScale μ))
    (t : ℕ) (s : Parameters μ N j g (3*b) η θ z β γ)
    (np : 8 ≤ N) (tp : 0 < θ) (rate_bound : 3*rate N n ≤ η)
    (scale : Scale (⌈400/τ⌉₊+8) (exponent e j) μ N j d g b η θ z β)
    (degree : G.delta = d) (reg : ∀ x, G.deg x = d) (odd : G.OddCuts)
    (mult : G.mu ≤ μ) (ready : Ready N d)
    (large : 100*μ ≤ d) (hr : 100*r ≤ 1) (ha : a ≤ 1/10000)
    (small : a ≤ 1/(100*μ:ℝ)) (tiny : 2*c.θ ≤ 1/(100*μ:ℝ))
    (tc : c.θ ≤ θ) (hp : 0 < τ)
    (target : (t:ℝ) ≤ (1-20*z)*d+2) :
    ∃ Z : Y.Host L μ j g (3*b) θ η τ,
      Z.built.setup.ExactLabels ∧ Conclusion Z.built.setup t j e z η b := by
  obtain ⟨Z,labels,_,_,lifted⟩ := proposition_14_3_printed Y L c parts t s np tp rate_bound
    scale degree reg odd mult ready large hr ha small tiny tc hp target
  exact ⟨Z,labels,PrintedConclusion.active Z.built.setup lifted⟩

end
end MultiTotal.Graph.Extraction
