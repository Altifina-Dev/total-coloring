import MultiMain.RealData
import MultiStages.Paid
import MultiTotalNext.PadLayers
import MultiTotalNext.PadTests

/-!
## The first property of Theorem 5.2 on one original copy

The palette has size d + 2. Thus for an undersized ordinary part the
required number of protected boundary names is d + 2 minus twice its
order. We retain the bounds in both the original and the padded graph.
The replacement choices, and hence the final reserve, can depend on
the layer in odd degree.
-/

namespace MultiTotal.Protect

open Finset Graph Factor TotalColoring.Host TotalColoring.Split TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {d N : ℕ}

structure FirstProperty (G : Graph V E) (P : Parts I V) (Q : G.PadGraphs P N d)
    (F : Finset E) (R R' : Finset (G.padHost P Q).EdgeType) (j k : ℕ) (z : ℝ) : Prop where
  kept : F ⊆ G.keptEdges P
  names : ∀ e ∈ F, ∃ i, underPart P d i ∧ e ∈ G.boundary (P.part i)
  quota : ∀ i, underPart P d i →
    d + 2 - 2 * (P.part i).card ≤ (F ∩ G.boundary (P.part i)).card
  lifted : ∀ i, underPart P d i → d + 2 - 2 * (P.part i).card ≤
    (G.liftNames P Q F ∩ (G.padHost P Q).boundary ((P.part i).map Function.Embedding.inl)).card
  degree : ∀ x, ((G.star F x).card : ℝ) ≤ 2 * (Real.log d)^2
  host_degree : ∀ x, (((G.padHost P Q).star (G.liftNames P Q F) x).card : ℝ) ≤
    2 * (Real.log d)^2
  low : share j * d - 3 ≤ k
  high : (k : ℝ) ≤ share j * d
  initial : ∀ x, ((G.padHost P Q).star R x).card = k ∨ ((G.padHost P Q).star R x).card + 1 = k
  close : ∀ Y : Finset (G.PadVertex P N d), Y.card ≤ N * d →
    |count (G.padHost P Q) R Y - share j * count (G.padHost P Q) univ Y| ≤ 23 * err d * Y.card
  sub : R' ⊆ R
  safe : Disjoint (R \ R') (G.liftNames P Q F)
  cost : ∀ x, (((G.padHost P Q).star (R \ R') x).card : ℝ) ≤ 64 * ((Real.log d)^2 / z)
  paired : ∀ i, P.opposite i ≠ i → ∀ x ∈ padSet (G.padEmbed P N d) i,
    (G.padHost P Q).star R' x = (G.padHost P Q).star R x

variable {G : Graph V E} {P : Parts I V} {Q : G.PadGraphs P N d} {F : Finset E}
    {R R' W : Finset (G.padHost P Q).EdgeType} {j k h : ℕ} {z : ℝ}

theorem FirstProperty.untouched (a : FirstProperty G P Q F R R' j k z)
    {i : I} (pair : P.opposite i ≠ i) {x : G.PadVertex P N d}
    (hx : x ∈ padSet (G.padEmbed P N d) i) {e : (G.padHost P Q).EdgeType}
    (he : e ∈ R \ R') : ¬ (G.padHost P Q).Inc x e := by
  intro inc
  obtain ⟨hit, out⟩ := mem_sdiff.mp he
  have mem := (G.padHost P Q).mem_star.mpr ⟨hit, inc⟩
  rw [← a.paired i pair x hx] at mem
  exact out ((G.padHost P Q).mem_star.mp mem).1

/- The general replacement estimates use classical equality of edge
names. Specialize them also for the sum type of the padded host. -/
private theorem reserve_bound {A B : Type} [Fintype B] [inst : DecidableEq B]
    {K : Graph A B} {U T : Finset B} {u σ : ℝ} (sub : T ⊆ U) (pos : 0 ≤ u)
    (small : 64 * u ≤ 2 * err d) (cost : ∀ x, ((K.star T x).card : ℝ) ≤ 64 * u)
    (Y : Finset A) (before : |count K U Y - σ * count K univ Y| ≤ 23 * err d * Y.card) :
    |count K (U \ T) Y - σ * count K univ Y| ≤ 24 * err d * Y.card := by
  have eq := Subsingleton.elim inst (Classical.typeDecidableEq B)
  subst inst
  exact reserve_counts sub pos small cost Y before

private theorem reserve_away {A B : Type} [inst : DecidableEq B]
    {K : Graph A B} {U T J : Finset B} {H L : Finset A} {u : ℝ}
    (a : ReserveEdit K U J T H L u) :
    Disjoint T J ∧ ∀ x, x ∉ H → x ∉ L → K.star (U \ T) x = K.star U x := by
  have eq := Subsingleton.elim inst (Classical.typeDecidableEq B)
  subst inst
  exact ⟨disjoint_left.mpr fun _ h => (mem_sdiff.mp (a.names h)).2, a.away⟩

theorem FirstProperty.remaining (a : FirstProperty G P Q F R R' j k z)
    (zp : 0 < z) (change : 64 * ((Real.log d)^2 / z) ≤ 2 * err d)
    (Y : Finset (G.PadVertex P N d)) (small : Y.card ≤ N * d) :
    |count (G.padHost P Q) R' Y - share j * count (G.padHost P Q) univ Y| ≤
      24 * err d * Y.card := by
  have eq : R \ (R \ R') = R' := by
    ext e
    rw [mem_sdiff, mem_sdiff]
    exact ⟨fun h => by tauto, fun h => ⟨a.sub h, fun n => n.2 h⟩⟩
  have t := reserve_bound (T := R \ R') (U := R) (K := G.padHost P Q) (σ := share j)
    sdiff_subset (by positivity) change
    a.cost Y (a.close Y small)
  rwa [eq] at t

private theorem away_paired (G : Graph V E) (P : Parts I V)
    {S : Finset V} (sub : S ⊆ ordinary P) {i : I} (pair : P.opposite i ≠ i)
    {x : G.PadVertex P N d} (hx : x ∈ padSet (G.padEmbed P N d) i) :
    x ∉ S.map Function.Embedding.inl := by
  intro h
  obtain ⟨y, hy, rfl⟩ := mem_map.mp h
  obtain ⟨u, _, hu⟩ := mem_map.mp hx
  change G.padPut P i u = .inl y at hu
  rcases u with (v | p | b) | w
  · exact pair ((ordinary_iff P y).mp (sub hy) i (Sum.inl.inj hu ▸ v.property))
  all_goals contradiction

variable {K T : Type} [Fintype K] [DecidableEq T] {p : ℕ} {θ θ₁ η : ℝ}
    {X : K → Finset (G.PadVertex P N d)} {s : Setting G P Q X p θ₁ η}
    {lab : G.PadVertex P N d → (G.padHost P Q).EdgeType → T} {f : V → ℕ}
    {g : G.PadVertex P N d → ℕ}
    {A : ↥((high P d G θ).map (Function.Embedding.inl : V ↪ G.PadVertex P N d)) →
      Finset (G.padHost P Q).EdgeType}

theorem first_property (first : (s.tests θ).Protected F f)
    (split : OnOriginal (G.padHost P Q) R W lab d (N * d) j k h)
    (paid : Paid (G.padHost P Q) W R (G.liftNames P Q F)
      ((high P d G θ).map Function.Embedding.inl) ((receivers P d).map Function.Embedding.inl)
      (fun i => (pieces P d i).map Function.Embedding.inl) g d z η A)
    (zp : 0 < z) (zs : z ≤ 1) :
    FirstProperty G P Q F R
      (R \ incoming ((high P d G θ).map Function.Embedding.inl) A) j k z := by
  have names : ∀ e ∈ F, ∃ i, underPart P d i ∧ e ∈ G.boundary (P.part i) := by
    intro e he
    obtain ⟨i, h⟩ := first.names e he
    exact ⟨i.val, i.property, h⟩
  have kept : F ⊆ G.keptEdges P := by
    apply G.ordinary_names_kept
    intro e he
    obtain ⟨i, hi, hit⟩ := names e he
    exact ⟨i, hi.1, hit⟩
  have quota (i) (hi : underPart P d i) :
      d + 2 - 2 * (P.part i).card ≤ (F ∩ G.boundary (P.part i)).card :=
    first.quota ⟨i, hi⟩
  let H := (high P d G θ).map (Function.Embedding.inl : V ↪ G.PadVertex P N d)
  have rem : R \ (R \ incoming H A) ⊆ incoming H A := by
    intro e he
    obtain ⟨hit, out⟩ := mem_sdiff.mp he
    by_contra ne
    exact out (mem_sdiff.mpr ⟨hit, ne⟩)
  have edit := paid.edit zp zs
  refine ⟨kept, names, quota, ?_, ?_, ?_, split.degrees.low, split.degrees.high,
    split.regR, split.closeR, sdiff_subset, ?_, ?_, ?_⟩
  · intro i hi
    rw [G.liftNames_boundary P Q kept]
    exact quota i hi
  · intro x
    exact (Nat.cast_le.mpr (first.charge x)).trans (first.single x)
  · intro x
    exact (Nat.cast_le.mpr (paid.charge x)).trans (paid.single x)
  · exact (reserve_away edit).1.mono_left rem
  · intro x
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ rem))).trans (edit.cost x)
  · intro i pair x hx
    have sub : high P d G θ ⊆ ordinary P := (filter_subset _ _).trans sdiff_subset
    exact (reserve_away edit).2 x (away_paired G P sub pair hx)
      (away_paired G P (receivers_sub P d) pair hx)

end
end MultiTotal.Protect
