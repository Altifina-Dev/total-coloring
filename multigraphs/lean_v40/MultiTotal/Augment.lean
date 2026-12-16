import MultiTotal.Density
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-!
# Section 3, representing vertices by edges

The auxiliary vertex is `none`. Every original edge meeting S keeps its name.
An edge representing a vertex of S has a separate name. Forgetting the
subtype proofs embeds the edge names into the disjoint sum of E and V.
-/

namespace MultiTotal.Graph

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} {S : Finset V}

private def point (S : Finset V) (v : V) : Option ↥S :=
  if h : v ∈ S then some ⟨v, h⟩ else none

private theorem point_none (S : Finset V) (v : V) : point S v = none ↔ v ∉ S := by
  by_cases h : v ∈ S <;> simp [point, h]

private theorem point_some (v : V) (w : ↥S) : point S v = some w ↔ v = w.val := by
  by_cases h : v ∈ S
  · simp [point, h, Subtype.ext_iff]
  · have ne : v ≠ w.val := fun eq => h (eq.symm ▸ w.property)
    simp [point, h, ne]

variable [Fintype E] (G : Graph V E)

private abbrev Old (S : Finset V) := ↥(G.inside S ∪ G.boundary S)

private abbrev Token (S : Finset V) := G.Old S ⊕ ↥S

private theorem touches (e : G.Old S) : G.a e.val ∈ S ∨ G.b e.val ∈ S := by
  rcases mem_union.mp e.property with h | h
  · exact Or.inl (mem_filter.mp h).2.1
  · by_cases ha : G.a e.val ∈ S
    · exact Or.inl ha
    · exact Or.inr (by
        by_contra hb
        exact (mem_filter.mp h).2 (iff_of_false ha hb))

private def augmented (S : Finset V) : Graph (Option ↥S) (G.Token S) where
  a := Sum.elim (fun e => point S (G.a e.val)) some
  b := Sum.elim (fun e => point S (G.b e.val)) (fun _ => none)
  ne := by
    rintro (e | v)
    · change point S (G.a e.val) ≠ point S (G.b e.val)
      rcases G.touches e with ha | hb
      · rw [(point_some _ ⟨_, ha⟩).mpr rfl]
        exact fun eq => G.ne _ ((point_some _ _).mp eq.symm).symm
      · rw [(point_some _ ⟨_, hb⟩).mpr rfl]
        exact fun eq => G.ne _ ((point_some _ _).mp eq)
    · exact Option.some_ne_none _

private def label (S : Finset V) : G.Token S → E ⊕ V :=
  Sum.elim (fun e => .inl e.val) (fun v => .inr v.val)

private theorem label_inj (S : Finset V) : Function.Injective (G.label S) := by
  rintro (e | v) (d | w) eq
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj eq))
  · exact (Sum.inl_ne_inr eq).elim
  · exact (Sum.inr_ne_inl eq).elim
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj eq))

private theorem at_none (e : G.Old S) :
    (G.augmented S).Inc none (.inl e) ↔ e.val ∈ G.boundary S := by
  have hit := G.touches e
  change point S (G.a e.val) = none ∨ point S (G.b e.val) = none ↔ _
  rw [point_none, point_none]
  constructor
  · intro hn
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    grind
  · intro hb
    have := (mem_filter.mp hb).2
    grind

private theorem aug_delta [Fintype V] {d : ℕ} (hd : G.delta ≤ d)
    (hb : (G.boundary S).card + S.card ≤ d) : (G.augmented S).delta ≤ d + 1 := by
  apply Finset.sup_le
  intro v _
  rw [deg, ← card_image_of_injective _ (G.label_inj S)]
  cases v with
  | none =>
    have sub : ((G.augmented S).star univ none).image (G.label S) ⊆
        (G.boundary S).disjSum S := by
      apply image_subset_iff.mpr
      rintro (e | x) h
      · exact inl_mem_disjSum.mpr ((G.at_none e).mp (((G.augmented S).mem_star.mp h).2))
      · exact inr_mem_disjSum.mpr x.property
    apply (card_le_card sub).trans
    rw [card_disjSum]
    omega
  | some v =>
    have sub : ((G.augmented S).star univ (some v)).image (G.label S) ⊆
        (G.star univ v.val).disjSum {v.val} := by
      apply image_subset_iff.mpr
      intro t ht
      have hi := ((G.augmented S).mem_star.mp ht).2
      rcases t with e | x
      · apply inl_mem_disjSum.mpr
        refine G.mem_star.mpr ⟨mem_univ _, ?_⟩
        exact hi.imp (point_some _ v).mp (point_some _ v).mp
      · apply inr_mem_disjSum.mpr
        exact mem_singleton.mpr (congrArg Subtype.val
          (Option.some.inj (hi.resolve_right (Option.some_ne_none _).symm)))
    apply (card_le_card sub).trans
    rw [card_disjSum, card_singleton]
    exact Nat.add_le_add_right ((G.deg_le v.val).trans hd) 1

private theorem inside_parts {A B : Type} [Fintype B] {H : Graph A B} {X : Finset A}
    {e : B} (h : e ∈ H.inside X) : H.a e ∈ X ∧ H.b e ∈ X := (mem_filter.mp h).2

private theorem aug_sparse {q : ℕ}
    (hint : ∀ X ⊆ S, Odd X.card → 3 ≤ X.card → 2 * (G.inside X).card ≤ q * (X.card - 1))
    (hnew : ∀ Z ⊆ S, Even Z.card →
      2 * ((G.inside Z).card + (G.boundary S ∩ G.boundary Z).card + Z.card) ≤ q * Z.card) :
    (G.augmented S).Sparse q := by
  intro X ho hsize
  let Z := S.filter fun v => point S v ∈ X
  have sub : Z ⊆ S := filter_subset _ _
  have inj : Set.InjOn (point S) ↑Z := by
    intro x hx y _ eq
    have z := (point_some x ⟨x, sub hx⟩).mpr rfl
    exact ((point_some y _).mp (eq.symm.trans z)).symm
  have part : Z.image (point S) = X.erase none := by
    ext t
    constructor
    · intro ht
      obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
      exact mem_erase.mpr ⟨fun h => (point_none S v).mp h (sub hv), (mem_filter.mp hv).2⟩
    · intro ht
      obtain ⟨hne, ht⟩ := mem_erase.mp ht
      rcases t with _ | v
      · exact (hne rfl).elim
      · have hp := (point_some _ v).mpr rfl
        exact mem_image.mpr ⟨v.val, mem_filter.mpr ⟨v.property, by rwa [hp]⟩, hp⟩
  have sizes : Z.card = (X.erase none).card :=
    (card_image_of_injOn inj).symm.trans (congrArg Finset.card part)
  rw [← card_image_of_injective _ (G.label_inj S)]
  by_cases hz : none ∈ X
  · have plus : X.card = Z.card + 1 := by rw [sizes, card_erase_add_one hz]
    have even : Even Z.card := by
      obtain ⟨m, hm⟩ := ho
      exact ⟨m, by omega⟩
    have hit (v : V) (h : point S v ∈ X) : v ∈ S ↔ v ∈ Z :=
      ⟨fun hv => mem_filter.mpr ⟨hv, h⟩, fun hv => sub hv⟩
    have bound : ((G.augmented S).inside X).image (G.label S) ⊆
        (G.inside Z ∪ (G.boundary S ∩ G.boundary Z)).disjSum Z := by
      apply image_subset_iff.mpr
      intro t ht
      obtain ⟨ha, hb⟩ := inside_parts ht
      rcases t with e | x
      · have a := hit (G.a e.val) ha
        have b := hit (G.b e.val) hb
        apply inl_mem_disjSum.mpr
        rcases mem_union.mp e.property with hi | hc
        · obtain ⟨ea, eb⟩ := (mem_filter.mp hi).2
          exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, a.mp ea, b.mp eb⟩)
        · refine mem_union_right _ (mem_inter.mpr ⟨hc, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩)
          exact fun h => (mem_filter.mp hc).2 (a.trans (h.trans b.symm))
      · apply inr_mem_disjSum.mpr
        exact mem_filter.mpr ⟨x.property, by rw [(point_some _ x).mpr rfl]; exact ha⟩
    have le := card_le_card bound
    rw [card_disjSum] at le
    have count := le.trans (Nat.add_le_add_right (card_union_le _ _) _)
    rw [plus, Nat.add_sub_cancel]
    exact (Nat.mul_le_mul_left 2 count).trans (hnew Z sub even)
  · rw [erase_eq_of_notMem hz] at sizes
    have hit (v : V) (h : point S v ∈ X) : v ∈ Z := by
      refine mem_filter.mpr ⟨?_, h⟩
      by_contra hv
      rw [(point_none S v).mpr hv] at h
      exact hz h
    have bound : ((G.augmented S).inside X).image (G.label S) ⊆
        (G.inside Z).disjSum (∅ : Finset V) := by
      apply image_subset_iff.mpr
      intro t ht
      obtain ⟨ha, hb⟩ := inside_parts ht
      rcases t with e | x
      · exact inl_mem_disjSum.mpr (mem_filter.mpr
          ⟨mem_univ _, hit (G.a e.val) ha, hit (G.b e.val) hb⟩)
      · exact (hz hb).elim
    have le := card_le_card bound
    rw [card_disjSum, card_empty, Nat.add_zero] at le
    rw [← sizes] at ho hsize ⊢
    exact (Nat.mul_le_mul_left 2 le).trans (hint Z sub ho hsize)

private theorem read_colors {q : ℕ} (p : (G.augmented S).Edges q) :
    ∃ u c, G.Represent S q u c := by
  obtain ⟨paint, proper, small⟩ := p
  let u (v : V) := if hv : v ∈ S then paint (.inr ⟨v, hv⟩) else 0
  let c (e : E) := if he : e ∈ G.inside S ∪ G.boundary S then paint (.inl ⟨e, he⟩) else 0
  have cu (v : V) (hv : v ∈ S) : u v = paint (.inr ⟨v, hv⟩) := dite_eq_left hv
  have cc (e : E) (he : e ∈ G.inside S ∪ G.boundary S) :
      c e = paint (.inl ⟨e, he⟩) := dite_eq_left he
  have same {d e : G.Token S} (eq : paint d = paint e) (z : Option ↥S)
      (hd : (G.augmented S).Inc z d) (he : (G.augmented S).Inc z e) : d = e :=
    proper z ((G.augmented S).mem_star.mpr ⟨mem_univ _, hd⟩)
      ((G.augmented S).mem_star.mpr ⟨mem_univ _, he⟩) eq
  have incident {v : V} {e : E} (he : e ∈ G.inside S ∪ G.boundary S) (hi : G.Inc v e) :
      (G.augmented S).Inc (point S v) (.inl ⟨e, he⟩) :=
    hi.imp (congrArg (point S)) (congrArg (point S))
  refine ⟨u, c, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [cu v hv]
    exact small _
  · intro e he
    rw [cc e he]
    exact small _
  · intro v hv w hw eq
    rw [cu v hv, cu w hw] at eq
    exact congrArg Subtype.val (Sum.inr.inj (same eq none (Or.inr rfl) (Or.inr rfl)))
  · intro e he d hd eq
    rw [cc e (mem_union_right _ he), cc d (mem_union_right _ hd)] at eq
    exact congrArg Subtype.val (Sum.inl.inj
      (same eq none ((G.at_none _).mpr he) ((G.at_none _).mpr hd)))
  · intro v hv e he eq
    rw [cu v hv, cc e (mem_union_right _ he)] at eq
    exact Sum.inr_ne_inl (same eq none (Or.inr rfl) ((G.at_none _).mpr he))
  · intro v e he d hd eq
    obtain ⟨he, hi⟩ := G.mem_star.mp he
    obtain ⟨hd, hj⟩ := G.mem_star.mp hd
    rw [cc e he, cc d hd] at eq
    exact congrArg Subtype.val (Sum.inl.inj
      (same eq (point S v) (incident he hi) (incident hd hj)))
  · intro v hv e he hi eq
    rw [cc e (mem_union_left _ he), cu v hv] at eq
    exact Sum.inl_ne_inr (same eq (point S v) (incident _ hi)
      (Or.inl ((point_some _ ⟨v, hv⟩).mpr rfl).symm))

/-- Step 2. The two odd-set bounds apply according to whether the auxiliary
vertex belongs to the tested set. The edge coloring theorem is an explicit input. -/
theorem augment [Fintype V] {d q : ℕ} (gs : GoldbergSeymour) (hd : G.delta ≤ d)
    (hb : (G.boundary S).card + S.card ≤ d) (hq : d + 2 ≤ q)
    (hint : ∀ X ⊆ S, Odd X.card → 3 ≤ X.card → 2 * (G.inside X).card ≤ q * (X.card - 1))
    (hnew : ∀ Z ⊆ S, Even Z.card →
      2 * ((G.inside Z).card + (G.boundary S ∩ G.boundary Z).card + Z.card) ≤ q * Z.card) :
    ∃ u c, G.Represent S q u c := by
  have hd' := G.aug_delta hd hb
  have hi := gs (G.augmented S) q (by omega) (G.aug_sparse hint hnew)
  exact G.read_colors ((G.augmented S).edges_index.mono hi)

end
end MultiTotal.Graph
