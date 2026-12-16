import MultiTotal.Numbers
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Induced regular supergraphs

Double the graph and join the two copies of each vertex of deficient degree.
Each joining edge can use any color missing at the original vertex. Iteration
raises the minimum degree while preserving the maximum degree and edge index.
-/

namespace MultiTotal.Graph

open Finset
open scoped Classical
noncomputable section

variable {V E W F X Y : Type}

/-- A copy with injective maps on both vertices and named edges. Every edge
between vertices of the copy belongs to the copy, including all parallel edges. -/
def Induced (G : Graph V E) (H : Graph W F) : Prop :=
  ∃ (f : V → W) (g : E → F), Function.Injective f ∧ Function.Injective g ∧
    (∀ e, H.a (g e) = f (G.a e)) ∧ (∀ e, H.b (g e) = f (G.b e)) ∧
    ∀ d, H.a d ∈ Set.range f → H.b d ∈ Set.range f → d ∈ Set.range g

theorem induced_refl (G : Graph V E) : G.Induced G :=
  ⟨id, id, Function.injective_id, Function.injective_id, fun _ => rfl, fun _ => rfl,
    fun e _ _ => ⟨e, rfl⟩⟩

variable {G : Graph V E} {H : Graph W F} {K : Graph X Y}

theorem Induced.trans (h : G.Induced H) (h' : H.Induced K) : G.Induced K := by
  obtain ⟨f, g, fi, gi, a, b, full⟩ := h
  obtain ⟨f', g', fi', gi', a', b', full'⟩ := h'
  refine ⟨f' ∘ f, g' ∘ g, fi'.comp fi, gi'.comp gi, fun e => ?_, fun e => ?_, ?_⟩
  · exact (a' (g e)).trans (congrArg f' (a e))
  · exact (b' (g e)).trans (congrArg f' (b e))
  · rintro d ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨c, rfl⟩ := full' d ⟨f x, hx⟩ ⟨f y, hy⟩
    obtain ⟨e, rfl⟩ := full c ⟨x, fi' (hx.trans (a' c))⟩ ⟨y, fi' (hy.trans (b' c))⟩
    exact ⟨e, rfl⟩

private theorem copy_inc {f : V → W} {g : E → F}
    (a : ∀ e, H.a (g e) = f (G.a e)) (b : ∀ e, H.b (g e) = f (G.b e))
    {v : V} {e : E} (h : G.Inc v e) : H.Inc (f v) (g e) := by
  rcases h with rfl | rfl
  · exact Or.inl (a e)
  · exact Or.inr (b e)

variable [Fintype E] [Fintype F] {k : ℕ}

private theorem copy_proper {f : V → W} {g : E → F} (gi : Function.Injective g)
    (a : ∀ e, H.a (g e) = f (G.a e)) (b : ∀ e, H.b (g e) = f (G.b e))
    {c : F → ℕ} (p : H.Proper univ c) : G.Proper univ (c ∘ g) := by
  intro v e he d hd eq
  apply gi
  exact p (f v) (H.mem_star.mpr ⟨mem_univ _, copy_inc a b (G.mem_star.mp he).2⟩)
    (H.mem_star.mpr ⟨mem_univ _, copy_inc a b (G.mem_star.mp hd).2⟩) eq

theorem Induced.edges (h : G.Induced H) (p : H.Edges k) : G.Edges k := by
  obtain ⟨f, g, _, gi, a, b, _⟩ := h
  obtain ⟨c, hc, hr⟩ := p
  exact ⟨c ∘ g, copy_proper gi a b hc, fun e => hr (g e)⟩

theorem Induced.total (h : G.Induced H) (p : H.Total k) : G.Total k := by
  obtain ⟨f, g, _, gi, a, b, _⟩ := h
  obtain ⟨u, c, ⟨hu, ha⟩, hc, hr⟩ := p
  refine ⟨u ∘ f, c ∘ g, ⟨fun v => hu (f v), ?_⟩, copy_proper gi a b hc,
    fun e => ⟨(hr (g e)).1, fun v hv => (hr (g e)).2 (f v) (copy_inc a b hv)⟩⟩
  intro e
  simpa only [a, b, Function.comp_apply] using ha (g e)

theorem Induced.index_le (h : G.Induced H) : G.index ≤ H.index :=
  (h.edges H.edges_index).index_le

theorem Induced.chi_le [Fintype V] [Fintype W] (h : G.Induced H) : G.chi ≤ H.chi :=
  (h.total H.total_chi).chi_le

variable [Fintype V] (G)

private abbrev Deficient := {v : V // G.deg v < G.delta}

private abbrev Copies := (E × Bool) ⊕ G.Deficient

private def doubled : Graph (V × Bool) G.Copies where
  a := Sum.elim (fun p => (G.a p.1, p.2)) (fun v => (v.val, false))
  b := Sum.elim (fun p => (G.b p.1, p.2)) (fun v => (v.val, true))
  ne := by
    rintro (⟨e, i⟩ | v)
    · simp [G.ne e]
    · simp

private theorem induced_doubled : G.Induced G.doubled := by
  refine ⟨fun v => (v, false), fun e => .inl (e, false), ?_, ?_, fun _ => rfl,
    fun _ => rfl, ?_⟩
  · intro v w h
    exact congrArg Prod.fst h
  · intro e d h
    exact congrArg Prod.fst (Sum.inl.inj h)
  · rintro (⟨e, i⟩ | v) ⟨x, hx⟩ ⟨y, hy⟩
    · have h : false = i := congrArg Prod.snd hx
      subst i
      exact ⟨e, rfl⟩
    · have h : false = true := congrArg Prod.snd hy
      contradiction

private theorem inc_layer (v : V) (i j : Bool) (e : E) :
    G.doubled.Inc (v, i) (.inl (e, j)) ↔ G.Inc v e ∧ j = i := by
  simp [Inc, doubled, or_and_right]

private theorem inc_join (v : V) (i : Bool) (w : G.Deficient) :
    G.doubled.Inc (v, i) (.inr w) ↔ w.val = v := by
  cases i <;> simp [Inc, doubled]

private theorem deg_doubled (v : V) (i : Bool) :
    G.doubled.deg (v, i) = G.deg v + if G.deg v < G.delta then 1 else 0 := by
  let old : Finset G.Copies := (G.star univ v).image fun e => .inl (e, i)
  have size : old.card = G.deg v := by
    exact card_image_of_injective _ fun _ _ h => congrArg Prod.fst (Sum.inl.inj h)
  have layer (e : E) (j : Bool) : Sum.inl (e, j) ∈ old ↔ G.Inc v e ∧ j = i := by
    simp [old, eq_comm, and_comm]
  have new (w : G.Deficient) : Sum.inr w ∉ old := by simp [old]
  by_cases hv : G.deg v < G.delta
  · have eq : G.doubled.star univ (v, i) = insert (.inr ⟨v, hv⟩) old := by
      ext d
      rcases d with ⟨e, j⟩ | w
      · simp [inc_layer, layer]
      · simp [inc_join, new, Subtype.ext_iff]
    rw [deg, eq, card_insert_of_notMem (new _), size, ite_eq_left hv]
  · have eq : G.doubled.star univ (v, i) = old := by
      ext d
      rcases d with ⟨e, j⟩ | w
      · simp [inc_layer, layer]
      · have hw : w.val ≠ v := fun h => hv (h ▸ w.property)
        simp [inc_join, new, hw]
    rw [deg, eq, size, ite_eq_right hv, Nat.add_zero]

private theorem delta_doubled : G.doubled.delta = G.delta := by
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨v, i⟩ _
    rw [G.deg_doubled]
    have := G.deg_le v
    split <;> omega
  · apply Finset.sup_le
    intro v _
    apply le_trans _ (G.doubled.deg_le (v, false))
    rw [G.deg_doubled]
    exact Nat.le_add_right _ _

private theorem bundle_parts {v w : W} {e : F} (h : e ∈ H.bundle v w) :
    v ≠ w ∧ H.Inc v e ∧ H.Inc w e := (mem_filter.mp h).2

private theorem mu_doubled : G.doubled.mu ≤ max 1 G.mu := by
  apply Finset.sup_le
  rintro ⟨v, i⟩ _
  apply Finset.sup_le
  rintro ⟨w, j⟩ _
  by_cases hij : i = j
  · subst j
    have sub : G.doubled.bundle (v, i) (w, i) ⊆
        (G.bundle v w).image (fun e => (Sum.inl (e, i) : G.Copies)) := by
      rintro (⟨e, t⟩ | x) h
      · obtain ⟨hne, hv, hw⟩ := bundle_parts h
        obtain ⟨hve, rfl⟩ := (G.inc_layer _ _ _ _).mp hv
        have hne' : v ≠ w := fun h => hne (by rw [h])
        exact mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hne', hve,
          ((G.inc_layer _ _ _ _).mp hw).1⟩, rfl⟩
      · obtain ⟨hne, hv, hw⟩ := bundle_parts h
        have eq := ((G.inc_join _ _ _).mp hv).symm.trans ((G.inc_join _ _ _).mp hw)
        exact (hne (by rw [eq])).elim
    exact (card_le_card sub).trans
      (card_image_le.trans ((G.bundle_le v w).trans (le_max_right _ _)))
  · have join {d : G.Copies} (hd : d ∈ G.doubled.bundle (v, i) (w, j)) :
        ∃ x : G.Deficient, d = .inr x ∧ x.val = v := by
      obtain ⟨_, hv, hw⟩ := bundle_parts hd
      rcases d with ⟨e, t⟩ | x
      · have hi := ((G.inc_layer _ _ _ _).mp hv).2
        have hj := ((G.inc_layer _ _ _ _).mp hw).2
        exact (hij (hi.symm.trans hj)).elim
      · exact ⟨x, rfl, (G.inc_join _ _ _).mp hv⟩
    apply le_trans _ (le_max_left _ _)
    apply card_le_one.mpr
    intro d hd e he
    obtain ⟨x, rfl, hx⟩ := join hd
    obtain ⟨y, rfl, hy⟩ := join he
    exact congrArg Sum.inr (Subtype.ext (hx.trans hy.symm))

private theorem index_doubled : G.doubled.index = G.index := by
  apply le_antisymm _ G.induced_doubled.index_le
  obtain ⟨c, hc, hr⟩ := G.edges_index
  have missing (x : G.Deficient) :
      ∃ k, k < G.index ∧ ∀ e, G.Inc x.val e → c e ≠ k := by
    have small : ((G.star univ x.val).image c).card < (range G.index).card := by
      rw [card_range]
      exact lt_of_le_of_lt card_image_le (x.property.trans_le G.delta_le_index)
    obtain ⟨k, hk, hfree⟩ := exists_mem_notMem_of_card_lt_card small
    exact ⟨k, mem_range.mp hk, fun e hi eq =>
      hfree (mem_image.mpr ⟨e, G.mem_star.mpr ⟨mem_univ _, hi⟩, eq⟩)⟩
  let miss (x : G.Deficient) := Classical.choose (missing x)
  have spec (x : G.Deficient) : miss x < G.index ∧ ∀ e, G.Inc x.val e → c e ≠ miss x :=
    Classical.choose_spec (missing x)
  let c' : G.Copies → ℕ := Sum.elim (fun p => c p.1) miss
  refine Edges.index_le (G := G.doubled) ⟨c', ?_, ?_⟩
  · rintro ⟨v, i⟩ d hd e he eq
    have h₁ := (G.doubled.mem_star.mp hd).2
    have h₂ := (G.doubled.mem_star.mp he).2
    rcases d with ⟨d, j⟩ | x <;> rcases e with ⟨e, t⟩ | y
    · obtain ⟨hdv, hj⟩ := (G.inc_layer _ _ _ _).mp h₁
      obtain ⟨hev, ht⟩ := (G.inc_layer _ _ _ _).mp h₂
      have de : d = e := hc v (G.mem_star.mpr ⟨mem_univ _, hdv⟩)
        (G.mem_star.mpr ⟨mem_univ _, hev⟩) eq
      rw [de, hj, ht]
    · have hdv := ((G.inc_layer _ _ _ _).mp h₁).1
      have hy := (G.inc_join _ _ _).mp h₂
      exact ((spec y).2 d (by rw [hy]; exact hdv) eq).elim
    · have hx := (G.inc_join _ _ _).mp h₁
      have hev := ((G.inc_layer _ _ _ _).mp h₂).1
      exact ((spec x).2 e (by rw [hx]; exact hev) eq.symm).elim
    · have hx := (G.inc_join _ _ _).mp h₁
      have hy := (G.inc_join _ _ _).mp h₂
      exact congrArg Sum.inr (Subtype.ext (hx.trans hy.symm))
  · rintro (⟨e, i⟩ | x)
    · exact hr e
    · exact (spec x).1

private theorem iterate_doubling (n : ℕ) (hn : n ≤ G.delta) :
    ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (H : Graph W F),
      G.Induced H ∧ (∀ w, n ≤ H.deg w) ∧ H.delta = G.delta ∧
      H.mu ≤ max 1 G.mu ∧ H.index = G.index := by
  induction n with
  | zero =>
    exact ⟨V, E, inferInstance, inferInstance, G, G.induced_refl, fun _ => Nat.zero_le _,
      rfl, le_max_right _ _, rfl⟩
  | succ n ih =>
    obtain ⟨W, F, hW, hF, H, hi, hmin, hd, hm, hk⟩ := ih (by omega)
    refine ⟨W × Bool, H.Copies, inferInstance, inferInstance, H.doubled,
      hi.trans H.induced_doubled, ?_, H.delta_doubled.trans hd, ?_, H.index_doubled.trans hk⟩
    · rintro ⟨v, i⟩
      rw [H.deg_doubled]
      have := hmin v
      split <;> omega
    · exact H.mu_doubled.trans (max_le (le_max_left _ _) hm)

/-- Lemma 2.1. The regular supergraph preserves the maximum degree and the
edge index. Only the joining edges in each doubling can raise multiplicity
from zero to one. -/
theorem regularize :
    ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (H : Graph W F),
      G.Induced H ∧ (∀ w, H.deg w = G.delta) ∧ H.delta = G.delta ∧
      H.mu ≤ max 1 G.mu ∧ H.index = G.index := by
  obtain ⟨W, F, hW, hF, H, hi, hmin, hd, hm, hk⟩ := G.iterate_doubling G.delta le_rfl
  exact ⟨W, F, hW, hF, H, hi, fun w => le_antisymm ((H.deg_le w).trans hd.le) (hmin w),
    hd, hm, hk⟩

end
end MultiTotal.Graph
