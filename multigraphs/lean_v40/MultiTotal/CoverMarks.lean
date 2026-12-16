import MultiTotal.CoverExchange

/-!
# Marked vertices

Use a maximal family of witnesses in place of a list of exchanges. Outside
the family, a vertex without a mate in the family still has its original
outgoing arc and no new matching edge. This invariant suffices to add the
next mark.
-/

namespace MultiTotal.Graph.Covering

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} {G : Graph V E} {H M R : Finset E}
  {T W Z X : Finset V} {f : E → V}

/-- An exchange at an optimal pair gains the current mark, so it must lose
one vertex of Z. Only the mate of the tail can be lost. -/
theorem move (A : Admissible G H T W M R f) (best : Optimal G H T W Z M)
    {u v : V} {e : E} (he : e ∈ R) (hu : f e = u) (hv : G.Inc v e)
    (huv : u ≠ v) (hw : Disjoint W (T ∪ Z)) (hz : v ∈ Z) (miss : ¬Hit G M v) :
    ∃ x ∈ Z, (∃ d ∈ M, G.Inc u d ∧ G.Inc x d) ∧
      ∃ N L g, Admissible G H T W N L g ∧ Optimal G H T W Z N ∧ ¬Hit G N x ∧
        ∀ w, w ≠ u → w ≠ v → Preserves G M R f N L g w := by
  obtain ⟨N, L, g, B, nv, keep, lost⟩ := exchange A he hu hv huv hw hz miss
  have vM : v ∉ hits G M Z := fun h => miss (mem_filter.mp h).2
  have vN : v ∈ hits G N Z := mem_filter.mpr ⟨hz, nv⟩
  have drop : ∃ x ∈ hits G M Z, x ∉ hits G N Z := by
    by_contra h
    have sub : insert v (hits G M Z) ⊆ hits G N Z := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact vN
      · exact Classical.byContradiction fun h' => h ⟨y, hy, h'⟩
    have le := (card_le_card sub).trans (best N L g B)
    rw [card_insert_of_notMem vM] at le
    omega
  obtain ⟨x, hx, hx'⟩ := drop
  obtain ⟨xz, xm⟩ := mem_filter.mp hx
  have xn : ¬Hit G N x := fun h => hx' (mem_filter.mpr ⟨xz, h⟩)
  obtain ⟨xu, d, hd, du, dx⟩ := lost x xm xn
  refine ⟨x, xz, ⟨d, hd, du, dx⟩, N, L, g, B, ?_, xn, keep⟩
  have sub : insert v ((hits G M Z).erase x) ⊆ hits G N Z := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact vN
    obtain ⟨yx, ym⟩ := mem_erase.mp hy
    obtain ⟨yz, hit⟩ := mem_filter.mp ym
    refine mem_filter.mpr ⟨yz, ?_⟩
    by_contra hn
    obtain ⟨yu, a, ha, au, ay⟩ := lost y hit hn
    have eq := card_le_one.mp (A.matching u) a (G.mem_star.mpr ⟨ha, au⟩)
      d (G.mem_star.mpr ⟨hd, du⟩)
    subst a
    exact (ends du dx (Ne.symm xu) ay).elim yu yx
  have count := card_le_card sub
  rw [card_insert_of_notMem (fun h => vM (mem_erase.mp h).2), card_erase_add_one hx] at count
  exact fun M' R' f' C => (best M' R' f' C).trans count

/-- Some edge joins the vertex to X. Only vertices outside X will need this test. -/
def Linked (G : Graph V E) (M : Finset E) (X : Finset V) (u : V) : Prop :=
  ∃ d ∈ M, G.Inc u d ∧ ∃ x ∈ X, G.Inc x d

def Untouched (G : Graph V E) (M : Finset E) (X : Finset V) (u : V) : Prop :=
  u ∉ X ∧ ¬Linked G M X u

theorem untouched_mono {Y : Finset V} {u : V} (s : X ⊆ Y)
    (h : Untouched G M Y u) : Untouched G M X u := by
  refine ⟨fun hu => h.1 (s hu), ?_⟩
  rintro ⟨d, hd, du, x, hx, dx⟩
  exact h.2 ⟨d, hd, du, x, s hx, dx⟩

def Marks (G : Graph V E) (H : Finset E) (T W Z : Finset V)
    (M R : Finset E) (f : E → V) (X : Finset V) : Prop :=
  ∀ v ∈ X, ∃ N L g, Admissible G H T W N L g ∧ Optimal G H T W Z N ∧ ¬Hit G N v ∧
    ∀ w, Untouched G M X w → Preserves G M R f N L g w

/-- Every outside tail sending an arc into X is matched into X. -/
theorem marked (A : Admissible G H T W M R f) (best : Optimal G H T W Z M)
    (hw : Disjoint W (T ∪ Z)) {z : V} (hz : z ∈ Z) (miss : ¬Hit G M z) :
    ∃ X ⊆ Z, z ∈ X ∧ ∀ e ∈ R, ∀ v ∈ X, G.Inc v e → f e ∉ X → Linked G M X (f e) := by
  let S := Z.powerset.filter fun Y => z ∈ Y ∧ Marks G H T W Z M R f Y
  have start : {z} ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hz),
      mem_singleton_self _, ?_⟩
    intro v hv
    obtain rfl := mem_singleton.mp hv
    exact ⟨M, R, f, A, best, miss, fun _ _ =>
      ⟨fun _ h eq => ⟨h, eq⟩, fun _ h _ => h⟩⟩
  obtain ⟨X, hX, maxX⟩ := exists_max_image S Finset.card ⟨_, start⟩
  obtain ⟨hs, hzX, marks⟩ := mem_filter.mp hX
  have sub := mem_powerset.mp hs
  refine ⟨X, sub, hzX, ?_⟩
  intro e he v hv iv out
  by_contra no
  obtain ⟨N, L, g, B, top, uncovered, stable⟩ := marks v hv
  obtain ⟨arc, matching⟩ := stable (f e) ⟨out, no⟩
  obtain ⟨el, ge⟩ := arc e he rfl
  have ne : f e ≠ v := fun h => out (h.symm ▸ hv)
  obtain ⟨x, hx, ⟨d, hd, du, dx⟩, P, Q, k, C, top', miss', keep⟩ :=
    move B top el ge iv ne hw (sub hv) uncovered
  have dm := matching d hd du
  have fresh : x ∉ X := fun h => no ⟨d, dm, du, x, h, dx⟩
  have larger : insert x X ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx sub), mem_insert_of_mem hzX, ?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · refine ⟨P, Q, k, C, top', miss', ?_⟩
      intro w hw'
      have wu : w ≠ f e := by
        rintro rfl
        exact hw'.2 ⟨d, dm, du, _, mem_insert_self _ _, dx⟩
      have wv : w ≠ v := fun h => hw'.1 (mem_insert_of_mem (h.symm ▸ hv))
      obtain ⟨a₁, m₁⟩ := stable w (untouched_mono (subset_insert _ _) hw')
      obtain ⟨a₂, m₂⟩ := keep w wu wv
      exact ⟨fun b hb eq => a₂ b (a₁ b hb eq).1 (a₁ b hb eq).2,
        fun b hb iw => m₁ b (m₂ b hb iw) iw⟩
    · obtain ⟨P', Q', k', D, topD, free, unchanged⟩ := marks y hy
      exact ⟨P', Q', k', D, topD, free,
        fun w h => unchanged w (untouched_mono (subset_insert _ _) h)⟩
  have le := maxX _ larger
  rw [card_insert_of_notMem fresh] at le
  omega

end
end MultiTotal.Graph.Covering
